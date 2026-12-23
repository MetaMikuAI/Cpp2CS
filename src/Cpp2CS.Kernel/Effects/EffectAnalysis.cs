using Cpp2CS.Ir;
using Cpp2CS.Machine.Algebra;
using Cpp2CS.Machine.Flow;
using Cpp2CS.Recovery.Control;
using Cpp2CS.Recovery.Runtime;
using Cpp2CS.Recovery.Typing;
using Cpp2CS.Recovery.Values;

namespace Cpp2CS.Recovery.Effects;

/// <summary>
/// 副作用与异常的次序模型。原生代码的显式检查与类初始化可以并入随后的 IL 操作，条件是两点之间的语句对可观察行为透明：
/// 没有副作用，且抛出的异常不改变结果。三种证明共用同一条直线路径、同一读取异常分类与非空事实：
/// 判空被随后经同一对象的访问吸收；越界检查被随后对同一数组同一下标的元素访问吸收；显式类构造被随后按 IL 语义触发同一初始化的访问代替。
/// </summary>
internal sealed class EffectAnalysis(ValueModel values, TypeOracle oracle, MethodRef caller, IReadOnlyList<ExceptionRegionPlan> regions, IReadOnlyList<Block> blocks)
{
    /// <summary>判空吸收最多走过的块数。</summary>
    private const int AbsorptionBudget = 32;

    private readonly MachineEffects semantics = new(values, oracle);
    private Dictionary<Block, int>? positions;

    /// <summary>
    /// 边在逆后序上向前：任何环都含一条不向前的边。值的定义支配它的使用，从使用走到定义要经过环，
    /// 所以只走向前的边时，一路上看到的同一个符号值就是起点的那一个，合流不改变这一点。
    /// </summary>
    private bool Forward(Block from, Block to)
    {
        positions ??= blocks.Select((block, i) => (block, i)).ToDictionary(p => p.block, p => p.i);
        return positions[to] > positions[from];
    }

    /// <summary>
    /// (block, index) 之后的直线路径：跨块只进入唯一的正常后继。去掉检查只关心从检查往后走的路径，别的前驱到合流点时不经过这个检查，
    /// 它后面的访问照常执行，所以可以穿过向前的合流（clang 把判空提到循环之前时，第一次访问在循环头之后）。
    /// Guarded 表示该语句与起点的异常去向相同（同一处理入口，入口 φ 在两条异常边上取同一个值），在两处抛出的异常对处理块不可区分；
    /// 没有异常边的块也可经过，但其中的语句只能不抛出、无副作用（调用方按 Guarded 判断）。
    /// </summary>
    private IEnumerable<(Stmt Statement, bool Guarded)> Following(Block block, int index)
    {
        var origin = block;
        foreach (var (next, statement) in StraightLine.Following(block, index - 1, new(_ => true, true, false) { Join = Forward }))
        {
            var guarded = next == origin || SameUnwind(origin, next);
            if (!guarded && next.Handler is not null) yield break;
            if (statement is not (Nop or Phi or Ir.Jump)) yield return (statement, guarded);
        }
    }

    /// <summary>
    /// 不抛出、无副作用：纯定义（其中的读取都不抛出）与无 IL 效果的运行时操作。分派查找在 IL 中不存在（并入随后的 callvirt），也算在内。
    /// </summary>
    private bool Transparent(Stmt statement, IReadOnlySet<Sym> nonNull) =>
        semantics.Statement(statement, nonNull).CanDiscard;

    internal bool SameUnwind(Block a, Block b)
    {
        // 不含原生抛出点的块没有异常边；移动过去的 IL 检查仍处于相同的托管异常区域，处理入口的复制已在原抛出点保存。
        if (a.Handler is not null && b.Handler is null && regions.All(r => r.Try.Contains(a) == r.Try.Contains(b) && r.Handler.Contains(a) == r.Handler.Contains(b)))
            return true;
        if (a.Handler != b.Handler) return false;
        if (a.Handler is not { } pad) return true;
        var (i, j) = (pad.Predecessors.IndexOf(a), pad.Predecessors.IndexOf(b));
        return i >= 0 && j >= 0 && pad.Statements.OfType<Phi>().All(p => ReferenceEquals(values.Of(p.Sources[i]), values.Of(p.Sources[j])));
    }

    /// <summary>
    /// 在 (block, index) 处已知非空的对象：沿唯一前驱链已执行完的判空、经该对象的读写（未抛出即非空）、分配的结果，
    /// 以及进入这条链的分支条件（与 0 比较的不等一侧）。
    /// </summary>
    private HashSet<Sym> NonNull(Block block, int index)
    {
        var known = new HashSet<Sym>();
        void Executed(Stmt statement)
        {
            if (statement is Call { Op.Kind: OpKind.NullCheck } check && values.Operands(check) is [_, var checkedValue, ..]) known.Add(SymTable.Resolve(checkedValue));
            if (statement is Call { Op.Kind: OpKind.NewObject or OpKind.NewArray } allocation) known.Add(values.Syms.Result(allocation, 0, 64));
            if (statement is Call { Op.Kind: OpKind.Box } boxing && oracle.ClassOperand(boxing) is { } boxed && ManagedTypes.BoxesToObject(boxed)) known.Add(values.Syms.Result(boxing, 0, 64));
            foreach (var read in values.ReadsAt(statement)) known.Add(oracle.Decompose(read.Address).Root);
            if (statement is Store store) known.Add(oracle.Decompose(values.Operands(store)[0]).Root);
        }
        var visited = new HashSet<Block>();
        while (visited.Add(block))
        {
            for (var i = Math.Min(index, block.Statements.Count) - 1; i >= 0; i--) Executed(block.Statements[i]);
            if (block.Predecessors.Count != 1) break;
            var from = block.Predecessors[0];
            if (!from.NormalSuccessors.Contains(block)) break;
            if (from.Statements.LastOrDefault() is Ir.Branch branch && values.Operands(branch) is [var condition]
                && SymTable.Resolve(condition) is OpSym { Op: { Kind: OperatorKind.Compare } test, Args: [var tested, ConstSym { Value: 0 }] }
                && test.Cond is Cond.Eq or Cond.Ne && branch.Target != branch.Fallthrough)
            {
                var taken = block.Start == branch.Target;
                if (taken == (test.Cond == Cond.Ne)) known.Add(SymTable.Resolve(tested));
            }
            block = from;
            index = block.Statements.Count;
        }
        return known;
    }

    /// <summary>
    /// 判空被吸收：从检查往后的每条路径上，第一个经 target 的访问（字段、元素、实例调用的接收者、写入）都对 null 抛出同一异常。
    /// 两点之间只允许无副作用的语句、条件无副作用的分支与只可能抛出 NullReferenceException 的读取：无论哪个对象为 null，两种写法都在任何副作用之前抛出同一种异常。
    /// target 经 φ 流到合流点时，φ 的值就是判过的值（clang 把合流后的判空提到各入边）。吸收成功时 receivers 得到这些值，它们上的调用要写成 callvirt。
    /// 不给 receivers 时直接调用不算访问：调用者无法要求它写成 callvirt。
    /// </summary>
    public bool Absorbed(Block block, int index, Sym target, ISet<Sym>? receivers)
    {
        var nonNull = NonNull(block, index);
        var origin = block;
        var reached = new HashSet<Sym> { target };
        var budget = AbsorptionBudget;
        bool Walk(Block at, int from, IReadOnlySet<Sym> aliases)
        {
            if (--budget < 0) return false;
            var guarded = at == origin || SameUnwind(origin, at);
            if (!guarded && at.Handler is not null) return false;
            for (var i = from; i < at.Statements.Count; i++)
            {
                var statement = at.Statements[i];
                if (statement is Nop or Phi or Ir.Jump) continue;
                if (!guarded)
                {
                    if (Transparent(statement, nonNull)) continue;
                    return false;
                }
                // 读对象头用于类型判断时，下降后不留下解引用（isinst 对 null 不抛出），不能吸收判空；用于分派时并入随后的 callvirt。
                var position = i;
                bool TypeTest(ReadSym read) => oracle.Decompose(read.Address) is (var root, 0, null, _) && oracle.TypeOf(root) is { } type && ManagedTypes.IsReferenceType(type)
                    && (Following(at, position).Select(f => f.Statement).OfType<Call>().FirstOrDefault() is { Op.Kind: OpKind.ThrowIf or OpKind.TypeCheck or OpKind.IsInst }
                        || Following(at, position).Select(f => f.Statement).OfType<Branch>().Any(branch => ClassComparison(branch, root)));
                bool ClassComparison(Branch branch, Sym root) => values.Operands(branch) is [var condition]
                    && SymTable.Resolve(condition) is OpSym { Op: { Kind: OperatorKind.Compare, Cond: Cond.Eq or Cond.Ne }, Args: [var left, var right] }
                    && oracle.ClassIdentity(left, right) is var (owner, _) && ReferenceEquals(SymTable.Resolve(owner), SymTable.Resolve(root));
                var reads = values.ReadsAt(statement).Select(r => semantics.Read(r, nonNull)).ToArray();
                if (values.ReadsAt(statement).Any(r => semantics.Read(r, nonNull).Root is { } root && aliases.Contains(root) && !TypeTest(r))) return true;
                if (reads.Any(r => (r.Effects.Exceptions & ~ExceptionEffect.NullReference) != 0)) return false;
                bool Receiver(int operand) => aliases.Contains(SymTable.Resolve(values.Operands(statement)[operand]));
                switch (statement)
                {
                    case Define or Branch when (semantics.Statement(statement, nonNull).Exceptions & ~ExceptionEffect.NullReference) == 0
                        && (semantics.Statement(statement, nonNull).Kinds & ~EffectKind.Read) == 0: continue;
                    case Store store: return aliases.Contains(oracle.Decompose(values.Operands(store)[0]).Root);
                    case Call { Op: null } call:
                        // 直接调用可覆盖的虚方法可能是 base 调用，不能为了判空改成动态分派；其他方法 IL 里本来就是 callvirt。
                        return receivers is not null && oracle.Callee(call) is { Method: { IsStatic: false, IsOverridable: false } } && oracle.ReceiverUsed(call)
                            && call.Arguments.Length > 0 && Receiver(1);
                    // 委托的接收者不在实参里，排在实参之后。
                    case Call { Op.Kind: OpKind.CallDelegate, DelegateReceiver: not null } invoke:
                        return Receiver(1 + invoke.Arguments.Length);
                    // 分派调用在 IL 中是对接收者的 callvirt；分派查找并入其中，对象为 null 时只抛出 NullReferenceException。
                    case Call { Op.Kind: OpKind.CallVirtual or OpKind.CallInterface or OpKind.CallGenericVirtual or OpKind.CallDelegate or OpKind.InvokeVirtualGeneric } dispatch:
                        return dispatch.Arguments.Length > 0 && Receiver(1);
                    case Call call when (MachineEffects.Operation(call).Exceptions & ~ExceptionEffect.NullReference) == 0
                        && (MachineEffects.Operation(call).Kinds & ~EffectKind.Read) == 0: continue;
                    // 被元素访问吸收的越界检查不写出，等于不存在。
                    case Call call when BoundsCheckAbsorbed(at, i, call): continue;
                    default: return false;
                }
            }
            var successors = at.NormalSuccessors.Distinct().ToArray();
            if (successors.Length == 0) return false;
            foreach (var next in successors)
            {
                if (!Forward(at, next)) return false;
                var side = next.Predecessors.IndexOf(at);
                var extended = next.Statements.OfType<Phi>().Where(p => aliases.Contains(values.Of(p.Sources[side]))).Select(p => values.Of(p.Target)).ToArray();
                reached.UnionWith(extended);
                if (!Walk(next, 0, extended.Length == 0 ? aliases : aliases.Concat(extended).ToHashSet())) return false;
            }
            return true;
        }
        if (!Walk(block, index, reached.ToHashSet())) return false;
        receivers?.UnionWith(reached);
        return true;
    }

    /// <summary>判空的对象在此处已知非空：检查不会失败。</summary>
    public bool KnownNonNull(Block block, int index, Sym target) => NonNull(block, index).Contains(target);

    /// <summary>
    /// 越界检查被吸收：直线路径上随后第一个有副作用或可能抛出的语句是对同一数组、同一下标的元素读写（ldelem/stelem 自行检查下标，III.4.7）。
    /// 两点之间只允许不抛出的语句。length 是该数组长度的读取。
    /// 多维数组的一维长度来自 bounds：codegen 依次检查各维再访问元素（GetAt/SetAt），这一维的检查由随后同一数组、这一维同一下标的元素访问吸收，
    /// 其间可以有同一数组其他维的检查。
    /// </summary>
    public bool BoundsAbsorbed(Block block, int index, Sym position, Sym length)
    {
        var wanted = TypeOracle.ArrayIndex(values.Syms, position);
        // 元素按 64 位下标访问时，检查可以只看它的低 32 位；反过来，检查看了 64 位而元素只用低 32 位，界外的情形不同。
        bool Checked(Sym at) => TypeOracle.ArrayIndex(values.Syms, at) is var used && (ReferenceEquals(used, wanted) || used.Width == 64 && wanted.Width == 32 && ReferenceEquals(values.Syms.Slice(used, 0, 32), wanted));
        Sym array;
        Func<Sym, int, bool> same;
        Func<Stmt, bool> sibling = _ => false;
        if (DimensionOf(length) is var (multi, dimension))
        {
            array = multi;
            same = (address, width) => oracle.Enclosing(address, width)?.Whole is { Kind: LocationKind.MultiElement, Indices: { } indices } element
                && ReferenceEquals(SymTable.Resolve(element.Base!), multi) && Checked(indices[dimension]);
            sibling = statement => statement is Call { Op.Kind: OpKind.BoundsCheck } check && values.Operands(check) is [_, _, var other, ..]
                && DimensionOf(other) is var (owner, _) && ReferenceEquals(owner, multi);
        }
        else if (LengthOf(length) is { } vector)
        {
            array = vector;
            same = (address, width) => oracle.Enclosing(address, width)?.Whole is { Kind: LocationKind.Element } element && ReferenceEquals(SymTable.Resolve(element.Base!), vector)
                && (element.Index is { } at ? Checked(at) : wanted is ConstSym c && c.Value == (ulong)element.ConstantIndex);
        }
        else return false;
        var nonNull = NonNull(block, index);
        nonNull.Add(array);
        foreach (var (statement, guarded) in Following(block, index))
        {
            if (sibling(statement)) continue;
            if (!guarded)
            {
                if (Transparent(statement, nonNull)) continue;
                return false;
            }
            var reads = values.ReadsAt(statement).ToArray();
            if (reads.Any(r => same(r.Address, r.Width))) return true;
            if (reads.Any(r => semantics.Read(r, nonNull).Effects.MayThrow)) return false;
            switch (statement)
            {
                case Define when Transparent(statement, nonNull): continue;
                case Store store: return same(values.Operands(store)[0], store.Value.Width);
                case Call call when MachineEffects.Operation(call).CanDiscard: continue;
                default: return false;
            }
        }
        return false;
    }

    /// <summary>值是哪个多维数组哪一维的长度（bounds 中长度的读取）。</summary>
    private (Sym Array, int Dimension)? DimensionOf(Sym length) =>
        TypeOracle.LengthSource(length) is ReadSym read && oracle.Locate(read.Address, read.Width) is { Kind: LocationKind.Dimension, Base: { } array } bound
            ? (SymTable.Resolve(array), (int)bound.ConstantIndex) : null;

    private bool BoundsCheckAbsorbed(Block block, int index, Call call)
    {
        var operands = values.Operands(call);
        return call.Op switch
        {
            { Kind: OpKind.BoundsCheck } when operands is [_, var position, var length, ..] => BoundsAbsorbed(block, index + 1, position, length),
            { Kind: OpKind.ThrowIf, Operand: "System.IndexOutOfRangeException" } when operands is [_, var condition, ..] && RuntimeOps.BoundsCondition(condition) is var (position, length) =>
                BoundsAbsorbed(block, index + 1, position, length),
            _ => false,
        };
    }

    /// <summary>
    /// 值是哪个数组的长度：长度的读取，或者各入边都是同一数组长度的 φ（循环里每轮重读长度，再把比较提到循环头）。
    /// </summary>
    private Sym? LengthOf(Sym length, HashSet<PhiSym>? visiting = null)
    {
        switch (TypeOracle.LengthSource(length))
        {
            case ReadSym read when oracle.Locate(read.Address, read.Width) is { Kind: LocationKind.Length, Base: { } array }:
                return SymTable.Resolve(array);
            case PhiSym phi when (visiting ??= []).Add(phi):
                Sym? common = null;
                foreach (var source in phi.Sources)
                {
                    if (source is null) return null;
                    if (SymTable.Resolve(source) is PhiSym inner && visiting.Contains(inner)) continue;
                    var array = LengthOf(source, visiting);
                    if (array is null || common is not null && !ReferenceEquals(common, array)) return null;
                    common = array;
                }
                return common;
            default:
                return null;
        }
    }

    /// <summary>
    /// 直线路径上随后第一个有副作用的语句按 IL2CPP 规则触发 owner 的类初始化（ClassInitialization）：
    /// 读写 owner 的静态字段、owner 的引用类型 newobj 或装箱、以及满足 TriggersOnCall 的 owner 方法调用。
    /// 没有静态构造函数的封闭具体类型无需显式初始化；类初始化本身有副作用，两点之间只允许不抛出且无副作用的语句。
    /// </summary>
    public bool Initializes(Block block, int index, TypeRef owner, IReadOnlyDictionary<CallSite, MethodRef>? constructorInputs = null)
    {
        if (owner is DefinitionRef definition && !ClassInitialization.HasClassConstructor(definition.Definition))
            return true;
        bool SameOwner(TypeRef type) => TypeRefs.SameInstantiation(type, owner);
        bool Static(Sym address, int width) =>
            ClassInitialization.TriggersOnStaticField(owner)
            && oracle.Locate(address, width) is { Kind: LocationKind.Static or LocationKind.ThreadStatic, Owner: { } located }
            && SameOwner(located);
        var nonNull = NonNull(block, index);
        foreach (var (statement, guarded) in Following(block, index))
        {
            if (!guarded)
            {
                if (Transparent(statement, nonNull)) continue;
                return false;
            }
            var blocked = false;
            foreach (var read in values.ReadsAt(statement))
            {
                if (Static(read.Address, read.Width)) return true;
                if (semantics.Read(read, nonNull).Effects.MayThrow) { blocked = true; break; }
            }
            if (blocked) return false;
            switch (statement)
            {
                case Define when Transparent(statement, nonNull): continue;
                case Store store:
                    return Static(values.Operands(store)[0], store.Value.Width);
                case Call call when MachineEffects.Operation(call).CanDiscard: continue;
                case Call call when call.Op is { Kind: OpKind.NewObject } && oracle.ClassOperand(call) is { } created:
                    return SameOwner(created) && ClassInitialization.TriggersOnNewObject(owner);
                case Call call when call.Op is { Kind: OpKind.Box } && oracle.ClassOperand(call) is { } boxed:
                    return SameOwner(boxed) && ClassInitialization.TriggersOnBox(owner);
                // 临时下降中的祖先调用同样触发声明类型的初始化。只有构造证明吸收该事件后才能写出。
                case Call { Op: null } call when (constructorInputs?.GetValueOrDefault(call.Site) ?? oracle.Callee(call)) is { } callee:
                    return SameOwner(callee.DeclaringType) && ClassInitialization.TriggersOnCall(callee, caller, oracle.Types.Model.Il2CppVersion);
                default: return false;
            }
        }
        return false;
    }
}
