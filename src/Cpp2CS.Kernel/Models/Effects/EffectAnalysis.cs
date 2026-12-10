using Cpp2CS.Ir;
using Cpp2CS.Machine.Algebra;
using Cpp2CS.Machine.Flow;
using Cpp2CS.Machine.Ssa;
using Cpp2CS.Kernel.Lowering;
using Cpp2CS.Kernel.Models.Runtime;
using Cpp2CS.Kernel.Models.Typing;
using Cpp2CS.Kernel.Models.Values;

namespace Cpp2CS.Kernel.Models.Effects;

/// <summary>
/// 副作用与异常的次序模型。原生代码的显式检查与类初始化可以并入随后的 IL 操作，条件是两点之间的语句对可观察行为透明：
/// 没有副作用，且抛出的异常不改变结果。三种证明共用同一条直线路径、同一读取异常分类与非空事实：
/// 判空被随后经同一对象的访问吸收；越界检查被随后对同一数组同一下标的元素访问吸收；显式类构造被随后按 IL 语义触发同一初始化的访问代替。
/// </summary>
internal sealed partial class EffectAnalysis(MethodAnalysis analysis, TypeOracle oracle, IReadOnlyList<ExceptionRegionPlan> regions)
{
    /// <summary>判空吸收最多走过的块数。</summary>
    private const int AbsorptionBudget = 32;

    private readonly ValueModel values = analysis.Values;
    private UseIndex? useIndex;
    internal UseIndex Uses => useIndex ??= new(values.Function.Blocks.SelectMany(b => b.Statements));

    private readonly MachineEffects semantics = new(analysis.Values, oracle);
    private readonly NonNullFacts nonNullFacts = new(analysis.Values, oracle);
    private Dictionary<Block, int>? positions;
    private Dominators? dominators;

    /// <summary>
    /// 边在逆后序上向前：任何环都含一条不向前的边。值的定义支配它的使用，从使用走到定义要经过环，
    /// 所以只走向前的边时，一路上看到的同一个符号值就是起点的那一个，合流不改变这一点。
    /// </summary>
    private bool Forward(Block from, Block to)
    {
        positions ??= values.Function.Blocks.Select((block, i) => (block, i)).ToDictionary(p => p.block, p => p.i);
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
        foreach (var (next, statement) in StraightLine.Following(block, index - 1, allowLandingPad: true, join: Forward))
        {
            var guarded = next == origin || SameUnwind(origin, next);
            if (!guarded && next.Handler is not null) yield break;
            if (statement is Call lookup && IsDispatchLookup(lookup)) yield break;
            if (statement is not (Nop or Phi or Ir.Jump)) yield return (statement, guarded);
        }
    }

    /// <summary>
    /// 不抛出、无副作用：纯定义（其中的读取都不抛出）与无 IL 效果的运行时操作。
    /// </summary>
    private bool Transparent(Stmt statement, IReadOnlySet<Sym> nonNull) =>
        semantics.Statement(statement, nonNull).CanDiscard;

    /// <summary>普通与委托构造沿所有正常路径核实分配时点；已证明的私有字段初始化前缀另由构造模板复核。</summary>
    internal ConstructionBlocker? ConstructionProblem(Call allocation, Call constructor, MethodRef callee, bool provenPrelude)
    {
        var source = values.BlockOf(allocation);
        var destination = values.BlockOf(constructor);
        ConstructionBlocker? Unwind(Block block, Call call) => AllocationPairing.UnwindProblem(analysis.Function.Range,
            source, allocation, block, call, (left, right) => ReferenceEquals(values.Of(left), values.Of(right)));
        if (provenPrelude) return Unwind(destination, constructor);
        HashSet<Sym>? known = null;
        bool MayCross(Stmt statement)
        {
            if (statement is Phi or Ir.Jump) return true;
            if (statement is not (Define or Branch or Call)) return false;
            if (ExprMap.Operands(statement).SelectMany(ExprMap.Walk).Any(e => e is Intrinsic or Unknown or StackAllocation or ClassProperty)) return false;
            var nonNull = known ??= nonNullFacts.At(source, source.Statements.IndexOf(allocation));
            if (statement is Call { Op.Kind: OpKind.NullCheck or OpKind.InterfaceInvokeData } step && DelegateLookup(constructor) is { } binding)
            {
                // IL 的 ldvirtftn 先对绑定的接收者判空，再由 newobj 分配。只跨过这个操作自身的检查和查找。
                if (ReferenceEquals(step, binding.Lookup)) return true;
                if (step is { Op.Kind: OpKind.NullCheck, Arguments: [Use] } && values.Operands(step) is [_, var target]
                    && ReferenceEquals(SymTable.Resolve(target), binding.Receiver))
                {
                    var at = values.BlockOf(step);
                    if (SameDispatchUnwind(at, step, values.BlockOf(binding.Lookup), binding.Lookup)
                        && Absorbed(at, at.Statements.IndexOf(step) + 1, binding.Receiver, null)) return true;
                }
            }
            if (statement is Call call && (call.Op is null || !analysis.Environment.Shape(call).IsRuntime
                || semantics.Operation(call, nonNull) != EffectSummary.None)) return false;
            return Transparent(statement, nonNull)
                && values.ReadsAt(statement).All(read => semantics.StableAcrossMetadataEffects(read, nonNull));
        }
        bool SameConstruction(Call call)
        {
            if (ReferenceEquals(call, constructor)) return true;
            if (analysis.Environment.Shape(call).Signature?.This is not { } receiver || oracle.Callee(call) is not { } other
                || !other.Equals(callee) || !TypeRefs.SameInstantiation(other.DeclaringType, callee.DeclaringType)) return false;
            var args = values.Arguments(call);
            return SymTable.Resolve(values.ArgumentContent(call, receiver, args)) is ResultSym { IsAllocatedObject: true } result && ReferenceEquals(result.Site, allocation)
                && DelegateLookup(constructor) is null;
        }
        return AllocationPairing.PathProblem(source, allocation, constructor, Forward, MayCross, SameConstruction, Unwind);
    }

    internal bool SameUnwind(Block a, Block b)
    {
        // 不含原生抛出点的块没有异常边；移动过去的 IL 检查仍处于相同的托管异常区域，处理入口的复制已在原抛出点保存。
        if (a.Handler is not null && b.Handler is null && regions.All(r => r.Try.Contains(a) == r.Try.Contains(b) && r.Handler.Contains(a) == r.Handler.Contains(b)))
            return true;
        return NativePaths.SameExceptionInputs(a, b, (left, right) => ReferenceEquals(values.Of(left), values.Of(right)));
    }


    /// <summary>
    /// 判空被吸收：从检查往后的每条路径上，第一个经 target 的访问（字段、元素、实例调用的接收者、写入）都对 null 抛出同一异常。
    /// 两点之间只允许无副作用的语句、条件无副作用的分支与只可能抛出 NullReferenceException 的读取：无论哪个对象为 null，两种写法都在任何副作用之前抛出同一种异常。
    /// target 经 φ 流到合流点时，φ 的值就是判过的值（clang 把合流后的判空提到各入边）。只有承担这次判空的直接调用才需写成 callvirt。
    /// 不给 directCalls 时直接调用不算访问：调用者无法要求它写成 callvirt。
    /// </summary>
    public bool Absorbed(Block block, int index, Sym target, ISet<Call>? directCalls)
    {
        var nonNull = nonNullFacts.At(block, index);
        var origin = block;
        var witnesses = new HashSet<Call>(ReferenceEqualityComparer.Instance);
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
                if (statement is Call lookup && IsDispatchLookup(lookup))
                {
                    var discharge = DispatchLookup(lookup);
                    return discharge.Receiver is { } receiver && aliases.Contains(receiver)
                        && SameDispatchUnwind(origin, origin.Statements[index - 1], at, lookup);
                }
                // 原生对象头读取本身没有托管解引用。分派由下面对同一接收者的实际 callvirt 证明。
                if (ReadWitness(statement, nonNull, ExceptionEffect.NullReference,
                    (_, effect) => effect.DereferencedReceiver is { } root && aliases.Contains(root)) is { } witnessed) return witnessed;
                bool Receiver(int operand) => aliases.Contains(SymTable.Resolve(values.Operands(statement)[operand]));
                switch (statement)
                {
                    case Define or Branch when (semantics.Statement(statement, nonNull).Exceptions & ~ExceptionEffect.NullReference) == 0
                        && (semantics.Statement(statement, nonNull).Kinds & ~EffectKind.Read) == 0: continue;
                    case Store store: return semantics.StoredReceiver(store) is { } root && aliases.Contains(root);
                    case Call { Op: null } call:
                        // 直接调用可覆盖的虚方法可能是 base 调用，不能为了判空改成动态分派；其他方法 IL 里本来就是 callvirt。
                        if (directCalls is null || oracle.Callee(call) is not { Method: { IsStatic: false, IsOverridable: false } } callee
                            || analysis.Environment.Shape(call) is not { Signature.Arguments: [{ Index: -1 } self, ..] } shape) return false;
                        var content = values.ArgumentContent(call, self, values.Arguments(call));
                        // 被检查的值必须确实出现在 CIL 的接收者处，参数在机器调用行中的位置由 ABI 决定。
                        if (!aliases.Contains(SymTable.Resolve(content))
                            || oracle.Supply(shape, self, TypeOracle.ArgumentType(call, callee, self.Index), content)
                                != ArgumentSupply.Content) return false;
                        witnesses.Add(call);
                        return true;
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
                if (!Walk(next, 0, extended.Length == 0 ? aliases : aliases.Concat(extended).ToHashSet())) return false;
            }
            return true;
        }
        if (!Walk(block, index, new HashSet<Sym> { target })) return false;
        directCalls?.UnionWith(witnesses);
        return true;
    }

    // true 表示遇到必经的匹配读取，false 表示先遇到屏障；null 表示可以继续检查本语句的操作。
    private bool? ReadWitness(Stmt statement, IReadOnlySet<Sym> known, ExceptionEffect permitted,
        Func<ReadSym, MachineEffects.ReadEffect, bool> matches)
    {
        if (ExprMap.Operands(statement).SelectMany(ExprMap.Walk).Any(e => e is Unknown or Intrinsic or StackAllocation or ClassProperty
            || e is Binary binary && EffectSummary.Binary(binary.Op).MayThrow)) return false;
        var reads = values.ReadsAt(statement);
        if (reads.Count == 0) return null;
        var required = values.RequiredReadsAt(statement);
        foreach (var read in reads)
        {
            if (read.Order != MemoryOrder.None) return false;
            var effect = semantics.Read(read, known);
            if (required.Contains(read) && matches(read, effect)) return true;
            if ((effect.Effects.Exceptions & ~permitted) != 0 || (effect.Effects.Kinds & ~EffectKind.Read) != 0) return false;
        }
        return null;
    }

    /// <summary>判空的对象在此处已知非空：检查不会失败。</summary>
    public bool KnownNonNull(Block block, int index, Sym target) => nonNullFacts.At(block, index).Contains(SymTable.Resolve(target));

    /// <summary>
    /// K8 严格非空证明：不凭先前未检查的内存解引用推导非空，只接受支配此处的显式判空、
    /// 新分配对象（NewObject / NewArray / 必然装箱为对象的 Box）或支配分支的非空边。
    /// </summary>
    public bool HasProvenNonNull(Block block, int index, Sym target)
    {
        var resolved = SymTable.Resolve(target);
        if (HasProvenNonNullInBlock(block, Math.Min(index, block.Statements.Count), resolved))
            return true;

        var tree = dominators ??= Dominators.Compute(values.Function);
        var child = block;
        while (!child.IsLandingPad)
        {
            var idom = tree.Idom[child.Index];
            if (idom < 0 || idom == child.Index)
                break;
            var parent = values.Function.Blocks[idom];

            // 支配分支的非空边（如 if (arr == null) return 0; return arr.Length;）
            if (parent.Statements.LastOrDefault() is Branch branch
                && values.Operands(branch) is [var condition]
                && SymTable.Resolve(condition) is OpSym { Op: { Kind: OperatorKind.Compare, Cond: Cond.Eq or Cond.Ne } test, Args: [var left, var right] })
            {
                Sym? tested = right is ConstSym { Value: 0 } ? left
                    : left is ConstSym { Value: 0 } ? right
                    : null;
                if (tested is not null && ReferenceEquals(SymTable.Resolve(tested), resolved)
                    && BranchEdge.Get(parent, branch, test.Cond == Cond.Ne) is { } edge
                    && edge.DominatesEntry(child, tree))
                    return true;
            }

            var bodyDominates = parent.Handler is null
                || parent.NormalSuccessors.Any(to => BranchEdge.NormalEntryDominates(parent, to, child, tree));
            if (bodyDominates && HasProvenNonNullInBlock(parent, parent.Statements.Count, resolved))
                return true;

            child = parent;
        }
        return false;
    }

    private bool HasProvenNonNullInBlock(Block block, int end, Sym resolvedTarget)
    {
        for (var i = 0; i < end; i++)
        {
            var statement = block.Statements[i];
            if (statement is Call { Op.Kind: OpKind.NullCheck } check
                && values.Operands(check) is [_, var tested, ..]
                && ReferenceEquals(SymTable.Resolve(tested), resolvedTarget))
                return true;
            if (statement is Call allocated && (allocated.Op?.Kind is OpKind.NewObject or OpKind.NewArray
                || allocated.Op?.Kind == OpKind.Box && ManagedTypes.AlwaysBoxesToObject(oracle.ClassOperand(allocated)))
                && ReferenceEquals(values.Syms.Result(allocated, 0, 64), resolvedTarget))
                return true;
        }
        return false;
    }

    /// <summary>
    /// K8 严格越界检查证明：要求支配此处的显式越界检查（BoundsCheck / ThrowIf(IndexOutOfRangeException)）
    /// 或支配路径上的无符号上界分支，已对同一数组、同一维的同一下标（或更大的非负常量上界）做过检查。
    /// </summary>
    public bool HasProvenBounds(Block block, int index, Sym array, Sym? indexSym, long constIndex, int? dimension)
    {
        var resolvedArray = SymTable.Resolve(array);
        var wanted = indexSym is not null
            ? TypeOracle.ArrayIndex(indexSym)
            : values.Syms.Const(unchecked((ulong)constIndex), 32);

        if (HasProvenBoundsInBlock(block, Math.Min(index, block.Statements.Count), resolvedArray, wanted, dimension))
            return true;

        // 支配分支路径条件（例如 if ((uint)i >= (uint)arr.Length) Grow(); arr[i] = v;）
        foreach (var guard in oracle.PathConditions(block))
        {
            if (RuntimeOps.BoundsCondition(guard.Condition, outside: !guard.Taken) is { Index.Width: 32, Length.Width: 32 } test
                && MatchesBoundsProof(test.Index, test.Length, resolvedArray, wanted, dimension))
                return true;
        }

        var tree = dominators ??= Dominators.Compute(values.Function);
        var child = block;
        while (!child.IsLandingPad)
        {
            var idom = tree.Idom[child.Index];
            if (idom < 0 || idom == child.Index)
                break;
            var parent = values.Function.Blocks[idom];

            var bodyDominates = parent.Handler is null
                || parent.NormalSuccessors.Any(to => BranchEdge.NormalEntryDominates(parent, to, child, tree));
            if (bodyDominates && HasProvenBoundsInBlock(parent, parent.Statements.Count, resolvedArray, wanted, dimension))
                return true;

            child = parent;
        }
        return false;
    }

    private bool HasProvenBoundsInBlock(Block block, int end, Sym resolvedArray, Sym wanted, int? dimension)
    {
        for (var i = 0; i < end; i++)
        {
            if (block.Statements[i] is not Call call)
                continue;
            var operands = values.Operands(call);
            switch (call.Op)
            {
                case { Kind: OpKind.BoundsCheck } when operands is [_, var pos, var len, ..]:
                    if (MatchesBoundsProof(pos, len, resolvedArray, wanted, dimension))
                        return true;
                    break;
                case { Kind: OpKind.ThrowIf } op
                    when RuntimeOps.ExceptionName(op.Operand) == "System.IndexOutOfRangeException"
                    && operands is [_, var cond, ..] && RuntimeOps.BoundsCondition(cond) is var (pos, len):
                    if (MatchesBoundsProof(pos, len, resolvedArray, wanted, dimension))
                        return true;
                    break;
            }
        }
        return false;
    }

    private bool MatchesBoundsProof(Sym checkPos, Sym checkLen, Sym resolvedArray, Sym wanted, int? dimension)
    {
        if (Extent(checkLen) is not { } bound
            || !ReferenceEquals(bound.Array, resolvedArray)
            || bound.Dimension != dimension)
            return false;
        var pos = TypeOracle.ArrayIndex(checkPos);
        if (ReferenceEquals(pos, wanted))
            return true;
        if (wanted is ConstSym k && pos is ConstSym m && k.Value <= m.Value && m.Value <= uint.MaxValue)
            return true;
        return false;
    }

    /// <summary>
    /// 越界检查被吸收：直线路径上随后第一个有副作用或可能抛出的语句是对同一数组、同一下标的元素读写（ldelem/stelem 自行检查下标，III.4.7）。
    /// 两点之间只允许不抛出的语句。length 是该数组长度的读取。
    /// 多维数组的一维长度来自 bounds：codegen 依次检查各维再访问元素（GetAt/SetAt），这一维的检查由随后同一数组、这一维同一下标的元素访问吸收，
    /// 其间可以有同一数组其他维的检查。
    /// </summary>
    public bool BoundsAbsorbed(Block block, int index, Sym position, Sym length)
    {
        var wanted = TypeOracle.ArrayIndex(position);
        if (Extent(length) is not { } bound) return false;
        // 只匹配同宽的无符号比较。数组引用、维号和下标须来自相同 SSA；数组的长度不可变。
        if (position.Width == 32 && length.Width == 32 && oracle.PathConditions(block).Any(guard =>
            RuntimeOps.BoundsCondition(guard.Condition, outside: !guard.Taken) is { Index.Width: 32, Length.Width: 32 } test
            && ReferenceEquals(TypeOracle.ArrayIndex(test.Index), wanted) && Extent(test.Length) is { } held
            && ReferenceEquals(held.Array, bound.Array) && held.Dimension == bound.Dimension)) return true;
        var array = bound.Array;
        Func<Sym, int, bool> same;
        Func<Stmt, bool> sibling = _ => false;
        if (bound.Dimension is { } dimension)
        {
            same = (address, width) => oracle.Locate(address, width) is { Kind: LocationKind.MultiElement, Indices: { } indices } element
                && ReferenceEquals(SymTable.Resolve(element.Base!), array) && ReferenceEquals(SymTable.Resolve(indices[dimension]), wanted);
            sibling = statement => statement is Call { Op.Kind: OpKind.BoundsCheck } check && values.Operands(check) is [_, _, var other, ..]
                && DimensionOf(other) is var (owner, _) && ReferenceEquals(owner, array);
        }
        else
        {
            same = (address, width) => oracle.Locate(address, width) is { Kind: LocationKind.Element } element && ReferenceEquals(SymTable.Resolve(element.Base!), array)
                && (element.Index is { } at ? ReferenceEquals(TypeOracle.ArrayIndex(at), wanted) : wanted is ConstSym c && c.Value == (ulong)element.ConstantIndex);
        }
        var nonNull = nonNullFacts.At(block, index);
        nonNull.Add(array);
        foreach (var (statement, guarded) in Following(block, index))
        {
            if (sibling(statement)) continue;
            if (!guarded)
            {
                if (Transparent(statement, nonNull)) continue;
                return false;
            }
            if (ReadWitness(statement, nonNull, ExceptionEffect.None, (r, _) => same(r.Address, r.Width)) is { } witnessed)
                return witnessed;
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

    private (Sym Array, int? Dimension)? Extent(Sym length) => DimensionOf(length) is { } multi
        ? (multi.Array, multi.Dimension) : VectorLength.Owner(oracle, length) is { } array ? (array, null) : null;

    /// <summary>值是哪个多维数组哪一维的长度（bounds 中长度的读取）。</summary>
    private (Sym Array, int Dimension)? DimensionOf(Sym length) =>
        TypeOracle.ArrayIndex(length) is ReadSym read && oracle.Locate(read.Address, read.Width) is { Kind: LocationKind.Dimension, Base: { } array } bound
            ? (SymTable.Resolve(array), (int)bound.ConstantIndex) : null;

    private bool BoundsCheckAbsorbed(Block block, int index, Call call)
    {
        var operands = values.Operands(call);
        return call.Op switch
        {
            { Kind: OpKind.BoundsCheck } when operands is [_, var position, var length, ..] => BoundsAbsorbed(block, index + 1, position, length),
            { Kind: OpKind.ThrowIf } op when RuntimeOps.ExceptionName(op.Operand) == "System.IndexOutOfRangeException"
                && operands is [_, var condition, ..] && RuntimeOps.BoundsCondition(condition) is var (position, length) =>
                BoundsAbsorbed(block, index + 1, position, length),
            _ => false,
        };
    }

    /// <summary>
    /// 直线路径上随后第一个有副作用的语句按 IL 语义触发 owner 的类初始化（ECMA-335 II.10.5.3）：访问 owner 的静态字段；
    /// 精确初始化的类型还包括静态方法、构造函数和值类型实例方法调用。两点之间只允许不抛出的语句。
    /// </summary>
    public Stmt? InitializationTrigger(Block block, int index, TypeRef owner)
    {
        var precise = owner is DefinitionRef d && (d.Definition.Attributes & System.Reflection.TypeAttributes.BeforeFieldInit) == 0;
        if (!owner.HasInstantiation()) return null;
        bool Static(Sym address, int width) => oracle.Locate(address, width) is { Kind: LocationKind.Static, Owner: { } o }
            && TypeRefs.SameInstantiation(o, owner);
        var nonNull = nonNullFacts.At(block, index);
        foreach (var (statement, guarded) in Following(block, index))
        {
            if (!guarded)
            {
                if (Transparent(statement, nonNull)) continue;
                return null;
            }
            if (ReadWitness(statement, nonNull, ExceptionEffect.None, (r, _) => Static(r.Address, r.Width)) is { } witnessed)
                return witnessed ? statement : null;
            switch (statement)
            {
                case Define when Transparent(statement, nonNull): continue;
                case Store store: return Static(values.Operands(store)[0], store.Value.Width) ? statement : null;
                case Call call when MachineEffects.Operation(call).CanDiscard: continue;
                case Call { Op: null } call when oracle.Callee(call) is { } callee:
                    return precise && callee.Method.TriggersTypeInitialization && TypeRefs.SameInstantiation(callee.DeclaringType, owner) ? statement : null;
                default: return null;
            }
        }
        return null;
    }
}
