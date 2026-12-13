using Cpp2CS.Facts;
using Cpp2CS.Ir;
using Cpp2CS.Machine.Flow;
using Cpp2CS.Kernel.Models.Memory;

namespace Cpp2CS.Kernel.Models.Values;

/// <summary>求值器向外界查询的边界：入口值与调用结果。</summary>
public interface IValueEnvironment
{
    /// <summary>存储单元在函数入口的值；null 表示没有依据。</summary>
    Sym? Entry(SymTable syms, Storage storage);

    /// <summary>调用定义 Results[index] 的值；null 表示没有依据。</summary>
    Sym? CallResult(SymTable syms, Call call, int index, IReadOnlyList<Sym> arguments);

    /// <summary>运行时元数据上的读取（地址为已知实体加常量）按事实得到的值；null 表示不是或没有依据。</summary>
    Sym? MetadataRead(SymTable syms, Sym address, int width);
}

/// <summary>
/// 一个机器函数的符号值：每个 SSA 变量、每条语句的每个操作数各对应一个符号值。
/// 按逆后序求值：进入块时填入已求值前驱的 φ 来源，回边来源在全部定义求值后填入；
/// 平凡 φ 转发后重新求值，直到不再出现新的平凡 φ。
/// 求值只读机器函数，不改写它。
/// </summary>
public sealed partial class ValueModel
{
    private const int MaxPasses = 8;

    private readonly MachineFunction function;
    private readonly IValueEnvironment environment;
    private readonly IReadOnlyList<Block> order;
    private readonly HashSet<Block> visited = [];
    private readonly Dictionary<Variable, Sym> values = [];
    private readonly Dictionary<Stmt, Sym[]> operands = new(ReferenceEqualityComparer.Instance);
    private readonly Dictionary<Stmt, Block> blocks = new(ReferenceEqualityComparer.Instance);
    private readonly Dictionary<Stmt, (ReadSym[] All, ReadSym[] Required)> readsAt = new(ReferenceEqualityComparer.Instance);
    private Stmt? site;
    private int ordinal;

    public SymTable Syms { get; } = new();
    public MachineFunction Function => function;
    public int Passes { get; private set; }

    private ValueModel(MachineFunction function, IValueEnvironment environment)
    {
        this.function = function;
        this.environment = environment;
        order = MachineFunction.ReversePostorder(function.EntryBlock, out _);
    }

    public static ValueModel Build(MachineFunction function, IValueEnvironment environment)
    {
        var model = new ValueModel(function, environment);
        model.Run();
        return model;
    }

    public Sym Of(Variable variable) => SymTable.Resolve(values.TryGetValue(variable, out var value) ? value : Missing(variable));

    /// <summary>语句的操作数，顺序同 <see cref="ExprMap.Operands"/>。</summary>
    public IReadOnlyList<Sym> Operands(Stmt statement) => operands.TryGetValue(statement, out var list) ? Array.AsReadOnly(list) : [];

    public Block BlockOf(Stmt statement) => blocks[statement];

    /// <summary>语句自身进行的内存读取（按语句中的次序）；不含经操作数引用的其他语句的读取。模型建成后结果不再变化，按语句缓存。</summary>
    public IReadOnlyList<ReadSym> ReadsAt(Stmt statement) => ReadOccurrences(statement).All;

    /// <summary>语句正常完成必经的读取。条件选择和短路表达式只有条件本身一定求值。</summary>
    internal IReadOnlyList<ReadSym> RequiredReadsAt(Stmt statement) => ReadOccurrences(statement).Required;

    private (ReadSym[] All, ReadSym[] Required) ReadOccurrences(Stmt statement)
    {
        if (readsAt.TryGetValue(statement, out var cached)) return cached;
        var seen = new Dictionary<Sym, bool>();
        var pending = new Stack<(Sym Value, bool Required)>(Operands(statement).Select(value => (value, true)));
        while (pending.TryPop(out var item))
        {
            var sym = SymTable.Resolve(item.Value);
            if (seen.TryGetValue(sym, out var required) && (required || !item.Required)) continue;
            seen[sym] = item.Required;
            switch (sym)
            {
                case ReadSym read: pending.Push((read.Address, item.Required)); break;
                case SliceSym slice: pending.Push((slice.Base, item.Required)); break;
                case ConcatSym concat:
                    foreach (var part in concat.Parts) pending.Push((part, item.Required));
                    break;
                case OpSym op:
                    var conditional = op.Op.Kind is OperatorKind.Select or OperatorKind.And or OperatorKind.Or;
                    for (var i = 0; i < op.Args.Length; i++)
                        pending.Push((op.Args[i], item.Required && (!conditional || i == 0)));
                    break;
            }
        }
        var all = seen.Keys.OfType<ReadSym>().Where(r => ReferenceEquals(r.Site, statement)).OrderBy(r => r.Ordinal).ToArray();
        return readsAt[statement] = (all, all.All(r => seen[r]) ? all : all.Where(r => seen[r]).ToArray());
    }

    private void Run()
    {
        for (Passes = 1; Passes <= MaxPasses; Passes++)
        {
            values.Clear();
            operands.Clear();
            readsAt.Clear();
            visited.Clear();
            foreach (var block in order)
            {
                FillSources(block);
                foreach (var statement in block.Statements)
                {
                    blocks[statement] = block;
                    Evaluate(block, statement);
                }
                visited.Add(block);
            }
            foreach (var block in order) FillSources(block);
            if (!ForwardTrivial()) break;
        }
        // 最后一轮仍可转发 φ。发布模型前统一取最终身份，之后类型求解和下降只读同一份现场。
        foreach (var row in operands.Values)
            for (var i = 0; i < row.Length; i++) row[i] = SymTable.Resolve(row[i]);
    }

    /// <summary>来源（除自身外）只有一个值的 φ 等于该值；互相引用的一组 φ 之外只有一个值时，同样都等于它。</summary>
    private bool ForwardTrivial()
    {
        var changed = false;
        foreach (var phi in Syms.Phis.ToArray())
        {
            if (phi.Forward is not null || phi.Sources.Any(s => s is null)) continue;
            var distinct = phi.Sources.Select(s => SymTable.Resolve(s!)).Where(s => !ReferenceEquals(s, phi)).Distinct().ToArray();
            if (distinct.Length > 1)
            {
                if (!distinct.Any(s => s is PhiSym) || SingleOutside(phi) is not { } value) continue;
                phi.Forward = value;
                changed = true;
                continue;
            }
            phi.Forward = distinct.Length == 1 ? distinct[0] : Syms.Undef(phi.Width);
            changed = true;
        }
        return changed;
    }

    /// <summary>
    /// 循环里保存、恢复寄存器留下的 φ 网：沿 φ 来源可达的范围之外只有一个值时，φ 等于这个值。
    /// 进入范围的每条路径都经过该值，范围内只有复制，因此它的定义支配这些 φ。
    /// </summary>
    private static Sym? SingleOutside(PhiSym start)
    {
        Sym? value = null;
        bool SameSource(Sym input)
        {
            value ??= input;
            return ReferenceEquals(value, input);
        }
        return start.AllSources(SameSource, requireEverySource: true, limit: 64) ? value : null;
    }

    /// <summary>填入已求值前驱的 φ 来源。</summary>
    private void FillSources(Block block)
    {
        foreach (var phi in block.Statements.OfType<Phi>())
        {
            var sym = Syms.Phi(block, phi.Target, phi.Target.Width);
            for (var i = 0; i < phi.Sources.Length; i++)
                if (visited.Contains(block.Predecessors[i]))
                    Syms.SetSource(sym, i, phi.Sources[i] is { } source ? Value(source) : Syms.Unknown("φ 来源缺失", phi.Target.Width));
        }
    }

    private void Evaluate(Block block, Stmt statement)
    {
        site = statement;
        ordinal = 0;
        if (statement is Phi phi)
        {
            values[phi.Target] = Syms.Phi(block, phi.Target, phi.Target.Width);
            return;
        }
        var list = ExprMap.Operands(statement).Select(Eval).ToArray();
        operands[statement] = list;
        switch (statement)
        {
            case OrderedAccess { Stored: null } access:
                var snapshot = Syms.Read(access, ordinal, list[0], access.Width, access.Order);
                operands[statement] = [.. list, snapshot];
                if (access.Defined is { } observed) values[observed] = Syms.ZeroExtend(snapshot, observed.Width);
                break;
            case Define define:
                values[define.Target] = list[0];
                break;
            case CatchEntry catchEntry:
                values[catchEntry.Target] = Syms.Caught(catchEntry);
                break;
            case Call call:
                {
                    var arguments = list.AsSpan(1, call.Arguments.Length).ToArray();
                    for (var r = 0; r < call.Defines.Length; r++)
                        if (call.Defines[r] is { } target)
                            values[target] = environment.CallResult(Syms, call, r, arguments) is { } result
                                ? Syms.Widen(result, target.Width) : Syms.Widen(Syms.Result(call, r + 1, target.Width), target.Width);
                    break;
                }
        }
    }

    private Sym Value(Variable variable) => values.TryGetValue(variable, out var value) ? value : Missing(variable);

    private Sym Missing(Variable variable) => variable.Version switch
    {
        0 => environment.Entry(Syms, variable.Storage) is { } entry ? Syms.Widen(entry, variable.Width) : Syms.Unknown($"入口 {variable.Storage}", variable.Width, UnknownKind.UnboundEntry),
        < 0 => Eval(variable.Read(variable.Width)),
        _ => Syms.Unknown($"{variable} 没有定义", variable.Width, UnknownKind.MissingDefinition),
    };

    private Sym Eval(Expr expression)
    {
        switch (expression)
        {
            case Const c:
                return c.Width <= 64 ? Syms.Const(c.Value, c.Width) : Syms.ZeroExtend(Syms.Const(c.Value, 64), c.Width);
            case Use u:
                {
                    // 标量浮点写入清零向量寄存器的其余位：比定义更宽的向量寄存器读取是零扩展。
                    var defined = Value(u.Variable);
                    return defined.Width < u.Width && u.Variable.Storage.Bank == Bank.Vec ? Syms.ZeroExtend(defined, u.Width) : Syms.Slice(defined, 0, u.Width);
                }
            case Load load:
                {
                    var address = Eval(load.Address);
                    if (environment.MetadataRead(Syms, address, load.Width) is { } known) return known;
                    return Syms.Read(site!, ordinal++, address, load.Width);
                }
            case Binary b:
                return Syms.Binary(b.Op, Eval(b.Left), Eval(b.Right), b.Width);
            case Unary u:
                return Syms.Unary(u.Op, Eval(u.Operand), u.Width);
            case Compare c:
                return Syms.Compare(c.Cond, Eval(c.Left), Eval(c.Right));
            case Ir.Convert c:
                return c.RoundToEven
                    ? Syms.Unknown("带舍入的浮点转整数未建模", c.Width)
                    : Syms.Convert(c.Kind, Eval(c.Operand), c.Width, c.FloatOverflow);
            case Select s:
                return Syms.Select(Eval(s.Condition), Eval(s.True), Eval(s.False), s.Width);
            case Logical l:
                return Syms.Logical(l.IsAnd, Eval(l.Left), Eval(l.Right));
            case Not n:
                return Syms.Not(Eval(n.Operand));
            case Extract x:
                return Syms.Slice(Eval(x.Operand), x.Low, x.Width);
            case Insert i:
                {
                    var target = Eval(i.Base);
                    var value = Eval(i.Value);
                    var high = i.Low + value.Width;
                    var parts = new List<Sym>();
                    if (i.Low > 0) parts.Add(Syms.Slice(target, 0, i.Low));
                    parts.Add(value);
                    if (high < target.Width) parts.Add(Syms.Slice(target, high, target.Width - high));
                    return Syms.Concat(parts);
                }
            case FrameAddress f:
                return Syms.Local(LocalSpace.Frame, f.Offset);
            case StackAllocation a:
                return Syms.Local(LocalSpace.Dynamic(a.Site, a.Element), 0);
            case ClassProperty p:
                return Syms.Unknown($"运行时 类属性 {p}", p.Width, p);
            case Entry e:
                return environment.Entry(Syms, e.Storage) is { } entry ? Syms.Widen(entry, e.Width) : Syms.Unknown($"入口 {e.Storage}", e.Width, UnknownKind.UnboundEntry);
            case Symbol s:
                return Syms.Entity(s);
            case Unknown u:
                return Syms.Unknown(u.Reason, u.Width, u.Source);
            case Intrinsic i:
                return Syms.Intrinsic(i.Name, i.Arguments.Select(Eval).ToArray(), i.Width);
            case Flags or TestFlags or ConditionalFlags or MergeFlags or ExplicitFlags:
                return Syms.Unknown("未归一的标志位", Math.Max(1, expression.Width));
            default:
                return Syms.Unknown($"表达式 {expression.GetType().Name}", Math.Max(1, expression.Width));
        }
    }
}
