using System.Collections.Immutable;

namespace Cpp2CS.Managed;

/// <summary>
/// 同一泛型定义的两份方法体是否只差一段：longer 多执行一段语句，其余写入、调用、检查、分支和返回逐个相同，次序也相同。
/// 局部按它的来源比较，读取记下之前已发生几个事件，所以同两个事件之间的读取先后不论。
/// 不看保护区。差异来自源码里的类型条件时，多出的一段对 T 的种类没有要求；对 T 判空、装箱、转换、取大小或受约束调用的差异来自编码，不算。
/// </summary>
internal sealed class SingleDifference
{
    private const int Budget = 4096;

    private sealed record Cursor(IReadOnlyDictionary<ulong, ManagedBlock> Blocks, ManagedBlock Block, int Index, ImmutableDictionary<Variable, int> Names, int Clock)
    {
        public (ulong, int) At => (Block.Address, Index);
    }

    private readonly Dictionary<string, int> ids = [];
    private readonly ManagedValue placeholder;
    private HashSet<((ulong, int), (ulong, int))> matched = [];
    private ManagedStatement? segment;
    private int steps;

    private SingleDifference(ManagedValue placeholder) => this.placeholder = placeholder;

    public static bool Holds(ManagedBody longer, ManagedBody shorter, ManagedTypes types)
    {
        static Cursor Start(ManagedBody body) => new(body.Blocks.ToDictionary(b => b.Address), body.Blocks[0], 0, ImmutableDictionary<Variable, int>.Empty, 0);
        var difference = new SingleDifference(new ArgumentValue(int.MinValue, types.Object, 64));
        return difference.Match(Start(longer), Start(shorter)) && difference.segment is not null;
    }

    private bool Match(Cursor left, Cursor right)
    {
        if (++steps > Budget || Stop(ref left) is not { } first || Stop(ref right) is not { } second) return false;
        if (!matched.Add((left.At, right.At))) return true;
        if (Key(first, left) != Key(second, right)) return Extra(first, left, right);
        if (first is ManagedReturn or ManagedThrow) return true;
        return Next(first, left).Zip(Next(second, right)).All(p => Match(p.First, p.Second));
    }

    /// <summary>从 left 起多出的一段：每条路径都回到与 right 相同的后续，且段内至少有一次写入或调用。</summary>
    private bool Extra(ManagedStatement first, Cursor left, Cursor right)
    {
        if (segment is not null) return false;
        segment = first;
        var acts = false;
        var seen = new HashSet<(ulong, int)> { left.At };
        var pending = new Stack<(ManagedStatement Statement, Cursor At)>([(first, left)]);
        while (pending.TryPop(out var current))
        {
            if (!Neutral(current.Statement)) return false;
            acts |= current.Statement is ManagedStore or ManagedCall;
            foreach (var following in Next(current.Statement, current.At))
            {
                if (Rejoins(following, right)) continue;
                var at = following;
                if (Stop(ref at) is not { } statement) return false;
                if (seen.Add(at.At)) pending.Push((statement, at));
            }
        }
        return acts;
    }

    private bool Rejoins(Cursor left, Cursor right)
    {
        var before = new HashSet<((ulong, int), (ulong, int))>(matched);
        if (Match(left with { Clock = right.Clock }, right)) return true;
        matched = before;
        return false;
    }

    /// <summary>走过只给局部赋值的语句和跳转，停在下一个事件；不认识的语句不比较。</summary>
    private ManagedStatement? Stop(ref Cursor at)
    {
        for (; steps < Budget; steps++)
        {
            if (at.Index >= at.Block.Statements.Count) return null;
            switch (at.Block.Statements[at.Index])
            {
                case ManagedAssignment assignment when Quiet(assignment.Value):
                    at = at with { Index = at.Index + 1, Names = at.Names.SetItem(assignment.Target.Variable, Name(assignment.Value, at)) };
                    break;
                case ManagedJump jump: at = Follow(at, jump.Edge); break;
                case ManagedAssignment or ManagedStore or ManagedCall or ManagedCheck or ManagedBranch or ManagedSwitch or ManagedReturn or ManagedThrow: return at.Block.Statements[at.Index];
                default: return null;
            }
        }
        return null;
    }

    private Cursor Follow(Cursor at, ManagedEdge edge) => at with
    {
        Block = at.Blocks[edge.Target], Index = 0,
        Names = at.Names.SetItems(edge.Copies.Select(c => KeyValuePair.Create(c.Target.Variable, Name(c.Value, at))).ToArray()),
    };

    private IEnumerable<Cursor> Next(ManagedStatement statement, Cursor at)
    {
        if (ManagedValues.Edges(statement) is { Count: > 0 } edges) return edges.Select(e => Follow(at, e));
        var result = statement switch { ManagedAssignment a => a.Target, ManagedCall c => c.Result, _ => null };
        return [at with { Index = at.Index + 1, Clock = at.Clock + 1, Names = result is null ? at.Names : at.Names.SetItem(result.Variable, Id($"结果 {at.Clock}")) }];
    }

    private string Key(ManagedStatement statement, Cursor at)
    {
        var values = statement is ManagedAssignment a ? [a.Value] : ManagedValues.Of(statement);
        var detail = statement switch
        {
            ManagedCall c => $"{c.Invocation.Method}|{c.Invocation.Virtual}|{c.Invocation.Constraint}|{c.Result?.Type}",
            ManagedCheck c => c.Exception.ToString(),
            ManagedSwitch w => w.Cases.Count.ToString(System.Globalization.CultureInfo.InvariantCulture),
            _ => "",
        };
        return $"{statement.GetType().Name}|{detail}|{string.Join(',', values.Select(v => Name(v, at)))}";
    }

    private int Name(ManagedValue value, Cursor at)
    {
        if (value is LocalValue local) return at.Names.TryGetValue(local.Variable, out var known) ? known : Id($"未赋值 {local.Type}");
        var shell = ManagedValues.Map(value, _ => placeholder).ToString();
        var paths = value is ComposedValue composed ? string.Join(';', composed.Leaves.Select(l => string.Join('.', l.Path))) : "";
        var clock = value is FieldValue or StaticFieldValue or IndirectValue or ArrayElementValue or MultiArrayElementValue ? at.Clock : -1;
        return Id($"{shell}|{paths}|{clock}|{string.Join(',', ManagedValues.Children(value).Select(c => Name(c, at)))}");
    }

    private int Id(string key) => ids.TryGetValue(key, out var id) ? id : ids[key] = ids.Count;

    /// <summary>求值没有副作用也不抛转换异常。</summary>
    private static bool Quiet(ManagedValue value) => !ManagedValues.Walk(value).Any(v =>
        v is NewObjectValue or StaticCallValue or NewArrayValue or NewMultiArrayValue or DelegateValue or BoxValue or UnboxValue or UnboxAddressValue or CheckedCastValue or HoleValue);

    /// <summary>语句的行为不取决于 T 是哪一种类型。</summary>
    private static bool Neutral(ManagedStatement statement) => statement is not ManagedCall { Invocation.Constraint: not null }
        && !ManagedValues.Of(statement).Concat(ManagedValues.CopiedValues(statement)).SelectMany(ManagedValues.Walk).Any(v =>
            v is BoxValue or UnboxValue or UnboxAddressValue or IsInstValue or CheckedCastValue or SizeOfValue or HoleValue
            || v is ComparisonValue { Left.Type: var left, Right.Type: var right } && (left is GenericParameterRef || right is GenericParameterRef));
}
