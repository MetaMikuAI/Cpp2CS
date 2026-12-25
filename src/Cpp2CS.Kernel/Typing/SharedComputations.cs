using Cpp2CS.Ir;
using Cpp2CS.Recovery.Values;

namespace Cpp2CS.Recovery.Typing;

/// <summary>
/// 要落成局部的运算。符号值是共用节点的图，下降写成树：一个结果用到几次就展开几次，
/// 每一步都多次用到前一步结果的运算（散列函数）展开之后是指数级的。
/// 只有展开超过上限的方法才这样做，其余方法照旧展开：源码里的局部从机器码看不出来，不凭空引入。
/// 这样的方法里，窄运算（取低几位当下标、循环移位的一段）从它所属的运算取，不再按那个宽度把整条链重算一遍。
/// </summary>
internal static class SharedComputations
{
    /// <summary>一条语句的一个操作数展开之后最多多少个节点。</summary>
    internal const int Limit = 4096;
    /// <summary>展开之后不到这么多个节点的运算，重复写比另取一个局部简单。</summary>
    private const int Worth = 8;

    /// <param name="materialized">已经落成局部的读取：用到时只是一个局部，它的地址在读取处求值。</param>
    public static IReadOnlySet<OpSym> Plan(ValueModel values, IReadOnlySet<ReadSym> materialized)
    {
        var (_, size, evaluated) = Expand(values, materialized, false);
        if (evaluated.All(r => size[r] <= Limit)) return new HashSet<OpSym>();

        (var order, size, evaluated) = Expand(values, materialized, true);
        var times = new Dictionary<Sym, double>(ReferenceEqualityComparer.Instance);
        void Count(Sym value, double by) => times[value] = times.GetValueOrDefault(value) + by;
        foreach (var root in evaluated) Count(root, 1);
        var shared = new HashSet<OpSym>();
        for (var i = order.Count - 1; i >= 0; i--)
        {
            var value = order[i];
            var written = times.GetValueOrDefault(value);
            if (written > 1 && size[value] >= Worth && value is OpSym { Width: 32 or 64 } op) shared.Add(op);
            if (values.Syms.Origin(value) is var (whole, _)) shared.Add(whole);
            if (value is OpSym chosen && shared.Contains(chosen)) written = 1;
            foreach (var part in Parts(values.Syms, value, materialized, true)) Count(part, written);
        }
        return shared;
    }

    /// <summary>各语句求值的符号值：子节点在前的次序、展开之后的大小、直接求值的那些。φ 和落成局部的读取在用到它们的地方是一个局部，来源与地址另在别处求值。</summary>
    private static (List<Sym> Order, Dictionary<Sym, double> Size, List<Sym> Evaluated) Expand(ValueModel values, IReadOnlySet<ReadSym> materialized, bool whole)
    {
        var order = new List<Sym>();
        var size = new Dictionary<Sym, double>(ReferenceEqualityComparer.Instance);
        var roots = new Queue<Sym>();
        foreach (var statement in values.Function.Blocks.SelectMany(b => b.Statements))
            if (statement is not (Define or Assign or Phi or Nop))
                foreach (var operand in values.Operands(statement)) roots.Enqueue(operand);
        var evaluated = new List<Sym>();
        while (roots.TryDequeue(out var root))
        {
            evaluated.Add(root);
            var pending = new Stack<(Sym Value, bool Ready)>([(root, false)]);
            while (pending.TryPop(out var next))
            {
                if (size.ContainsKey(next.Value)) continue;
                var parts = Parts(values.Syms, next.Value, materialized, whole);
                if (next.Ready || parts.Length == 0)
                {
                    size[next.Value] = 1 + parts.Sum(p => size.GetValueOrDefault(p, 1));
                    order.Add(next.Value);
                    if (next.Value is PhiSym phi) foreach (var source in phi.Sources.OfType<Sym>()) roots.Enqueue(SymTable.Resolve(source));
                    if (next.Value is ReadSym read && materialized.Contains(read)) roots.Enqueue(SymTable.Resolve(read.Address));
                    continue;
                }
                pending.Push((next.Value, true));
                foreach (var part in parts) pending.Push((part, false));
            }
        }
        return (order, size, evaluated);
    }

    /// <summary>在同一处求值的组成部分。<paramref name="whole"/>：窄运算从它所属的运算取。</summary>
    public static Sym[] Parts(SymTable syms, Sym value, IReadOnlySet<ReadSym> materialized, bool whole) => value switch
    {
        OpSym when whole && syms.Origin(value) is var (origin, _) => [origin],
        OpSym op => op.Args.Select(SymTable.Resolve).ToArray(),
        ConcatSym concat => syms.Rearranged(concat) is var (rotated, lows) ? Enumerable.Repeat<Sym>(rotated, lows.Length).ToArray() : concat.Parts.Select(SymTable.Resolve).ToArray(),
        SliceSym slice => [SymTable.Resolve(slice.Base)],
        ReadSym read when !materialized.Contains(read) => [SymTable.Resolve(read.Address)],
        _ => [],
    };
}
