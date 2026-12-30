using Cpp2CS.Ir;
using Cpp2CS.Recovery.Values;

namespace Cpp2CS.Recovery.Typing;

/// <summary>
/// 编译器把结构体局部拆进几个寄存器之后，合流处每个叶子各自合流，整体的身份丢了：之后读它的私有字段没有接收者可认。
/// 各叶子在每条入边上都是同一个结构体的对应位段时，还原成一个结构体合流，叶子是它的片。没有用到的叶子各边上都不读，不要求它们也合流过。
/// </summary>
public sealed partial class TypeOracle
{
    /// <summary>散开的叶子：合流的低 Width 位是结构体从第 Bit 位起的一个字段（内层的结构体常常整个放进一个宽寄存器），更高的位在每条入边上都是零。</summary>
    private sealed record LeafPhi(PhiSym Phi, int Bit, int Width);

    /// <summary>把 used 里散开的叶子合流换成结构体合流的片；有改动时为 true，调用方重新求值。只处理有不可访问字段的结构体，其余按叶子写同样成立。</summary>
    public bool JoinLeafPhis(IEnumerable<PhiSym> used)
    {
        var changed = false;
        foreach (var group in used.Where(p => p.Forward is null && p.Sources.All(s => s is not null) && ProjectedField(p) is null).Distinct().GroupBy(p => p.Block).ToArray())
            foreach (var (structure, leaves) in Shapes(group.ToArray()))
            {
                if (leaves.Any(l => l.Phi.Forward is not null) || Edges(structure, leaves) is not { } sources) continue;
                var whole = values.Syms.Phi(group.Key, (structure.ToString(), string.Join(",", leaves.Select(l => l.Phi.Id))), types.Size(structure) * 8);
                for (var j = 0; j < sources.Length; j++) values.Syms.SetSource(whole, j, sources[j] ?? whole);
                foreach (var (phi, bit, width) in leaves)
                {
                    Sym part = values.Syms.Projection(whole, bit, width);
                    phi.Forward = phi.Width == width ? part : values.Syms.Concat(part, values.Syms.Zero(phi.Width - width));
                }
                foreach (var piece in group.Where(p => p.Forward is null))
                    if (piece.Projection is var (held, low) && leaves.FirstOrDefault(l => ReferenceEquals(l.Phi, held)) is { } outer && low + piece.Width <= outer.Width) piece.Forward = values.Syms.Projection(whole, outer.Bit + low, piece.Width);
                foreach (var (wide, bit) in leaves.Where(l => l.Phi.Projection is not null).Select(l => (l.Phi.Projection!.Value.Whole, l.Bit - l.Phi.Projection!.Value.Low)).Distinct())
                    if (Spans(whole, structure, leaves, wide, bit)) wide.Forward = values.Syms.Projection(whole, bit, wide.Width);
                changed = true;
            }
        // 与下降时问的次序不同：循环里暂时求不出的类型、因此认不出的单元类型与调用目标会记成没有。没有改动也不留下，下降时重新求。
        ClearCaches();
        return changed;
    }

    /// <summary>
    /// 叶子是更宽的合流 wide 的片，wide 全在结构体之内（从第 bit 位起）、每条边上都是那一段：它也换成结构体合流的片。
    /// 只换叶子的话，整个返回或整体复制时一半来自 wide、一半来自结构体合流，并不回一个结构体。
    /// </summary>
    private bool Spans(PhiSym whole, DefinitionRef structure, LeafPhi[] leaves, PhiSym wide, int bit)
    {
        if (wide.Forward is not null || bit < 0 || bit + wide.Width > whole.Width) return false;
        for (var j = 0; j < wide.Sources.Length; j++)
        {
            var (held, expected) = (SymTable.Resolve(wide.Sources[j]!), SymTable.Resolve(values.Syms.Slice(whole.Sources[j]!, bit, wide.Width)));
            if (ReferenceEquals(held, expected) || ReferenceEquals(held, wide) && ReferenceEquals(SymTable.Resolve(whole.Sources[j]!), whole)) continue;
            if (SymTable.Segments(held).SequenceEqual(SymTable.Segments(expected), ReferenceEqualityComparer.Instance)) continue;
            // 整个结构体是几次读取合成的一次读取：换成 wide 的那次读取之后仍合成同一次。
            if (held is not ReadSym || SymTable.Resolve(whole.Sources[j]!) is not ReadSym read) return false;
            var others = leaves.Where(l => l.Bit + l.Width <= bit || l.Bit >= bit + wide.Width).Append(new(wide, bit, wide.Width)).ToArray();
            if (!ReferenceEquals(WholeRead(Joined(others, [.. others.Select(l => values.Syms.Slice(l.Phi.Sources[j]!, 0, l.Width))], whole.Width), structure), read)) return false;
        }
        return true;
    }

    /// <summary>某条入边上，几个合流的来源是同一个结构体的不同叶子：按这条边给出候选的结构体，外层的在前。</summary>
    private IEnumerable<(DefinitionRef Structure, LeafPhi[] Leaves)> Shapes(IReadOnlyList<PhiSym> phis)
    {
        if (phis.Count < 2) return [];
        var found = new Dictionary<string, (DefinitionRef Structure, int Depth, List<LeafPhi> Leaves)>();
        for (var j = 0; j < phis[0].Sources.Length; j++)
            foreach (var phi in phis)
            {
                var source = SymTable.Resolve(phi.Sources[j]!);
                var piece = source is ConcatSym { Parts: [var low, .. var rest] } && rest.All(SymTable.IsZero) ? SymTable.Resolve(low) : source;
                foreach (var (structure, depth, origin, bit) in Holders(piece))
                {
                    if (types.Project(structure, bit, piece.Width)?.Width != piece.Width) continue;
                    var key = $"{j}|{depth}|{origin}|{structure}";
                    if (!found.TryGetValue(key, out var entry)) found[key] = entry = (structure, depth, []);
                    entry.Leaves.Add(new(phi, bit, piece.Width));
                }
            }
        // 内层结构体整个合流时，它的片不另算。
        foreach (var entry in found.Values)
            entry.Leaves.RemoveAll(l => entry.Leaves.Any(o => o.Width > l.Width && o.Bit <= l.Bit && l.Bit + l.Width <= o.Bit + o.Width));
        return found.Values.Where(f => f.Leaves.Count > 1 && f.Leaves.Select(l => l.Bit).Distinct().Count() == f.Leaves.Count
                && types.Projections(f.Structure).Any(l => l.Path.Any(p => !ManagedAccess.Field(types, method, p, p.DeclaringType))))
            .OrderByDescending(f => f.Leaves.Count).ThenBy(f => f.Depth).Select(f => (f.Structure, f.Leaves.ToArray())).ToArray();
    }

    /// <summary>这一段是哪些结构体的一部分：读取按位置外面各层值类型字段，其余按值自己的类型。Origin 区分不同的结构体值。</summary>
    private IEnumerable<(DefinitionRef Structure, int Depth, string Origin, int Bit)> Holders(Sym piece)
    {
        var (value, low) = Holder(piece);
        if (value is ReadSym read)
        {
            var at = values.Syms.Binary(BinOp.Add, read.Address, values.Syms.Const((ulong)(low / 8), 64), 64);
            if (low % 8 != 0 || Locate(at, piece.Width) is not { Path: { Count: > 1 } path }) yield break;
            for (var k = 1; k < path.Count; k++)
                if (path[k - 1] is { DeclaringType: DefinitionRef owner } field && field.Field.Type.Substitute(owner.Arguments, []) is DefinitionRef structure
                    && types.Kind(structure) == TypeKind.Struct && types.Project(structure, path.Skip(k).ToArray()) is { } leaf)
                    yield return (structure, k, Decompose(values.Syms.Binary(BinOp.Sub, at, values.Syms.Const((ulong)(leaf.Bit / 8), 64), 64)).ToString(), leaf.Bit);
        }
        else if (TypeOf(value) is DefinitionRef held && types.Kind(held) == TypeKind.Struct)
            yield return (held, 0, value.Id.ToString(), low);
    }

    private static (Sym Value, int Low) Holder(Sym piece) => SymTable.Resolve(piece) switch
    {
        SliceSym slice => (SymTable.Resolve(slice.Base), slice.Low),
        PhiSym { Projection: var (whole, low) } => (SymTable.Resolve(whole), low),
        var entire => (entire, 0),
    };

    /// <summary>每条入边上的整个结构体；为 null 的是沿循环带回的结构体合流自己。有一条边上取不到整个结构体时不成立。</summary>
    private Sym?[]? Edges(DefinitionRef structure, LeafPhi[] leaves)
    {
        var total = types.Size(structure) * 8;
        if (total <= 0) return null;
        var sources = new Sym?[leaves[0].Phi.Sources.Length];
        var known = false;
        for (var j = 0; j < sources.Length; j++)
        {
            if (leaves.All(l => ReferenceEquals(SymTable.Resolve(l.Phi.Sources[j]!), l.Phi))) continue;
            foreach (var (phi, _, width) in leaves)
                for (var at = width; at < phi.Width; at += 64)
                    if (!SymTable.IsZero(values.Syms.Slice(phi.Sources[j]!, at, Math.Min(64, phi.Width - at)))) return null;
            var parts = leaves.Select(l => SymTable.Resolve(values.Syms.Slice(l.Phi.Sources[j]!, 0, l.Width))).ToArray();
            if (parts.All(p => p is UndefSym)) { sources[j] = values.Syms.Undef(total); continue; }
            if (parts.All(SymTable.IsZero)) { sources[j] = values.Syms.Zero(total); continue; }
            if ((WholeValue(leaves, parts, total) ?? WholeRead(Joined(leaves, parts, total), structure, true) ?? Wrapped(parts[0], Joined(leaves, parts, total))) is not { } whole
                || TypeOf(whole) is not { } type || !type.Equals(structure) && Inside(structure, type) is null && Inside(type, structure) is null) return null;
            (sources[j], known) = (whole, true);
        }
        return known ? sources : null;

        // 有的边上读的位置声明成只包着它一个字段的外层结构体（Awaiter 里只有一个 Task），两者占同一段内存：按外层整个读出，写到合流时取里面那一层。
        Sym? Wrapped(Sym part, Sym joined) => Holders(part).Where(h => Inside(h.Structure, structure) is not null).Select(h => WholeRead(joined, h.Structure, true)).FirstOrDefault(r => r is not null);
    }

    /// <summary>各叶子是同一个值在对应位置上的位段时，这个值里的整个结构体；值可以更宽（同一个栈槽先后放过大小不同的结构体）。</summary>
    private Sym? WholeValue(LeafPhi[] leaves, Sym[] parts, int total)
    {
        var (value, low) = Holder(parts[0]);
        var start = low - leaves[0].Bit;
        if (value is ReadSym || start < 0 || start % 8 != 0 || start + total > value.Width) return null;
        for (var i = 1; i < parts.Length; i++)
            if (Holder(parts[i]) is var (other, at) && (!ReferenceEquals(other, value) || at - leaves[i].Bit != start)) return null;
        return SymTable.Resolve(values.Syms.Slice(value, start, total));
    }

    private Sym Joined(LeafPhi[] leaves, Sym[] parts, int total)
    {
        var pieces = new List<Sym>();
        var at = 0;
        foreach (var (leaf, part) in leaves.Zip(parts).OrderBy(p => p.First.Bit))
        {
            if (leaf.Bit > at) pieces.Add(values.Syms.Undef(leaf.Bit - at));
            pieces.Add(part);
            at = leaf.Bit + leaf.Width;
        }
        if (at < total) pieces.Add(values.Syms.Undef(total - at));
        return values.Syms.Concat(pieces);
    }
}
