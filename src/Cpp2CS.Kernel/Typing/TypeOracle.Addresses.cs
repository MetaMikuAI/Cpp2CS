using Cpp2CS.Facts;
using Cpp2CS.Ir;
using Cpp2CS.Recovery.Values;

namespace Cpp2CS.Recovery.Typing;

/// <summary>
/// 不落在单一实体上的地址值：fixed 取得的首元素指针、合流的位置地址、数组上的指针游标。
/// 它们都是 clang 优化后的形态，IL 中分别对应 fixed 语句、栈上合流的托管指针和按下标的元素访问。
/// </summary>
public sealed partial class TypeOracle
{
    /// <summary>
    /// fixed (T* p = array) 的首元素指针：长度为零时为空指针，否则为首元素地址。
    /// 空数组引用由读取长度时的判空排除，长度的读取仍要写出（见 <see cref="TypeUseAnalysis"/>）。
    /// </summary>
    public (Sym Array, ArrayRef Type)? PinnedArray(OpSym select)
    {
        if (select is not { Op.Kind: OperatorKind.Select, Width: 64, Args: [var condition, var empty, var data] }
            || SymTable.Resolve(empty) is not ConstSym { Value: 0 }
            || SymTable.Resolve(condition) is not OpSym { Op: { Kind: OperatorKind.Compare, Cond: Cond.Eq }, Args: [var length, var zero] }
            || SymTable.Resolve(zero) is not ConstSym { Value: 0 }) return null;
        var (root, offset, index, _) = Decompose(data);
        if (offset != Layout.ArrayData || index is not null || TypeOf(root) is not ArrayRef { IsVector: true } array
            || !types.Unmanaged(array.Element)) return null;
        var bits = SymTable.Resolve(length) is SliceSym { Low: 0, Base: var whole } ? SymTable.Resolve(whole) : SymTable.Resolve(length);
        return bits is ReadSym read && Decompose(read.Address) is (var owner, var maxLengthOffset, null, _)
            && maxLengthOffset == Layout.ArrayMaxLength
            && ReferenceEquals(SymTable.Resolve(owner), SymTable.Resolve(root)) ? (root, array) : null;
    }

    /// <summary>路径拆分期间不把合流的地址当作托管指针：能拆分时各路径各自访问单一实体。</summary>
    public bool MergedAddresses { get; set; } = true;

    /// <summary>
    /// 来源都是位置地址的 φ 是托管指针：IL 把位置的地址留在栈上跨分支合流，或 clang 把不同路径上的同构访问下沉成一次经 φ 的访问。
    /// 指向的类型取各来源从外到内的位置类型中第一个共同的。常量零是从未被访问的栈合流初值，只作为空指针保留。
    /// </summary>
    private TypeRef? AddressMerge(PhiSym phi)
    {
        if (!MergedAddresses || phi.Width != 64 || phi.Projection is not null || phi.Sources.Any(s => s is null)) return null;
        var arms = new List<Sym>();
        for (var edge = 0; edge < phi.Sources.Length; edge++)
        {
            var source = EdgeSource(phi, edge);
            if (ReferenceEquals(source, phi) || source is ConstSym { Value: 0 }) continue;
            if (source is OpSym { Op.Kind: OperatorKind.Select, Args: [_, var first, var second] })
            {
                // 选择的一路是空指针时，托管指针与空指针不能在栈上合流。
                if (SymTable.IsZero(first) || SymTable.IsZero(second)) return null;
                arms.Add(SymTable.Resolve(first));
                arms.Add(SymTable.Resolve(second));
            }
            else arms.Add(source);
        }
        return CommonAddress(arms);
    }

    /// <summary>
    /// 以 0 或 1 为下标的访问落在两个不同的位置上：编译器把挨着的两个字段里按条件取一个（c ? o.B : o.A）合成一次访问。
    /// 按条件选出地址再经它访问，只碰选中的那一个。
    /// </summary>
    private Location? Either(Sym root, long offset, Sym index, int scale, int width)
    {
        if (choosing || !MergedAddresses || scale * 8 != width || !ZeroOrOne(index, [])) return null;
        choosing = true;
        try { return Choose(root, offset, index, scale, width); }
        finally { choosing = false; }
    }

    /// <summary>正在按条件取地址。取定一路之后的地址不再按条件拆开：沿自己递推的地址每次都能再拆出一层，不会停。</summary>
    private bool choosing;

    private Location? Choose(Sym root, long offset, Sym index, int scale, int width)
    {
        var syms = values.Syms;
        Sym At(long place) => syms.Binary(BinOp.Add, root, syms.Const(unchecked((ulong)place), 64), 64);
        var (first, second) = (At(offset), At(offset + scale));
        // 数组元素不在其中：取引用类型元素的地址要核对数组的实际类型，与直接读元素不同。
        if (Locate(first, width) is not { Kind: LocationKind.Instance or LocationKind.Reference } || Locate(second, width) is not { Kind: LocationKind.Instance or LocationKind.Reference }
            || CommonAddress([first, second]) is not { } reference || StorageBits(reference.Element) != width) return null;
        return new(LocationKind.Reference, syms.Select(syms.Slice(index, 0, 1), second, first, 64), null, 0, null, [], reference.Element) { Through = reference };
    }

    /// <summary>值只能是 0 或 1：一位的、布尔的，以及由它们扩展、按位组合或合流来的。</summary>
    private bool ZeroOrOne(Sym value, Dictionary<Sym, bool> seen)
    {
        value = SymTable.Resolve(value);
        if (seen.TryGetValue(value, out var known)) return known;
        // 绕回自己的合流不算。
        seen[value] = false;
        return seen[value] = value.Width == 1 || value switch
        {
            ConstSym constant => constant.Value <= 1,
            // 按位组合时会拆成最低一位和其余各位：0 或 1 的其余各位是零。
            ConcatSym concat => ZeroOrOne(concat.Parts[0], seen) && concat.Parts.Skip(1).All(p => SymTable.IsZero(p) || SymTable.Resolve(p) is SliceSym { Low: > 0 } rest && ZeroOrOne(rest.Base, seen)),
            SliceSym { Low: 0 } slice => ZeroOrOne(slice.Base, seen) || Flag(),
            PhiSym phi => phi.Sources.All(s => s is not null && ZeroOrOne(s, seen)),
            OpSym { Op: { Kind: OperatorKind.Binary, Binary: BinOp.And }, Args: [var left, var right] } => ZeroOrOne(left, seen) || ZeroOrOne(right, seen),
            OpSym { Op: { Kind: OperatorKind.Binary, Binary: BinOp.Or or BinOp.Xor }, Args: [var left, var right] } => ZeroOrOne(left, seen) && ZeroOrOne(right, seen),
            _ => Flag(),
        };

        bool Flag() => TypeOf(value) is { } type && types.Kind(type) == TypeKind.Bool;
    }

    /// <summary>几路都是位置的地址时，它们共同指向的类型的引用。</summary>
    private ByRefRef? CommonAddress(IReadOnlyList<Sym> arms)
    {
        IReadOnlyList<TypeRef>? common = null;
        foreach (var arm in arms)
        {
            if (AddressedTypes(arm) is not { Count: > 0 } chain) return null;
            common = common is null ? chain : common.Where(chain.Contains).ToArray();
            if (common.Count == 0) return null;
        }
        return common?.FirstOrDefault(t => arms.All(a => Addressed(a, t) is not null)) is { } element ? new ByRefRef(element) : null;
    }

    /// <summary>
    /// φ 入边上的来源。IL 栈合流用的临时变量初值为空，clang 把赋值外提后成为按条件在地址与空之间选择；
    /// 条件已由进入这条边的分支决定时，来源就是决定的一路。
    /// </summary>
    public Sym EdgeSource(PhiSym phi, int edge)
    {
        var source = SymTable.Resolve(phi.Sources[edge]!);
        if (source is not OpSym { Op.Kind: OperatorKind.Select, Args: [var condition, var first, var second] }) return source;
        var (block, next) = (phi.Block.Predecessors[edge], phi.Block);
        for (var steps = 0; steps < 16; steps++)
        {
            if (block.Statements.LastOrDefault() is Branch branch && branch.Target != branch.Fallthrough
                && Implied(values.Operands(branch)[0], branch.Target == next.Start, condition) is { } known)
                return SymTable.Resolve(known ? first : second);
            if (block.Predecessors.Count != 1) break;
            (block, next) = (block.Predecessors[0], block);
        }
        return source;
    }

    /// <summary>已知 known 的真假时 wanted 的真假；只比较同一操作数与常量的有符号比较，不能判定时为 null。</summary>
    private static bool? Implied(Sym known, bool truth, Sym wanted)
    {
        (known, wanted) = (SymTable.Resolve(known), SymTable.Resolve(wanted));
        if (ReferenceEquals(known, wanted)) return truth;
        if (known is not OpSym { Op: { Kind: OperatorKind.Compare, Cond: var held }, Args: [var left, var right] }
            || wanted is not OpSym { Op: { Kind: OperatorKind.Compare, Cond: var asked }, Args: [var other, var bound] }
            || !ReferenceEquals(SymTable.Resolve(left), SymTable.Resolve(other))
            || SymTable.Resolve(right) is not ConstSym a || SymTable.Resolve(bound) is not ConstSym b
            || Interval(held, a.Signed, truth) is not var (low, high)) return null;
        if (Interval(asked, b.Signed, true) is var (trueLow, trueHigh) && low >= trueLow && high <= trueHigh) return true;
        if (Interval(asked, b.Signed, false) is var (falseLow, falseHigh) && low >= falseLow && high <= falseHigh) return false;
        return null;
    }

    /// <summary>有符号比较 x cond c 取值为 truth 时 x 的范围；不是一段区间时为 null。</summary>
    private static (long Low, long High)? Interval(Cond cond, long c, bool truth) => (truth ? cond : cond switch
    {
        Cond.Slt => Cond.Sge, Cond.Sle => Cond.Sgt, Cond.Sgt => Cond.Sle, Cond.Sge => Cond.Slt, Cond.Eq => Cond.Ne, Cond.Ne => Cond.Eq, _ => Cond.FOrdered,
    }) switch
    {
        Cond.Slt when c > long.MinValue => (long.MinValue, c - 1),
        Cond.Sle => (long.MinValue, c),
        Cond.Sgt when c < long.MaxValue => (c + 1, long.MaxValue),
        Cond.Sge => (c, long.MaxValue),
        Cond.Eq => (c, c),
        _ => null,
    };

    /// <summary>值在期望的托管指针类型下是位置的地址时的位置。引用指向的结构体开头正是要的类型时（awaiter 里的 task），取里面那个字段的地址：两者地址相同。</summary>
    public Location? AddressArm(Sym value, TypeRef? expected) =>
        expected is ByRefRef { Element: var element } && SymTable.Resolve(value) is var sym
        && (sym is OpSym { Op: { Kind: OperatorKind.Binary, Binary: BinOp.Add } }
            or EntitySym { Symbol.Kind: SymbolKind.StaticFields or SymbolKind.ThreadStaticFields }
            || sym is PhiSym phi && !ReferenceEquals(Decompose(phi).Root, phi)
            || TypeOf(sym) is ByRefRef { Element: var outer } && !outer.Equals(element) && Inside(outer, element) is not null) ? Addressed(sym, element) : null;

    /// <summary>地址处类型为 element 的位置；表示链上的外层按字段进入。</summary>
    private Location? Addressed(Sym address, TypeRef element)
    {
        if (Locate(address, StorageBits(element)) is not { Kind: not (LocationKind.Length or LocationKind.StringLength) } place) return null;
        if (place.Type.Equals(element)) return place;
        return Inside(place.Type, element) is var (path, inner) ? place with { Path = [.. place.Path, .. path], Type = inner } : null;
    }

    /// <summary>地址是哪个位置的开头：先找 element 类型的，没有时取由外到内第一个说得出的。落在位置中间时为 null。</summary>
    public Location? Pointed(Sym address, TypeRef element) =>
        Addressed(address, element) ?? AddressedTypes(address)?.Select(t => Addressed(address, t)).FirstOrDefault(l => l is not null);

    /// <summary>从地址开始的位置类型，由外到内；地址不是位置的起点时为 null。</summary>
    private IReadOnlyList<TypeRef>? AddressedTypes(Sym address)
    {
        var (root, offset, index, scale) = Decompose(address);
        if (root is EntitySym { Symbol: { Kind: SymbolKind.StaticFields or SymbolKind.ThreadStaticFields, Value: TypeRef owner } statics })
            return index is null ? SlotTypes(owner, offset, statics.Kind == SymbolKind.ThreadStaticFields ? SlotKind.ThreadStatic : SlotKind.Static) : null;
        if (RegionOf(root) is not { } region || Within(region, root, offset, index, scale, 0) is not var (_, _, inside)) return null;
        return region.Kind == LocationKind.Instance ? SlotTypes(region.Element, inside + region.Start, SlotKind.Instance) : ValueTypes(region.Element, inside);
    }

    private enum SlotKind : byte { Instance, Static, ThreadStatic }

    private IReadOnlyList<TypeRef>? SlotTypes(TypeRef owner, long offset, SlotKind kind)
    {
        for (TypeRef? current = owner; current is DefinitionRef d; current = kind == SlotKind.Instance ? d.Definition.BaseType?.Substitute(d.Arguments, []) : null)
        {
            if (types.Layouts.Of(d) is not { } layout) return null;
            foreach (var slot in kind switch { SlotKind.ThreadStatic => layout.ThreadStatics, SlotKind.Static => layout.Statics, _ => layout.Fields })
            {
                var size = ManagedTypes.IsReferenceType(slot.Type) ? 8 : types.Size(slot.Type);
                if (size > 0 && offset >= slot.Offset && offset < slot.Offset + size) return ValueTypes(slot.Type, offset - slot.Offset);
            }
        }
        return null;
    }

    /// <summary>值类型 type 内 offset 字节处开始的位置类型；offset 为零时含自身。</summary>
    private IReadOnlyList<TypeRef>? ValueTypes(TypeRef type, long offset)
    {
        IReadOnlyList<TypeRef>? nested = null;
        if (type is DefinitionRef structure && types.Kind(structure) == TypeKind.Struct && types.Layouts.Of(structure) is { } layout)
            foreach (var field in layout.Fields)
            {
                var at = offset + Layout.ObjectHeaderSize - field.Offset;
                if (at < 0 || at >= (ManagedTypes.IsReferenceType(field.Type) ? 8 : types.Size(field.Type))) continue;
                nested = ValueTypes(field.Type, at);
                break;
            }
        return offset == 0 ? [type, .. nested ?? []] : nested;
    }

    /// <summary>
    /// 合流的地址或偏移的解：恒等于 Base + Size · Index + Offset（模 2^64）。没有 Base 时它是加在别处基址上的字节偏移。
    /// Index 与它在同一个块合流；Exact 时是 64 位的，否则可以是 32 位的：数组和字符串没有 2^31 个元素，差别只在界外。Moving：在循环里移动，不只是几条路径合到一起。
    /// Lowest 是不带变量的初值里最低的一个（没有这样的初值时为 null）：后面的偏移加上去还在第一个元素之前一个以上的，碰到的是数组头，不是元素；恰好前一个是 a[i - 1]。
    /// </summary>
    private sealed record Walk(Sym? Base, Sym Index, long Offset, int Size, bool Exact, bool Moving, long? Lowest);

    /// <summary>一条入边上的下标：另一个成员的下标（From）加 Index 加 Element；有 Condition 时按它在两路里选。</summary>
    private sealed record Step(PhiSym? From, Sym? Index, long Element, (Sym Condition, Step True, Step False)? Choice = null);

    private readonly Dictionary<(PhiSym Phi, int Size, long Origin, bool Exact), Walk?> walks = [];
    /// <summary>正在求解的与它们的层次，与正在求类型的值排在一起。</summary>
    private readonly Dictionary<(PhiSym Phi, int Size, long Origin, bool Exact), int> searching = [];

    /// <summary>
    /// 合流的地址；size 不为零时是合流的偏移，按这么大的元素、从 origin 起数。
    /// 求的途中又问到它时先当作没有；那时得出的“没有解”和“求不出类型”依赖这一层，求完再定去留。
    /// </summary>
    private Walk? Walked(PhiSym phi, int size = 0, long origin = 0, bool exact = false)
    {
        var key = (phi, size, origin, exact);
        if (walks.TryGetValue(key, out var known)) return known;
        if (searching.TryGetValue(key, out var held))
        {
            Rely((held, held));
            return null;
        }
        if (undetermined.TryGetValue(key, out var needs))
        {
            Rely(needs);
            return null;
        }
        var (outside, level) = (relied, Level);
        relied = Independent;
        searching.Add(key, level);
        var found = size == 0 ? Based(phi) : SolveWalk(phi, null, size, origin, exact);
        searching.Remove(key);
        needs = Leave(level, found is null);
        if (found is not null) walks[key] = found;
        else Retain(key, needs);
        relied = outside;
        Rely(needs);
        return found;
    }

    private Walk? Based(PhiSym phi)
    {
        // 往前找到的基址不成立时（fixed 语句在空引用上给出空指针），直接从合流得到的引用或指针起步。
        var merged = phi.Sources.OfType<Sym>().SelectMany(s => Linear(s).Terms).Where(t => t.Factor == 1 && t.Atom is PhiSym && !ReferenceEquals(t.Atom, phi)).Select(t => t.Atom).Distinct()
            .Where(a => TypeOf(a) is ByRefRef or PointerRef);
        foreach (var root in new[] { BaseOf(phi, []) }.Concat(merged))
            if (root is not null && RegionOf(root) is { } region && SolveWalk(phi, root, ElementSize(region.Element), region.Start, region.Kind == LocationKind.Reference) is { } walk) return walk;
        return null;
    }

    /// <summary>
    /// 沿入边收集互相引用的合流（环里移动的指针、只在条件成立时才更新的偏移都是），先假设它们共用一个基址和元素内偏移，再逐条入边核对，有一条对不上就没有解。
    /// 每条入边是另一个成员加整数个元素，或一个初值：基址（只有偏移时没有）加整数个元素，再加同样的元素内偏移；按条件选的两路各自如此。
    /// </summary>
    private Walk? SolveWalk(PhiSym start, Sym? root, int size, long origin, bool exact)
    {
        if (start.Width != 64 || size <= 0) return null;
        var syms = values.Syms;
        var members = new List<PhiSym> { start };
        var edges = new List<(PhiSym Phi, int Edge, Step Step)>();
        var (inside, lowest) = ((int?)null, (long?)null);
        for (var m = 0; m < members.Count; m++)
            for (var edge = 0; edge < members[m].Sources.Length; edge++)
            {
                if (members.Count > 16 || members[m].Sources[edge] is not { } source || Trace(source, 0) is not { } step) return null;
                edges.Add((members[m], edge, step));
            }
        // 绕来绕去始终是同一个地址的，就是那个基址本身，不是在它里面移动。
        if (inside is null || edges.All(e => e.Step is { Index: null, Choice: null } step && step.Element == (step.From is null ? edges.First(o => o.Step.From is null).Step.Element : 0))) return null;

        // 编译器常常另有一个计数器做越界检查：它与下标每一步都相差同一个常数时就用它，不另建。
        PhiSym Counter(PhiSym member, int width) => syms.Phi(member.Block, (member.Origin, nameof(Walk), size, origin, width), width);
        Sym Position(Step step, int width) => step.Choice is var (condition, first, second)
            ? syms.Select(condition, Position(first, width), Position(second, width), width)
            : Sum(step.From is null ? null : Counter(step.From, width), Sum(step.Index, step.Element, width), width);
        (Sym Index, long Shift)? Build(int width, bool keep)
        {
            foreach (var (phi, edge, step) in edges) syms.SetSource(Counter(phi, width), edge, Position(step, width));
            var own = Counter(start, width);
            var built = members.Select(m => (Sym)Counter(m, width)).ToHashSet();
            foreach (var phi in start.Block.Statements.OfType<Phi>())
                if (values.Of(phi.Target) is { } other && other.Width >= width && Uniform(other, []) && syms.Slice(other, 0, width) is PhiSym { Projection: null or { Low: 0 } } counter
                    && !built.Contains(counter) && Congruence.Shift(syms, own, counter, built) is { } shift) return (counter, shift);
            return keep ? (own, 0) : null;
        }
        var (found, moved) = Build(64, exact) ?? Build(32, true)!.Value;
        viewDominators ??= Machine.Ssa.Dominators.Compute(values.Function);
        var moving = members.Any(m => m.Block.Predecessors.Any(p => viewDominators.Dominates(m.Block.Index, p.Index)));
        return new(root, found, origin + inside.Value + size * moved, size, exact, moving, lowest);

        // 条件值存进寄存器时只有一位，与合流的宽度不一致的不能按片比较。
        bool Uniform(Sym value, HashSet<Sym> seen) => value is not PhiSym merged || !seen.Add(merged)
            || merged.Sources.All(s => s is not null && SymTable.Resolve(s) is var source && source.Width == merged.Width && Uniform(source, seen));

        Step? Trace(Sym value, int depth)
        {
            // 指针减去它自己的基址，是循环里走过的字节数。
            var given = Linear(value);
            value = Unfolded(value, (_, walk) => given.Terms.Any(t => t.Factor == -1 && ReferenceEquals(t.Atom, walk.Base))) ?? value;
            Sym? Term(Func<Sym, bool> wanted) => Linear(value).Terms.FirstOrDefault(t => t.Factor == 1 && wanted(t.Atom)).Atom;
            var from = (root is null ? null : Term(a => ReferenceEquals(a, root))) ?? Term(a => a is PhiSym inner && members.Contains(inner)) ?? Term(a => a is PhiSym { Width: 64 });
            var member = ReferenceEquals(from, root) ? null : from as PhiSym;
            if ((from is not null || root is null) && Divided(Linear(from is null ? value : syms.Binary(BinOp.Sub, value, from, 64)), size, member is null ? origin : 0, exact) is var (index, element, rest)
                && (member is not null ? rest == 0 : (inside ?? rest) == rest))
            {
                if (member is null) inside = rest;
                else if (!members.Contains(member)) members.Add(member);
                if (member is null && index is null) lowest = Math.Min(lowest ?? long.MaxValue, origin + element * size + rest);
                return new(member, index, element);
            }
            return depth < 4 && Chosen(value) is var (condition, first, second) && Trace(first, depth + 1) is { } left && Trace(second, depth + 1) is { } right
                ? new(null, null, 0, (condition, left, right)) : null;
        }
    }

    /// <summary>width 位的下标 index（没有时为零）加常数。</summary>
    private Sym Sum(Sym? index, long element, int width) => Sum(index, values.Syms.Const(unchecked((ulong)element), width), width);

    private Sym Sum(Sym? index, Sym other, int width) => index is null ? other
        : values.Syms.Binary(BinOp.Add, values.Syms.Convert(ConvKind.SignExtend, width == 64 ? index : ArrayIndex(values.Syms, index), width), other, width);

    /// <summary>合流的地址从哪个基址来：沿入边找到的第一个后面排着元素的东西。合流的值只有数组和字符串算，合流的引用和指针还要再往前找。</summary>
    private Sym? BaseOf(Sym value, HashSet<Sym> seen)
    {
        var terms = Linear(value).Terms.Where(t => t.Factor == 1).Select(t => t.Atom).ToArray();
        bool Repeated(Sym atom) => RegionOf(atom) is { Repeats: true } region && ElementSize(region.Element) > 0;
        if (terms.FirstOrDefault(a => a is not PhiSym && Repeated(a)) is { } direct) return direct;
        foreach (var phi in terms.OfType<PhiSym>())
        {
            if (seen.Contains(phi)) continue;
            if (seen.Count > 0 && TypeOf(phi) is { } type && ManagedTypes.IsReferenceType(type) && Repeated(phi)) return phi;
            if (seen.Count < 16 && seen.Add(phi) && phi.Sources.OfType<Sym>().Select(s => BaseOf(s, seen)).FirstOrDefault(b => b is not null) is { } found) return found;
        }
        return Chosen(value) is var (_, first, second) ? BaseOf(first, seen) ?? BaseOf(second, seen) : null;
    }

    /// <summary>式子里有一项按条件选出来时，两路各自的整个式子。</summary>
    private (Sym Condition, Sym First, Sym Second)? Chosen(Sym value)
    {
        var syms = values.Syms;
        Sym With(Sym atom, Sym arm) => syms.Binary(BinOp.Add, syms.Binary(BinOp.Sub, value, atom, 64), arm, 64);
        foreach (var (atom, factor) in Linear(value).Terms)
            if (factor == 1)
                switch (atom)
                {
                    case OpSym { Op.Kind: OperatorKind.Select, Args: [var condition, var first, var second] }:
                        return (condition, With(atom, first), With(atom, second));
                    case ConcatSym { Parts: [OpSym { Op.Kind: OperatorKind.Select, Args: [var condition, var first, var second] }, ConstSym { Value: 0 }] }:
                        return (condition, With(atom, syms.ZeroExtend(first, 64)), With(atom, syms.ZeroExtend(second, 64)));
                }
        return null;
    }

    /// <summary>移动的指针换成它的基址加下标；wanted 决定要不要换，没有换的时为 null。</summary>
    private Sym? Unfolded(Sym value, Func<PhiSym, Walk, bool> wanted)
    {
        var syms = values.Syms;
        foreach (var (atom, factor) in Linear(value).Terms)
            if (factor == 1 && atom is PhiSym moving && Walked(moving) is { Base: { } root } walk && wanted(moving, walk))
                return syms.Binary(BinOp.Add, syms.Binary(BinOp.Sub, value, moving, 64), syms.Binary(BinOp.Add, root,
                    syms.Binary(BinOp.Add, syms.Binary(BinOp.Mul, syms.Convert(ConvKind.SignExtend, walk.Index, 64), syms.Const((ulong)walk.Size, 64), 64), syms.Const(unchecked((ulong)walk.Offset), 64), 64), 64), 64);
        return null;
    }

    /// <summary>两个地址相减写成走过的元素个数乘以大小；不是这样的差时为 null。</summary>
    public Sym? Distance(Sym value) => SymTable.Resolve(value) is OpSym { Width: 64, Op: { Kind: OperatorKind.Binary, Binary: BinOp.Add or BinOp.Sub } } difference
        && Linear(difference).Terms.Where(t => t.Factor == -1).Select(t => t.Atom).ToArray() is [_, ..] subtracted
        ? Unfolded(difference, (_, walk) => subtracted.Any(s => ReferenceEquals(s, walk.Base)) && Linear(difference).Terms.Count(t => IsAddressRoot(t.Atom)) == 2) : null;

    /// <summary>
    /// 从 origin 起数是第几个元素（Index 加 Element）、元素内第几个字节：系数是 size 的倍数的项直接除，合流的偏移按它自己的解。除不尽时为 null。
    /// </summary>
    private (Sym? Index, long Element, int Inside)? Divided(LinearForm form, int size, long origin, bool exact)
    {
        var syms = values.Syms;
        var constant = unchecked((long)form.Constant);
        // 第一个元素之前的头可能已在循环外加到基址，循环内只递推相对第一个元素的字节数。
        var before = constant >= origin ? 0 : origin;
        Sym? index = null;
        foreach (var (atom, factor) in form.Terms)
        {
            Sym part;
            // 元素只有一个字节、又从 0 起：偏移本身就是下标，不另建计数器，否则和检查用的下标对不上。
            if (factor % size == 0 && (size > 1 || (before == 0 || atom is not PhiSym) && !IsAddressRoot(atom)))
                part = factor == size ? atom : syms.Binary(BinOp.Mul, atom, syms.Const(unchecked((ulong)(factor / size)), 64), 64);
            // 合流的偏移以几个字节为单位时（元素 20 字节，写成 4 乘以每次加 5 的计数器），按同样的单位解。
            else if (factor > 0 && size % factor == 0 && before % factor == 0 && atom is PhiSym moving && Walked(moving, (int)(size / factor), before / factor, exact) is { } walk)
            {
                part = walk.Index;
                constant += factor * walk.Offset;
                before = 0;
            }
            else return null;
            index = index is null ? part : Sum(index, syms.Convert(ConvKind.SignExtend, part, 64), 64);
        }
        return ElementOffset(constant - origin, size, true) is var (element, inside) ? (index, element, inside) : null;
    }

    /// <summary>比例不是元素大小的倍数时，把合流的或按条件选出来的字节偏移换成下标；换不了时为 null。</summary>
    private (Sym Root, long Offset, Sym? Index, int Scale)? Stepped((Sym Root, long Offset, Sym? Index, int Scale) terms, int start, int size, bool exact)
    {
        if (terms.Index is null || size <= 0 || terms.Scale % size == 0 && (size > 1 || terms.Offset >= start)) return null;
        var syms = values.Syms;
        return Place(syms.Binary(BinOp.Add, syms.Binary(BinOp.Mul, terms.Index, syms.Const((ulong)terms.Scale, 64), 64), syms.Const(unchecked((ulong)terms.Offset), 64), 64), 0) is var (index, element, inside)
            ? (terms.Root, start + element * size + inside, index, size) : null;

        (Sym? Index, long Element, int Inside)? Place(Sym value, int depth)
        {
            var form = Linear(value);
            if (Divided(form, size, start, exact) is { } direct)
                // 从头里开始走的，最初几步不是元素。
                return !exact && (direct is (null, < 0, _) || form.Terms is [(PhiSym only, > 0 and var unit)] && size % unit == 0 && unchecked((long)form.Constant) is var after
                    && Walked(only, (int)(size / unit), after >= start ? 0 : start / unit) is { } walk && after + unit * walk.Lowest < start - size) ? null : direct;
            return depth < 4 && Chosen(value) is var (condition, first, second) && Place(first, depth + 1) is var (i, e, r) && Place(second, depth + 1) is var (j, f, s) && r == s
                ? (syms.Select(condition, Sum(i, e, 64), Sum(j, f, 64), 64), 0, r) : null;
        }
    }
}
