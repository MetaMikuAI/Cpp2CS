using Cpp2CS.Ir;
using Cpp2CS.Machine.Flow;
using Cpp2CS.Recovery.Memory;
using IrConst = Cpp2CS.Ir.Const;

namespace Cpp2CS.Recovery.Values;

/// <summary>
/// 单个方法的符号值表：创建、驻留并规范化节点。规范化只依据位的来源，不依据类型：
/// 移位、掩码、插入、提取、零扩展、截断与位转换只重排片；按位运算与低位算术可以推到片上；
/// φ 的一段在至少一条入边上恰是一个 IL 值时，投影为该段的 φ。
/// </summary>
public sealed partial class SymTable
{
    private readonly Dictionary<Sym, Sym> interned = [];
    private readonly Dictionary<(Call, int), ResultSym> results = [];
    private readonly Dictionary<(Call, int), OutSym> outs = [];
    private readonly Dictionary<(Stmt, int), ReadSym> reads = new(new SiteComparer());
    private readonly Dictionary<object, PhiSym> phis = [];
    private readonly Dictionary<(PhiSym, int, int), PhiSym> projections = [];
    private readonly Dictionary<PhiSym, List<PhiSym>> projectionsOf = [];
    private readonly HashSet<(PhiSym, int, int)> projecting = [];
    private readonly Dictionary<ConcatSym, PhiSym> joins = [];
    private readonly Dictionary<PhiSym, List<ConcatSym>> joinsOf = [];
    private int next;

    /// <summary>width 位浮点数的绝对值能不能写出来：核心库没有对应的方法时，清掉或置上最高位不改写成绝对值。</summary>
    public Func<int, bool> HasAbsolute { get; init; } = static _ => true;

    public IEnumerable<PhiSym> Phis => phis.Values.Concat(projections.Values);

    private T Intern<T>(T candidate) where T : Sym
    {
        RecoveryBudget.Check();
        if (interned.TryGetValue(candidate, out var known)) return (T)known;
        candidate.Id = ++next;
        interned.Add(candidate, candidate);
        return candidate;
    }

    private T Fresh<T>(T sym) where T : Sym
    {
        RecoveryBudget.Check();
        sym.Id = ++next;
        return sym;
    }

    public Sym Const(ulong value, int width)
    {
        if (width <= 64) return Intern(new ConstSym(width == 64 ? value : value & Expr.Mask(width), width));
        return Concat(Const(value, 64), Zero(width - 64));
    }

    public Sym Zero(int width) => Const(0, width);
    public Sym Undef(int width) => Intern(new UndefSym(width));
    public Sym Unknown(string reason, int width, UnknownKind kind = UnknownKind.Unmodeled) => Intern(new UnknownSym(reason, width, kind));
    public Sym Arg(int index, int width) => Intern(new ArgSym(index, width));
    public Sym Entity(Symbol symbol) => Intern(new EntitySym(symbol));
    public Sym Local(LocalSpace space, long offset) => Intern(new LocalSym(space, offset));

    public ResultSym Result(Call site, int index, int width)
    {
        if (!results.TryGetValue((site, index), out var sym)) results[(site, index)] = sym = Fresh(new ResultSym(site, index, width));
        return sym;
    }

    public OutSym Out(Call site, int argument, int width)
    {
        if (!outs.TryGetValue((site, argument), out var sym)) outs[(site, argument)] = sym = Fresh(new OutSym(site, argument, width));
        return sym;
    }

    public ReadSym Read(Stmt site, int ordinal, Sym address, int width)
    {
        if (!reads.TryGetValue((site, ordinal), out var sym) || !ReferenceEquals(sym.Address, address) || sym.Width != width)
            reads[(site, ordinal)] = sym = Fresh(new ReadSym(site, ordinal, address, width));
        return sym;
    }

    /// <summary>以 Origin 为身份的 φ；同一 Origin 总是得到同一个节点。</summary>
    public PhiSym Phi(Block block, object origin, int width)
    {
        if (!phis.TryGetValue(origin, out var phi)) phis[origin] = phi = Fresh(new PhiSym(block, origin, width));
        return phi;
    }

    /// <summary>设置 φ 的一个来源，并同步到它的投影。</summary>
    public void SetSource(PhiSym phi, int index, Sym value)
    {
        phi.Sources[index] = value;
        if (projectionsOf.TryGetValue(phi, out var list))
            foreach (var projection in list.ToArray())
                SetSource(projection, index, Slice(value, projection.Projection!.Value.Low, projection.Width));
        if (joinsOf.TryGetValue(phi, out var combined))
            foreach (var concat in combined.ToArray())
                SetSource(joins[concat], index, Concat(concat.Parts.Cast<PhiSym>().Select(p => p.Sources[index]!)));
    }

    public static Sym Resolve(Sym sym)
    {
        while (sym is PhiSym { Forward: { } forward }) sym = forward;
        return sym;
    }

    /// <summary>位视图：拼接的各部分，或单个节点。</summary>
    public static IReadOnlyList<Sym> Segments(Sym sym) => Resolve(sym) is ConcatSym concat ? concat.Parts : [Resolve(sym)];

    public static bool IsZero(Sym sym) => Resolve(sym) is ConstSym { Value: 0 };

    /// <summary>正在进行的一次切片里已经切过的节点：共用的操作数只切一次。φ 的来源填入之后同样的片可能不同，所以不留到下一次。</summary>
    private Dictionary<(Sym, int, int), Sym>? slicing;

    public Sym Slice(Sym sym, int low, int width)
    {
        sym = Resolve(sym);
        if (sym is not OpSym || low == 0 && width == sym.Width) return SliceOnce(sym, low, width);
        var outermost = slicing is null;
        slicing ??= [];
        try { return slicing.TryGetValue((sym, low, width), out var known) ? known : slicing[(sym, low, width)] = SliceOnce(sym, low, width); }
        finally { if (outermost) slicing = null; }
    }

    private Sym SliceOnce(Sym sym, int low, int width)
    {
        if (low < 0 || width <= 0 || low + width > sym.Width) throw new ArgumentOutOfRangeException(nameof(low), $"{sym}[{low}:{width}]");
        if (low == 0 && width == sym.Width) return sym;
        switch (sym)
        {
            case ConstSym c:
                return Const(low >= 64 ? 0 : c.Value >> low, width);
            case UndefSym:
                return Undef(width);
            case UnknownSym u:
                return Unknown(u.Reason, width, u.Kind);
            case SliceSym s:
                return Slice(s.Base, s.Low + low, width);
            case ConcatSym concat:
                {
                    var parts = new List<Sym>();
                    var at = 0;
                    foreach (var part in concat.Parts)
                    {
                        var from = Math.Max(low, at);
                        var to = Math.Min(low + width, at + part.Width);
                        if (from < to) parts.Add(Slice(part, from - at, to - from));
                        at += part.Width;
                    }
                    return Concat(parts);
                }
            case OpSym { Op: { Kind: OperatorKind.Convert } op } convert when op.Conversion == ConvKind.SignExtend && low + width <= convert.Args[0].Width:
                return Slice(convert.Args[0], low, width);
            // 跨过原值最高位的片：原值从 low 起的高段，再按其最高位（即原值的符号位）扩展。只改写成标准宽度的整数，
            // 其余宽度的片仍按整体的切片下降。
            case OpSym { Op: { Kind: OperatorKind.Convert } op } convert when op.Conversion == ConvKind.SignExtend && low > 0 && low < convert.Args[0].Width
                && width is 16 or 32 or 64 && convert.Args[0].Width - low is 8 or 16 or 32:
                return Convert(ConvKind.SignExtend, Slice(convert.Args[0], low, convert.Args[0].Width - low), width);
            case OpSym { Op: { Kind: OperatorKind.Binary } op } binary when op.Binary is BinOp.And or BinOp.Or or BinOp.Xor
                || low == 0 && op.Binary is BinOp.Add or BinOp.Sub or BinOp.Mul:
                return Piece(binary, low, Binary(op.Binary, Slice(binary.Args[0], low, width), Slice(binary.Args[1], low, width), width));
            // 一个加数的低 low 位全为零（减法时是减数）：低位不产生进位或借位，高段只由两侧的高段决定。
            case OpSym { Op: { Kind: OperatorKind.Binary } op } carryless when low > 0 && op.Binary is BinOp.Add or BinOp.Sub
                && (LowZeros(carryless.Args[1]) >= low || op.Binary == BinOp.Add && LowZeros(carryless.Args[0]) >= low):
                return Piece(carryless, low, Binary(op.Binary, Slice(carryless.Args[0], low, width), Slice(carryless.Args[1], low, width), width));
            // 乘 2 的幂等于左移：低位为零，其上是乘数的低段；不在最低位开始的片按这个拼接取。
            case OpSym { Op: { Kind: OperatorKind.Binary } op, Args: [var factor, ConstSym { Value: not 0 } power] } product when low > 0 && op.Binary == BinOp.Mul
                && System.Numerics.BitOperations.IsPow2(power.Value) && System.Numerics.BitOperations.TrailingZeroCount(power.Value) is var shift && shift < product.Width:
                return Slice(Concat(Const(0, shift), Slice(factor, 0, product.Width - shift)), low, width);
            case OpSym { Op: { Kind: OperatorKind.Unary } op } unary when op.Unary == UnOp.Not || low == 0 && op.Unary == UnOp.Neg:
                return Piece(unary, low, Unary(op.Unary, Slice(unary.Args[0], low, width), width));
            case PhiSym phi when ProjectPhi(phi, low, width) is { } projected:
                return projected;
            // 选择逐位取一侧：片取两侧的同一段。只用于两侧都是常量的选择（按位打包的结构体由几个这样的选择按位或成），切片后仍是常量。
            case OpSym { Op.Kind: OperatorKind.Select, Args: [var condition, var whenTrue, var whenFalse] } when Resolve(whenTrue) is ConstSym && Resolve(whenFalse) is ConstSym:
                return Select(condition, Slice(whenTrue, low, width), Slice(whenFalse, low, width), width);
        }
        return Intern(new SliceSym(sym, low, width));
    }

    /// <summary>
    /// 拼接只是把同一个运算的各段换了次序（循环移位、字节反转）时，返回那个运算和各段的起始位；高位补的零不算。
    /// 运算的片分配到了操作数上，各段看起来是几个更窄的运算；不认回来，同一个运算就要按每种宽度各算一遍，一轮接一轮时成倍增长。
    /// </summary>
    public (OpSym Whole, int[] Lows)? Rearranged(ConcatSym concat)
    {
        var count = concat.Parts.Length;
        while (count > 0 && Resolve(concat.Parts[count - 1]) is ConstSym { Value: 0 } or UndefSym) count--;
        if (count < 2) return null;
        var parts = concat.Parts.Take(count).Select(Resolve).ToArray();
        foreach (var (whole, _) in Origins(parts[0]))
        {
            if (parts.Sum(p => p.Width) != whole.Width) continue;
            var lows = parts.Select(p => Origins(p).Where(o => ReferenceEquals(o.Whole, whole)).Select(o => o.Low).DefaultIfEmpty(-1).First()).ToArray();
            var at = 0;
            if (parts.Zip(lows).OrderBy(p => p.Second).All(p => p.Second == at && (at += p.First.Width) > 0)) return (whole, lows);
        }
        return null;
    }

    /// <summary>窄运算是哪个 32 或 64 位运算的哪一段；它自己就是机器码里的运算时没有。</summary>
    public (OpSym Whole, int Low)? Origin(Sym piece)
    {
        if (piece is not OpSym) return null;
        foreach (var origin in Origins(piece)) if (origin.Whole.Width is 32 or 64) return origin;
        return null;
    }

    /// <summary>那个运算自己用到了这一片时不算：互相指认就成了环。</summary>
    private IEnumerable<(OpSym Whole, int Low)> Origins(Sym piece) => piece is SliceSym { Base: OpSym whole } slice ? [(whole, slice.Low)]
        : origins.TryGetValue(piece, out var known) ? known.Where(o => !Uses(o.Whole, piece)) : [];

    /// <summary>运算的片分配到操作数上时，记下它是哪个运算的哪一段；从片里再取的片也属于最初的运算。求值有好几遍，最近的在最前。</summary>
    private Sym Piece(OpSym whole, int low, Sym piece)
    {
        if (piece is not OpSym) return piece;
        if (!origins.TryGetValue(piece, out var known)) origins[piece] = known = [];
        if (origins.TryGetValue(whole, out var outer) && outer.Find(o => o.Whole.Width is 32 or 64) is { Whole: { } first, Low: var at }) Belongs(first, at + low);
        Belongs(whole, low);
        return piece;

        void Belongs(OpSym owner, int bit)
        {
            if (known.Count > 0 && known[0] == (owner, bit)) return;
            if (!known.Remove((owner, bit)) && known.Count == Remembered) known.RemoveAt(Remembered - 1);
            known.Insert(0, (owner, bit));
        }
    }

    private const int Remembered = 8;
    private readonly Dictionary<Sym, List<(OpSym Whole, int Low)>> origins = [];
    private readonly Dictionary<(Sym, Sym), bool> uses = [];

    /// <summary>在同一处求值的组成部分里有没有 <paramref name="piece"/>。组成部分总比用到它的先建，比它更早的不必再看。</summary>
    private bool Uses(Sym value, Sym piece)
    {
        if (uses.TryGetValue((value, piece), out var known)) return known;
        var seen = new HashSet<Sym>(ReferenceEqualityComparer.Instance);
        var pending = new Stack<Sym>([value]);
        while (pending.TryPop(out var next))
        {
            if (ReferenceEquals(next, piece)) return uses[(value, piece)] = true;
            if (next.Id < piece.Id || !seen.Add(next)) continue;
            foreach (var part in next switch { OpSym op => op.Args, ConcatSym concat => concat.Parts, SliceSym slice => [slice.Base], ReadSym read => [read.Address], _ => (IReadOnlyList<Sym>)[] }) pending.Push(Resolve(part));
        }
        return uses[(value, piece)] = false;
    }

    /// <summary>沿合流环存在完整片来源时投影 φ；先驻留投影身份，再连接来源，允许循环互相引用。</summary>
    private PhiSym? ProjectPhi(PhiSym phi, int low, int width)
    {
        if (phi.Projection is { } outer) return ProjectPhi(outer.Whole, outer.Low + low, width);
        if (projections.TryGetValue((phi, low, width), out var known)) return known;
        if (!projecting.Add((phi, low, width))) return null;
        // 沿合流环查找完整片来源，不能因先访问到回边就把另一条边上的证据丢掉。
        var seen = new HashSet<PhiSym>();
        bool Evidence(PhiSym current)
        {
            if (!seen.Add(current)) return false;
            return current.Sources.OfType<Sym>().Select(Resolve).Any(source => source is PhiSym next
                ? Evidence(next) : Slice(source, low, width) is not SliceSym piece || !ReferenceEquals(piece.Base, source));
        }
        var useful = Evidence(phi);
        projecting.Remove((phi, low, width));
        return useful ? Projection(phi, low, width) : null;
    }

    /// <summary>φ 的一段，来源为各入边的同一段。</summary>
    public PhiSym Projection(PhiSym phi, int low, int width)
    {
        if (phi.Projection is { } outer) return Projection(outer.Whole, outer.Low + low, width);
        if (projections.TryGetValue((phi, low, width), out var known)) return known;
        var projection = Fresh(new PhiSym(phi.Block, (phi.Origin, low, width), width) { Projection = (phi, low) });
        projections[(phi, low, width)] = projection;
        if (!projectionsOf.TryGetValue(phi, out var list)) projectionsOf[phi] = list = [];
        list.Add(projection);
        for (var i = 0; i < phi.Sources.Length; i++)
            if (phi.Sources[i] is { } source) projection.Sources[i] = Slice(source, low, width);
        return projection;
    }

    public Sym Concat(params Sym[] parts) => Concat((IEnumerable<Sym>)parts);

    public Sym Concat(IEnumerable<Sym> parts)
    {
        var flat = new List<Sym>();
        foreach (var part in parts)
            foreach (var segment in Segments(part))
                if (segment.Width > 0) Append(flat, segment);
        return flat.Count switch
        {
            0 => throw new ArgumentException("空拼接"),
            1 => flat[0],
            _ => JoinPhi(Intern(new ConcatSym(flat.ToArray()))),
        };
    }

    /// <summary>
    /// 同一合流的各片在每条入边上都连续覆盖同一个整体时，直接合流整体；不混用不同边的片。
    /// 错位复制把一个标量跨在两个寄存器 φ 上时，各片都只是 φ 的一部分，覆盖的是整体的连续一段，也合流这一段；
    /// 更宽的值可以按字段逐个取片，不需要合流。
    /// </summary>
    private Sym JoinPhi(ConcatSym concat)
    {
        if (joins.TryGetValue(concat, out var known)) return known;
        if (concat.Parts[0] is not PhiSym first || concat.Parts.Any(p => p is not PhiSym phi || phi.Block != first.Block)) return concat;
        var parts = concat.Parts.Cast<PhiSym>().ToArray();
        var misaligned = concat.Width <= 64 && parts.All(p => p.Projection is not null);
        var sources = new Sym[first.Sources.Length];
        for (var edge = 0; edge < sources.Length; edge++)
        {
            Sym? whole = null;
            var (start, at) = (0, 0);
            foreach (var part in parts)
            {
                if (part.Sources[edge] is not { } source) return concat;
                var (value, low, width) = Piece(Resolve(source));
                if (whole is null) (whole, start, at) = (value, low, low);
                if (!ReferenceEquals(whole, value) || low != at) return concat;
                at += width;
            }
            if (whole is null || !misaligned && (start != 0 || at != whole.Width)) return concat;
            sources[edge] = Slice(whole, start, at - start);
        }
        var joined = Phi(first.Block, concat, concat.Width);
        joins[concat] = joined;
        foreach (var part in parts)
        {
            if (!joinsOf.TryGetValue(part, out var list)) joinsOf[part] = list = [];
            list.Add(concat);
        }
        for (var edge = 0; edge < sources.Length; edge++) SetSource(joined, edge, sources[edge]);
        return joined;
    }

    private void Append(List<Sym> parts, Sym next)
    {
        if (parts.Count == 0) { parts.Add(next); return; }
        var last = parts[^1];
        Sym? merged = (last, next) switch
        {
            (ConstSym a, ConstSym b) when a.Width + b.Width <= 64 => Const(a.Value | b.Value << a.Width, a.Width + b.Width),
            (UndefSym a, UndefSym b) => Undef(a.Width + b.Width),
            _ when Piece(last) is var (lb, ll, lw) && Piece(next) is var (nb, nl, nw) && ReferenceEquals(lb, nb) && ll + lw == nl => Slice(lb, ll, lw + nw),
            _ => null,
        };
        if (merged is null) { parts.Add(next); return; }
        parts.RemoveAt(parts.Count - 1);
        Append(parts, merged);
    }

    private static (Sym Base, int Low, int Width) Piece(Sym sym) => sym switch
    {
        SliceSym s => (s.Base, s.Low, s.Width),
        PhiSym { Projection: { } p } phi => (p.Whole, p.Low, phi.Width),
        _ => (sym, 0, sym.Width),
    };

    public Sym ZeroExtend(Sym sym, int width) => sym.Width >= width ? Slice(sym, 0, width) : Concat(sym, Zero(width - sym.Width));

    /// <summary>把值放到 width 位的存储中，高位未定义（ABI 不保证的位）。</summary>
    public Sym Widen(Sym sym, int width) => sym.Width >= width ? Slice(sym, 0, width) : Concat(sym, Undef(width - sym.Width));

    public Sym Op(Operator op, int width, params Sym[] args) => Intern(new OpSym(op, args.Select(Resolve).ToArray(), width));

    public Sym Binary(BinOp op, Sym left, Sym right, int width)
    {
        left = Resolve(left);
        right = Resolve(right);
        // 模 2 算术：低一位的加减等于异或，乘法等于与。
        if (width == 1 && op is BinOp.Add or BinOp.Sub or BinOp.Mul)
            return Binary(op == BinOp.Mul ? BinOp.And : BinOp.Xor, Slice(left, 0, 1), Slice(right, 0, 1), 1);
        if (op is >= BinOp.FAdd and <= BinOp.FMaxNumber) (left, right) = (Floating(left, width), Floating(right, width));
        if (left is ConstSym lc && right is ConstSym rc && left.Width <= 64 && right.Width <= 64
            && Fold.Binary(op, new IrConst(lc.Value, lc.Width), new IrConst(rc.Value, rc.Width), width) is IrConst folded)
            return Const(folded.Value, width);
        if (left is ConstSym && op is BinOp.Add or BinOp.Mul or BinOp.And or BinOp.Or or BinOp.Xor)
            (left, right) = (right, left);
        var shift = ConstantAmount(right);
        switch (op)
        {
            case BinOp.Shl when shift >= 0:
                return shift >= width ? Zero(width) : Concat(Zero(shift), Slice(left, 0, width - shift));
            case BinOp.LShr when shift >= 0:
                return shift >= width ? Zero(width) : Concat(Slice(left, shift, width - shift), Zero(shift));
            case BinOp.AShr when shift >= 0:
                shift = Math.Min(shift, width - 1);
                return shift == 0 ? left : Convert(ConvKind.SignExtend, Slice(left, shift, width - shift), width);
            case BinOp.Ror when shift >= 0:
                shift %= width;
                return shift == 0 ? left : Concat(Slice(left, shift, width - shift), Slice(left, 0, shift));
            // 与一位的符号扩展：这一位成立时原样，否则全零。两边可能是对象，对象不能参加位运算，写成选择才说得出是哪个对象。
            case BinOp.And when width == 64 && right is not ConstSym && (Spread(left) ?? Spread(right)) is { } bit:
                return Select(bit, Spread(left) is null ? left : right, Zero(width), width);
            case BinOp.And or BinOp.Or or BinOp.Xor when Bitwise(op, left, right, width) is { } bits:
                return bits;
            case BinOp.Add or BinOp.Sub when right is ConstSym { Value: 0 }:
                return left;
            // InstCombine 把 sext(x + c) << k 写成 ((x << n) + (c << n)) asr (n - k)。低半部分全零的加减不产生进位，只作用于高半部分。
            case BinOp.Add or BinOp.Sub when left.Width == width && right.Width == width && Math.Min(LowZeros(left), LowZeros(right)) is var zeros && zeros >= width / 2:
                return Concat(Zero(zeros), Binary(op, Slice(left, zeros, width - zeros), Slice(right, zeros, width - zeros), width - zeros));
            case BinOp.Sub when right is ConstSym c:
                return Binary(BinOp.Add, left, Const(0 - c.Value, c.Width), width);
            case BinOp.Add when right is ConstSym c && left is LocalSym local:
                return Local(local.Space, local.Offset + c.Signed);
            case BinOp.Add when right is ConstSym c && left is OpSym { Op: { Kind: OperatorKind.Binary } inner, Args: [var x, ConstSym c0] } && inner.Binary == BinOp.Add:
                return Binary(BinOp.Add, x, Const(c0.Value + c.Value, width), width);
            case BinOp.Add or BinOp.Sub when width <= 64 && TryCancelAddSub(op, left, right, width) is { } simplified:
                return simplified;
            case BinOp.UDiv or BinOp.URem or BinOp.SDiv or BinOp.SRem when width is 64 or 128 && TryReduceWideDivRem(op, left, right, width) is { } reduced:
                return reduced;
            case BinOp.Mul when right is ConstSym { Value: 1 }:
                return left;
        }
        return Op(Operator.Of(op), width, left, right);
    }

    internal static (List<Sym> Order, Dictionary<Sym, int> Counts, ulong Constant, int Constants, int Terms)
        SignedTerms(BinOp op, Sym left, Sym right, int width)
    {
        var terms = new List<(Sym Term, int Sign)>();
        ulong constant = 0;
        var constCount = 0;
        void Collect(Sym sym, int sign, int depth)
        {
            sym = Resolve(sym);
            if (sym is ConstSym c)
            {
                constant += sign > 0 ? c.Value : 0UL - c.Value;
                constCount++;
                return;
            }
            if (depth < 12 && sym is OpSym { Op: { Kind: OperatorKind.Binary } bin, Args: [var a, var b] } && a.Width == width && b.Width == width)
            {
                if (bin.Binary == BinOp.Add) { Collect(a, sign, depth + 1); Collect(b, sign, depth + 1); return; }
                if (bin.Binary == BinOp.Sub) { Collect(a, sign, depth + 1); Collect(b, -sign, depth + 1); return; }
            }
            if (depth < 12 && sym is OpSym { Op: { Kind: OperatorKind.Unary } un, Args: [var inner] } && un.Unary == UnOp.Neg && inner.Width == width)
            {
                Collect(inner, -sign, depth + 1);
                return;
            }
            terms.Add((sym, sign));
        }

        Collect(left, +1, 0);
        Collect(right, op == BinOp.Add ? +1 : -1, 0);

        var order = new List<Sym>();
        var counts = new Dictionary<Sym, int>();
        foreach (var (term, sign) in terms)
        {
            if (!counts.TryGetValue(term, out var current)) order.Add(term);
            counts[term] = current + sign;
        }

        return (order, counts, constant, constCount, terms.Count);
    }

    private Sym? TryCancelAddSub(BinOp op, Sym left, Sym right, int width)
    {
        var (order, counts, constant, constCount, termCount) = SignedTerms(op, left, right, width);
        var remaining = 0;
        foreach (var term in order) remaining += Math.Abs(counts[term]);
        if (remaining == termCount && constCount < 2) return null;

        constant &= Expr.Mask(width);
        var pos = new List<Sym>();
        var neg = new List<Sym>();
        foreach (var term in order)
        {
            var count = counts[term];
            for (var i = 0; i < count; i++) pos.Add(term);
            for (var i = 0; i < -count; i++) neg.Add(term);
        }

        if (pos.Count == 0 && neg.Count == 0) return Const(constant, width);
        if (pos.Count == 0)
        {
            var acc = constant != 0 ? Const(constant, width) : Unary(UnOp.Neg, neg[0], width);
            for (var i = constant != 0 ? 0 : 1; i < neg.Count; i++) acc = Op(Operator.Of(BinOp.Sub), width, acc, neg[i]);
            return acc;
        }

        var start = 1;
        var root = pos[0];
        if (constant != 0 && root is LocalSym local && width == 64)
        {
            root = Local(local.Space, local.Offset + unchecked((long)constant));
            constant = 0;
        }
        for (var i = start; i < pos.Count; i++) root = Op(Operator.Of(BinOp.Add), width, root, pos[i]);
        foreach (var n in neg) root = Op(Operator.Of(BinOp.Sub), width, root, n);
        if (constant != 0) root = Op(Operator.Of(BinOp.Add), width, root, Const(constant, width));
        return root;
    }

    private Sym? TryReduceWideDivRem(BinOp op, Sym left, Sym right, int width)
    {
        var half = width / 2;
        if (op is BinOp.UDiv or BinOp.URem)
        {
            if (!IsZero(Slice(left, half, half)) || !IsZero(Slice(right, half, half))) return null;
            return ZeroExtend(Binary(op, Slice(left, 0, half), Slice(right, 0, half), half), width);
        }
        if (TryUnwrapSignExtend(left, half) is { } sl && TryUnwrapSignExtend(right, half) is { } sr)
            return Convert(ConvKind.SignExtend, Binary(op, sl, sr, half), width);
        return null;
    }

    private Sym? TryUnwrapSignExtend(Sym sym, int half)
    {
        if (sym is OpSym { Op: { Kind: OperatorKind.Convert } conv, Args: [var arg0] } && conv.Conversion == ConvKind.SignExtend && arg0.Width <= half)
            return arg0.Width == half ? arg0 : Convert(ConvKind.SignExtend, arg0, half);
        var lo = Slice(sym, 0, half);
        var hi = Slice(sym, half, half);
        var signBit = Slice(lo, half - 1, 1);
        if (hi is OpSym { Op: { Kind: OperatorKind.Convert } hconv, Args: [var bit] } && hconv.Conversion == ConvKind.SignExtend && ReferenceEquals(Resolve(bit), signBit))
            return lo;
        var halfMask = Expr.Mask(half);
        if (lo is ConstSym lc && hi is ConstSym hc && (lc.Signed < 0 ? hc.Value == halfMask : hc.Value == 0))
            return lo;
        if (hi is ConstSym { Value: 0 } && signBit is ConstSym { Value: 0 })
            return lo;
        if (hi is ConstSym hNeg && hNeg.Value == halfMask && signBit is ConstSym { Value: 1 })
            return lo;
        if (hi is SliceSym { Base: OpSym { Op: { Kind: OperatorKind.Convert } hc3, Args: [var hx] } } hs
            && hc3.Conversion == ConvKind.SignExtend && hx.Width <= half && hs.Low >= hx.Width
            && ReferenceEquals(signBit, Slice(hx, hx.Width - 1, 1)))
            return lo;
        return null;
    }

    /// <summary>常量移位量；向量宽度的常量是低 64 位与全零高位的拼接。其余为 -1。</summary>
    private static int ConstantAmount(Sym amount) => amount switch
    {
        ConstSym { Width: <= 64 } constant => (int)Math.Min(constant.Value, int.MaxValue),
        ConcatSym { Parts: [ConstSym { Width: <= 64 } low, ..] } wide when wide.Parts.Skip(1).All(IsZero) => (int)Math.Min(low.Value, int.MaxValue),
        _ => -1,
    };

    /// <summary>已知为零的最低位数。</summary>
    private static int LowZeros(Sym sym) => sym switch
    {
        ConstSym { Value: not 0, Width: <= 64 } c => System.Numerics.BitOperations.TrailingZeroCount(c.Value),
        ConcatSym { Parts: [ConstSym { Value: 0 } zero, ..] } => zero.Width,
        _ => 0,
    };

    /// <summary>按位运算逐段化简：掩码保留或清零片，与零的或、异或保留另一侧。不能逐段确定时返回 null。</summary>
    private Sym? Bitwise(BinOp op, Sym left, Sym right, int width)
    {
        if (left.Width != width || right.Width != width) return null;
        var bounds = new SortedSet<int> { 0, width };
        foreach (var side in new[] { left, right })
        {
            var at = 0;
            foreach (var segment in Segments(side)) { at += segment.Width; bounds.Add(at); }
        }
        if (right is ConstSym mask)
            for (var bit = 1; bit < width; bit++)
                if ((mask.Value >> bit & 1) != (mask.Value >> (bit - 1) & 1)) bounds.Add(bit);
        if (bounds.Count > 18) return null;
        var parts = new List<Sym>();
        var points = bounds.ToArray();
        for (var k = 0; k + 1 < points.Length; k++)
        {
            var (low, size) = (points[k], points[k + 1] - points[k]);
            var a = Slice(left, low, size);
            var b = Slice(right, low, size);
            var ones = Expr.Mask(size);
            Sym? part = op switch
            {
                BinOp.And when IsZero(a) || IsZero(b) => Zero(size),
                BinOp.And when b is ConstSym cb && cb.Value == ones => a,
                BinOp.And when a is ConstSym ca && ca.Value == ones => b,
                BinOp.Or or BinOp.Xor when IsZero(b) => a,
                BinOp.Or or BinOp.Xor when IsZero(a) => b,
                _ => null,
            };
            if (part is null) return null;
            parts.Add(part);
        }
        return Concat(parts);
    }

    /// <summary>
    /// 按 width 位浮点数使用的值：只清掉最高位的是绝对值，只把最高位置一的是绝对值的相反数，只翻转最高位的是相反数。x86 没有对应的指令，用掩码做按位与、或、异或。
    /// 几种写法每一位都相同，NaN 也只差符号位。同样的位当整数用时不经过这里，仍是位运算。
    /// </summary>
    public Sym Floating(Sym value, int width)
    {
        value = Resolve(value);
        if (value.Width != width || width is not (32 or 64)) return value;
        return value switch
        {
            ConcatSym { Parts: [var magnitude, ConstSym { Width: 1, Value: 0 }] } when HasAbsolute(width) && Piece(magnitude) is var (whole, low, _) && low + width <= whole.Width
                => Unary(UnOp.FAbs, Slice(whole, low, width), width),
            OpSym { Op: { Kind: OperatorKind.Binary, Binary: BinOp.Or }, Args: [var operand, ConstSym mask] } when HasAbsolute(width) && mask.Value == 1UL << (width - 1)
                => Unary(UnOp.FNeg, Unary(UnOp.FAbs, operand, width), width),
            OpSym { Op: { Kind: OperatorKind.Binary, Binary: BinOp.Xor }, Args: [var operand, ConstSym mask] } when mask.Value == 1UL << (width - 1)
                => Unary(UnOp.FNeg, operand, width),
            _ => value,
        };
    }

    public Sym Unary(UnOp op, Sym operand, int width)
    {
        operand = op >= UnOp.FNeg ? Floating(operand, width) : Resolve(operand);
        if (op == UnOp.Not && width == 1 && operand.Width == 1) return Not(operand);
        if (operand is ConstSym c && Fold.Unary(op, new IrConst(c.Value, c.Width), width) is IrConst folded) return Const(folded.Value, width);
        if (op == UnOp.Not && operand is OpSym { Op: { Kind: OperatorKind.Unary } inner, Args: [var x] } && inner.Unary == UnOp.Not) return x;
        return Op(Operator.Of(op), width, operand);
    }

    public Sym Convert(ConvKind kind, Sym operand, int width, FloatOverflowMode floatOverflow = FloatOverflowMode.Saturate)
    {
        operand = kind is ConvKind.FloatToSInt or ConvKind.FloatToUInt or ConvKind.FloatToFloat ? Floating(operand, operand.Width) : Resolve(operand);
        switch (kind)
        {
            case ConvKind.ZeroExtend: return ZeroExtend(operand, width);
            case ConvKind.Truncate: return Slice(operand, 0, width);
            case ConvKind.Bitcast when operand.Width == width: return operand;
            case ConvKind.SignExtend when operand.Width >= width: return Slice(operand, 0, width);
            case ConvKind.SignExtend when operand is ConstSym c:
                return width <= 64
                    ? Const(unchecked((ulong)c.Signed), width)
                    : Concat(Const(unchecked((ulong)c.Signed), 64), Const(c.Signed < 0 ? ulong.MaxValue : 0UL, width - 64));
            // 符号扩展只看最高位，低位的零片留在原位；形式与 sext(x) << k 的规范化相同。
            case ConvKind.SignExtend when operand is ConcatSym { Parts: [ConstSym { Value: 0 } zero, ..] }:
                return Concat(zero, Slice(Convert(ConvKind.SignExtend, Slice(operand, zero.Width, operand.Width - zero.Width), width), 0, width - zero.Width));
        }
        if (floatOverflow == FloatOverflowMode.Saturate && operand is ConstSym k && operand.Width <= 64 && Fold.Convert(kind, new IrConst(k.Value, k.Width), width) is IrConst folded)
            return Const(folded.Value, width);
        return Op(Operator.Of(kind, floatOverflow), width, operand);
    }

    /// <summary>一位的符号扩展：每一位都是那一位。其余为 null。</summary>
    private static Sym? Spread(Sym sym) => sym is OpSym { Op: { Kind: OperatorKind.Convert, Conversion: ConvKind.SignExtend }, Args: [{ Width: 1 } bit] } ? bit : null;

    public Sym Compare(Cond cond, Sym left, Sym right)
    {
        var floating = cond is >= Cond.FEq and <= Cond.FUne;
        left = floating ? Floating(left, left.Width) : Resolve(left);
        right = floating ? Floating(right, right.Width) : Resolve(right);
        if (left is ConstSym lc && right is ConstSym rc && Fold.Compare(cond, new IrConst(lc.Value, lc.Width), new IrConst(rc.Value, rc.Width)) is IrConst folded)
            return Const(folded.Value, 1);
        // 取相反数看有没有借位（neg; sbb）：0 - x 按无符号大于零，就是 x 不为零。x 可能是对象，对象不能参加减法。
        if (cond is Cond.Eq or Cond.Ne or Cond.Ugt or Cond.Ule && right is ConstSym { Value: 0 } && left is OpSym { Op: { Kind: OperatorKind.Binary, Binary: BinOp.Sub }, Args: [ConstSym { Value: 0 }, var negated] } && negated.Width == left.Width)
            return Compare(cond is Cond.Eq or Cond.Ule ? Cond.Eq : Cond.Ne, negated, right);
        // 只取 0/1 的值与 0 或 1 的相等比较就是那一位或其否定。
        if (cond is Cond.Eq or Cond.Ne)
        {
            var (value, constant) = left is ConstSym ? (right, left as ConstSym) : (left, right as ConstSym);
            if (constant is { Value: 0 or 1 } && Bit(value) is { } bit)
                return (cond == Cond.Ne) == (constant.Value == 0) ? bit : Not(bit);
        }
        return Op(Operator.Of(cond), 1, left, right);
    }

    public Sym Select(Sym condition, Sym whenTrue, Sym whenFalse, int width)
    {
        condition = Resolve(condition);
        if (condition is ConstSym c) return c.Value != 0 ? whenTrue : whenFalse;
        if (ReferenceEquals(Resolve(whenTrue), Resolve(whenFalse))) return whenTrue;
        // 按条件选 1 或 0 就是条件位的零扩展。
        if (condition.Width == 1 && Resolve(whenTrue) is ConstSym t && Resolve(whenFalse) is ConstSym f && t.Value + f.Value == 1)
            return ZeroExtend(t.Value == 1 ? condition : Not(condition), width);
        return Op(new Operator(OperatorKind.Select, 0), width, condition, whenTrue, whenFalse);
    }

    /// <summary>只取 0/1 的值的那一位：1 位的值本身，或高位全为常量 0 的拼接的最低位；其余为 null。</summary>
    public static Sym? Bit(Sym sym)
    {
        sym = Resolve(sym);
        if (sym.Width == 1) return sym;
        if (sym is not ConcatSym { Parts: [{ Width: 1 } low, ..] } concat) return null;
        for (var i = 1; i < concat.Parts.Length; i++)
            if (Resolve(concat.Parts[i]) is not ConstSym { Value: 0 }) return null;
        return low;
    }

    public Sym Logical(bool isAnd, Sym left, Sym right)
    {
        left = Resolve(left);
        right = Resolve(right);
        if (left is ConstSym l) return (l.Value != 0) == isAnd ? right : left;
        if (right is ConstSym r) return (r.Value != 0) == isAnd ? left : right;
        return Op(new Operator(isAnd ? OperatorKind.And : OperatorKind.Or, 0), 1, left, right);
    }

    public Sym Not(Sym operand)
    {
        operand = Resolve(operand);
        return operand switch
        {
            ConstSym c => Const(c.Value == 0 ? 1UL : 0UL, 1),
            OpSym { Op.Kind: OperatorKind.Not, Args: [var inner] } => inner,
            OpSym { Op.Kind: OperatorKind.Compare } compare => Op(Operator.Of(Fold.Invert(compare.Op.Cond)), 1, compare.Args),
            _ => Op(new Operator(OperatorKind.Not, 0), 1, operand),
        };
    }

    /// <summary>机器内建操作；车道广播（vdup.N）只复制位，规范为拼接。</summary>
    public Sym Intrinsic(string name, Sym[] args, int width)
    {
        if (name.StartsWith("vdup.", StringComparison.Ordinal) && int.TryParse(name.AsSpan(5), out var lane) && lane > 0 && width % lane == 0
            && args is [var scalar] && scalar.Width >= lane)
            return Concat(Enumerable.Repeat(Slice(scalar, 0, lane), width / lane));
        return Op(new Operator(OperatorKind.Intrinsic, 0, name), width, args);
    }

    private sealed class SiteComparer : IEqualityComparer<(Stmt Site, int Ordinal)>
    {
        public bool Equals((Stmt Site, int Ordinal) x, (Stmt Site, int Ordinal) y) => ReferenceEquals(x.Site, y.Site) && x.Ordinal == y.Ordinal;
        public int GetHashCode((Stmt Site, int Ordinal) obj) => HashCode.Combine(System.Runtime.CompilerServices.RuntimeHelpers.GetHashCode(obj.Site), obj.Ordinal);
    }
}
