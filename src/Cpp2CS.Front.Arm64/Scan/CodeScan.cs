namespace Cpp2CS.Front.Arm64;

/// <summary>
/// ARM64 逐函数代码引用扫描（W6 实现）。ADRP 配对：记住每个寄存器最近一次 ADRP 的页地址，
/// 被 ADD/LDR/STR 以该寄存器为基址使用时生成引用；寄存器被改写或距离超过 64 条指令后失效。
/// Of/All 是快速候选索引；分支改写可造成误配，非近邻引用也可能缺失。不得从未命中推断地址私有。
/// </summary>
public sealed partial class CodeScan : ICodeScan
{
    private const int AdrpWindow = 64;
    private readonly CodeRef[] refs;
    private readonly int[] offsets;
    private readonly FunctionShape[] shapes;

    public CodeMap Map { get; }
    public IFunctionDirectory Functions => Map;
    public IReadOnlyList<CodeRef> All => refs;
    public IReadOnlyList<(ulong Site, ulong Target)> EscapingConditionals { get; }

    private CodeScan(CodeMap map, CodeRef[] refs, int[] offsets, FunctionShape[] shapes, List<(ulong, ulong)> escaping)
    {
        Map = map;
        this.refs = refs;
        this.offsets = offsets;
        this.shapes = shapes;
        EscapingConditionals = escaping;
    }

    public ReadOnlySpan<CodeRef> Of(int function) => refs.AsSpan(offsets[function], offsets[function + 1] - offsets[function]);

    public FunctionShape ShapeOf(int function) => shapes[function];

    public bool PassesAddressAsFirstArgument(CodeRef argument, ulong slot, ulong callSite, CodeFunction function)
    {
        // 用调用前连续的 ADRP + ADD X0/LDR X0 重算地址。跨块的地址共识由 FixedDataReferences 核对。
        if (argument.Site + 4 != callSite || argument.Site < function.Start + 4
            || Map.Word(callSite) is not { } branch || !A64.IsBl(branch)
            || Map.Word(argument.Site - 4) is not { } page || !A64.IsAdrp(page)
            || A64.Rd(page) == 31 || Map.Word(argument.Site) is not { } word || A64.Rn(word) != A64.Rd(page) || A64.Rd(word) != 0) return false;
        var basis = A64.AdrpPage(page, argument.Site - 4);
        return argument.Kind switch
        {
            RefKind.Address => A64.IsAddImmediate64(word) && basis + A64.AddImmediate(word) == argument.Target && argument.Target == slot,
            RefKind.Load => (word & 0xffc00000) == 0xf9400000 && basis + A64.AccessOffset(word) == argument.Target
                && argument.Target != slot && argument.LoadedPointer(Map.Image) == slot,
            _ => false,
        };
    }

    public static CodeScan Run(CodeMap map)
    {
        var functions = map.Functions;
        var offsets = new int[functions.Count + 1];
        var shapes = new FunctionShape[functions.Count];
        var parts = new List<CodeRef>[functions.Count];
        var escaping = new List<(ulong, ulong)>[functions.Count];
        Parallel.For(0, functions.Count, new ParallelOptions { MaxDegreeOfParallelism = Environment.ProcessorCount }, i =>
        {
            var (list, shape, escapes) = ScanFunction(map, functions[i]);
            parts[i] = list;
            shapes[i] = shape;
            escaping[i] = escapes;
        });
        var total = 0;
        for (var i = 0; i < parts.Length; i++) { offsets[i] = total; total += parts[i].Count; }
        offsets[^1] = total;
        var refs = new CodeRef[total];
        for (var i = 0; i < parts.Length; i++) parts[i].CopyTo(refs, offsets[i]);
        return new(map, refs, offsets, shapes, escaping.Where(e => e is not null).SelectMany(e => e).ToList());
    }

    private static (List<CodeRef>, FunctionShape, List<(ulong, ulong)>) ScanFunction(CodeMap map, CodeFunction function)
    {
        var list = new List<CodeRef>();
        var escaping = new List<(ulong, ulong)>();
        int indirectCalls = 0, indirectJumps = 0, returns = 0;
        Span<ulong> page = stackalloc ulong[32];
        Span<ulong> since = stackalloc ulong[32];
        Span<bool> live = stackalloc bool[32];
        live.Clear();
        if (function.Region == CodeRegion.Plt) return (list, default, escaping);
        for (var pc = function.Start; pc + 4 <= function.End; pc += 4)
        {
            if (map.Word(pc) is not { } w) break;
            for (var r = 0; r < 32; r++) if (live[r] && pc - since[r] > AdrpWindow * 4UL) live[r] = false;
            if (A64.IsBl(w)) { list.Add(new(pc, A64.Imm26Target(w, pc), RefKind.Call, 0)); Clobber(live); continue; }
            if (A64.IsB(w))
            {
                var target = A64.Imm26Target(w, pc);
                if (!function.Contains(target)) list.Add(new(pc, target, RefKind.TailCall, 0));
                continue;
            }
            if (A64.ConditionalTarget(w, pc) is { } conditional)
            {
                if (!function.Contains(conditional)) escaping.Add((pc, conditional));
                continue;
            }
            if (A64.IsBlr(w)) { indirectCalls++; Clobber(live); continue; }
            if (A64.IsBr(w)) { indirectJumps++; continue; }
            if (A64.IsRet(w)) { returns++; continue; }
            if (A64.IsAdr(w)) { list.Add(new(pc, A64.AdrTarget(w, pc), RefKind.Address, 0)); live[A64.Rd(w)] = false; continue; }
            if (A64.IsAdrp(w))
            {
                var rd = A64.Rd(w);
                page[rd] = A64.AdrpPage(w, pc);
                since[rd] = pc;
                live[rd] = true;
                continue;
            }
            var rn = A64.Rn(w);
            if (A64.IsAddImmediate64(w) && live[rn])
                list.Add(new(pc, page[rn] + A64.AddImmediate(w), RefKind.Address, 0, since[rn]));
            else if (A64.IsUnsignedOffsetAccess(w) && live[rn])
                list.Add(new(pc, page[rn] + A64.AccessOffset(w), A64.IsStore(w) ? RefKind.Store : RefKind.Load, (byte)A64.AccessSize(w), since[rn]));
            Kill(w, live);
        }
        return (list, new(indirectCalls, indirectJumps, returns, escaping.Count), escaping);
    }

    /// <summary>调用之后调用者保存之外的寄存器（x0–x18、x30）不再保有 ADRP 页地址。</summary>
    private static void Clobber(Span<bool> live)
    {
        for (var r = 0; r <= 18; r++) live[r] = false;
        live[30] = false;
    }

    private static void Kill(uint w, Span<bool> live)
    {
        if (A64.MayWriteRd(w)) live[A64.Rd(w)] = false;
        // LDP 的第二个目的寄存器（位 10–14）
        if ((w & 0x3A000000) == 0x28000000 && ((w >> 22) & 1) != 0) live[(int)((w >> 10) & 31)] = false;
        // 前/后变址写回基址寄存器
        var pair = (w & 0x3A000000) == 0x28000000 && ((w >> 23) & 1) != 0;
        var single = (w & 0x3B200400) == 0x38000400;
        if (pair || single) live[A64.Rn(w)] = false;
    }
}
