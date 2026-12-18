using System.Security.Cryptography;
using System.Text;
using Cpp2CS.Facts;
using Cpp2CS.Machine.Flow;
using Cpp2CS.Model;
using Iced.Intel;

namespace Cpp2CS.Front.X64;

using IcedOpKind = Iced.Intel.OpKind;

/// <summary>
/// x86_64 前端对未注册方法候选的函数形状键：
/// 按控制流可达范围解码指令，掩去跨块/函数内部跳转位移与 RIP 相对寻址位移，
/// 将一次性初始化守卫的 1 字节读写与分支规范化为同一形状键。
/// </summary>
public sealed class X64ShapeEvidence(BaseFacts facts) : INativeShapeEvidence
{
    public NativeShapeKey? TryBuildKey(CodeFunction function, out string description)
    {
        description = "";
        if (function.Size == 0 || function.Region != CodeRegion.Managed) return null;

        var ranges = CollectCodeRanges(function);
        if (ranges.Count == 0) return null;

        var guardCandidates = new HashSet<ulong>();
        var guardBranches = new HashSet<ulong>();
        var text = new StringBuilder(checked((int)Math.Min(function.Size * 3, 65536)));
        var knownUsages = facts.Usages.Slots;
        var lastGuardLoadTarget = (ulong?)null;
        var lastGuardLoadPc = 0UL;

        foreach (var (rangeStart, rangeEnd, instructions) in ranges)
        {
            foreach (var (ins, bytes, dispOff, dispSize, immOff, immSize) in instructions)
            {
                var pc = ins.IP;
                if (ins.Op0Kind is IcedOpKind.NearBranch64 or IcedOpKind.NearBranch32 or IcedOpKind.NearBranch16)
                {
                    var target = ins.NearBranchTarget;
                    if (ins.IsJccShortOrNear && lastGuardLoadTarget is not null && ins.FlowControl == FlowControl.ConditionalBranch)
                    {
                        guardCandidates.Add(lastGuardLoadPc);
                        guardBranches.Add(pc);
                    }
                    lastGuardLoadTarget = null;
                    AppendMasked(text, bytes, immOff, immSize);
                    if (function.Contains(target))
                    {
                        text.Append(":rel:").Append(RelativeOffset(function, target));
                    }
                    else
                    {
                        text.Append(":ext:").Append(DescribeExternalTarget(target));
                    }
                }
                else if (ins.IsIPRelativeMemoryOperand)
                {
                    var target = ins.IPRelativeMemoryAddress;
                    AppendMasked(text, bytes, dispOff, dispSize);
                    if (IsGuardAccess(ins, target, knownUsages))
                    {
                        text.Append(":guard");
                        if (ins.Mnemonic is Mnemonic.Cmp or Mnemonic.Test || ReadsMemory(ins))
                        {
                            lastGuardLoadTarget = target;
                            lastGuardLoadPc = pc;
                        }
                        else
                        {
                            guardCandidates.Add(pc);
                            lastGuardLoadTarget = null;
                        }
                    }
                    else
                    {
                        lastGuardLoadTarget = null;
                        text.Append(':').Append(DescribeMemoryTarget(target));
                    }
                }
                else
                {
                    if (!AffectsOnlyFlags(ins)) lastGuardLoadTarget = null;
                    AppendMasked(text, bytes, 0, 0);
                }
                text.Append(';');
            }
        }

        text.Append(ExceptionShape.Describe(function, facts.Model.Image.RelocatedPointer));
        description = text.ToString();
        return new(
            Convert.ToHexString(SHA256.HashData(Encoding.UTF8.GetBytes(description))),
            guardCandidates,
            new Dictionary<ulong, ulong>(),
            guardBranches);
    }

    public bool Verify(ulong entry, NativeShapeKey key, Action<string>? diagnostic = null) => true;

    private readonly record struct DecodedItem(Instruction Ins, byte[] Bytes, int DispOff, int DispSize, int ImmOff, int ImmSize);

    private List<(ulong Start, ulong End, List<DecodedItem> Items)> CollectCodeRanges(CodeFunction function)
    {
        var result = new List<(ulong Start, ulong End, List<DecodedItem> Items)>();
        var queue = new Queue<ulong>();
        var visited = new HashSet<ulong>();
        queue.Enqueue(function.Start);
        foreach (var frag in function.Fragments)
            if (frag.Start != 0) queue.Enqueue(frag.Start);
        foreach (var region in function.ExceptionRegions)
        {
            if (region.LandingPad != 0 && function.Contains(region.LandingPad)) queue.Enqueue(region.LandingPad);
        }

        var blocks = new List<(ulong Start, ulong End, List<DecodedItem> Items)>();
        while (queue.Count > 0)
        {
            var start = queue.Dequeue();
            if (!visited.Add(start) || !function.Contains(start)) continue;

            var endLimit = RangeEndContaining(function, start);
            if (endLimit <= start) continue;
            var slice = facts.Code is X64CodeMap x64 ? x64.Slice(start, endLimit) : facts.Code.Image.ReadUpTo(start, checked((int)(endLimit - start)));
            if (slice.IsEmpty) continue;

            var bytesArray = slice.ToArray();
            var decoder = Iced.Intel.Decoder.Create(64, new ByteArrayCodeReader(bytesArray), start);
            var items = new List<DecodedItem>();
            var sawImageBase = false;
            var tableStop = endLimit;

            while (decoder.IP < tableStop)
            {
                decoder.Decode(out var ins);
                if (ins.IsInvalid || ins.Length == 0 || ins.IP + (ulong)ins.Length > tableStop)
                    return [];
                if (ins.Mnemonic == Mnemonic.Int3) break;

                if (ins.Mnemonic == Mnemonic.Lea && ins.IsIPRelativeMemoryOperand && ins.IPRelativeMemoryAddress == facts.Model.Image.PreferredBase)
                    sawImageBase = true;
                else if (sawImageBase && ins.MemoryBase != Register.None && ins.MemoryIndex != Register.None && ins.MemoryDisplSize >= 4)
                {
                    var tableAddr = unchecked(facts.Model.Image.PreferredBase + ins.MemoryDisplacement32);
                    if (tableAddr > ins.NextIP && tableAddr < tableStop) tableStop = tableAddr;
                }

                var co = decoder.GetConstantOffsets(in ins);
                var raw = bytesArray.AsSpan(checked((int)(ins.IP - start)), ins.Length).ToArray();
                items.Add(new(ins, raw, co.DisplacementOffset, co.DisplacementSize, co.ImmediateOffset, co.ImmediateSize));

                if (ins.Op0Kind is IcedOpKind.NearBranch64 or IcedOpKind.NearBranch32 or IcedOpKind.NearBranch16
                    && ins.FlowControl is FlowControl.ConditionalBranch or FlowControl.UnconditionalBranch)
                {
                    var target = ins.NearBranchTarget;
                    if (function.Contains(target) && !visited.Contains(target))
                        queue.Enqueue(target);
                }

                if (ins.FlowControl is FlowControl.Return or FlowControl.UnconditionalBranch or FlowControl.IndirectBranch or FlowControl.Interrupt)
                    break;
            }

            if (items.Count > 0)
                blocks.Add((start, decoder.IP, items));
        }

        blocks.Sort((a, b) => a.Start.CompareTo(b.Start));
        var maxDecoded = 0UL;
        foreach (var b in blocks)
        {
            if (b.Start < maxDecoded) continue;
            result.Add(b);
            if (b.End > maxDecoded) maxDecoded = b.End;
        }
        return result;
    }

    private static ulong RangeEndContaining(CodeFunction function, ulong address)
    {
        if (address >= function.Start && address < function.End) return function.End;
        foreach (var frag in function.Fragments)
            if (address >= frag.Start && address < frag.End) return frag.End;
        return 0;
    }

    private bool IsGuardAccess(in Instruction ins, ulong target, IReadOnlyDictionary<ulong, UsageSlot> knownUsages)
    {
        if (knownUsages.ContainsKey(target)) return false;
        if (facts.Model.Image.RelocatedPointer(target) != 0) return false;
        var section = facts.Model.Image.SectionAt(target);
        if (section is null || section.Executable || !IsWritableData(section)) return false;
        var size = ins.MemorySize.GetSize();
        return size == 1;
    }

    private static bool IsWritableData(ImageSection section) =>
        (section.Flags & 1) != 0 || section.Name is ".data" or ".bss";

    private static bool IsReadOnlyData(ImageSection section) =>
        !section.Executable && !IsWritableData(section);

    private static bool ReadsMemory(in Instruction ins) =>
        ins.Mnemonic is Mnemonic.Mov or Mnemonic.Movzx or Mnemonic.Movsx or Mnemonic.Cmp or Mnemonic.Test;

    private static bool AffectsOnlyFlags(in Instruction ins) =>
        ins.Mnemonic is Mnemonic.Cmp or Mnemonic.Test;

    private static string RelativeOffset(CodeFunction function, ulong target)
    {
        if (target >= function.Start && target < function.End)
            return $"0+{target - function.Start:x}";
        for (var i = 0; i < function.Fragments.Length; i++)
        {
            var frag = function.Fragments[i];
            if (target >= frag.Start && target < frag.End)
                return $"{i + 1}+{target - frag.Start:x}";
        }
        return target.ToString("x");
    }

    private string DescribeExternalTarget(ulong target)
    {
        if (facts.Helpers.At(target) is { Kind: not HelperKind.Unknown } helper)
            return $"helper:{helper.Kind}:{helper.Detail}";
        return target.ToString("x");
    }

    private string DescribeMemoryTarget(ulong target)
    {
        if (facts.Usages.At(target) is { } slot)
            return $"slot:{slot.Address:x}";
        var relocated = facts.Model.Image.RelocatedPointer(target);
        if (relocated != 0)
            return $"reloc:{relocated:x}";
        var section = facts.Model.Image.SectionAt(target);
        if (section is not null && IsReadOnlyData(section))
            return "lit:" + Convert.ToHexString(facts.Model.Image.ReadUpTo(target, 8));
        return $"mem:{target:x}";
    }

    private static void AppendMasked(StringBuilder text, byte[] bytes, int maskOff, int maskSize)
    {
        for (var i = 0; i < bytes.Length; i++)
        {
            if (maskSize > 0 && i >= maskOff && i < maskOff + maskSize)
                text.Append("xx");
            else
                text.Append(bytes[i].ToString("x2"));
        }
    }
}
