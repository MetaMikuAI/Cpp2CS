using Cpp2CS.Facts;
using Cpp2CS.Image;
using Cpp2CS.Model;
using Iced.Intel;

namespace Cpp2CS.Front.X64;

using IcedOpKind = Iced.Intel.OpKind;

/// <summary>x86_64 前端对平台专有代码模式的识别（兼容 SysV ELF64 与 Win64 PE64）。</summary>
public sealed class X64CodePatterns(BaseFacts facts) : INativeCodePatterns
{
    private readonly Register firstIntArg = facts.Model?.Image?.Format == BinaryFormat.Pe64 ? Register.RCX : Register.RDI;

    public int SharedFieldTemplateWidth(ulong address) => 0;

    public bool IsThreadStaticLookup(ulong target) => false;

    public ulong? AdjustorThunkTarget(ulong entryAddress)
    {
        if (facts.Code?.At(entryAddress) is not { } thunk || thunk.Start != entryAddress || thunk.Size is 0 or > 16)
            return null;
        var span = SliceCode(entryAddress, thunk.End);
        if (span.IsEmpty) return null;
        var decoder = Decoder.Create(64, new ByteArrayCodeReader(span.ToArray()), entryAddress);
        decoder.Decode(out var first);
        if (first.IsInvalid || first.Length == 0) return null;

        var adjusts = (first.Mnemonic == Mnemonic.Add
                && first.Op0Kind == IcedOpKind.Register && first.Op0Register == firstIntArg
                && first.Op1Kind is IcedOpKind.Immediate8to64 or IcedOpKind.Immediate32to64
                && first.GetImmediate(1) == (ulong)facts.RuntimeLayout.ObjectHeaderSize)
            || (first.Mnemonic == Mnemonic.Lea
                && first.Op0Kind == IcedOpKind.Register && first.Op0Register == firstIntArg
                && first.Op1Kind == IcedOpKind.Memory
                && first.MemoryBase == firstIntArg && first.MemoryIndex == Register.None
                && first.MemoryDisplacement64 == (ulong)facts.RuntimeLayout.ObjectHeaderSize);
        if (!adjusts) return null;

        decoder.Decode(out var jump);
        if (jump.IsInvalid || jump.Length == 0 || jump.Mnemonic != Mnemonic.Jmp
            || jump.Op0Kind is not (IcedOpKind.NearBranch64 or IcedOpKind.NearBranch32 or IcedOpKind.NearBranch16))
            return null;
        return jump.NearBranchTarget;
    }

    public bool IsDirectTrampolineTo(ulong entry, ulong target) => AdjustorThunkTarget(entry) == target;

    public bool AreIdenticalBodies(CodeFunction left, CodeFunction right)
    {
        if (left.Size != right.Size || left.Size == 0
            || left.ExceptionRegions.Length != 0 || right.ExceptionRegions.Length != 0
            || left.Fragments.Length != 0 || right.Fragments.Length != 0)
            return false;
        var leftBytes = SliceCode(left.Start, left.End);
        var rightBytes = SliceCode(right.Start, right.End);
        if (leftBytes.Length != rightBytes.Length || leftBytes.IsEmpty) return false;

        bool SameTarget(ulong a, ulong b) => left.Contains(a) && right.Contains(b)
            ? a - left.Start == b - right.Start
            : !left.Contains(a) && !right.Contains(b) && a == b;

        var leftDecoder = Decoder.Create(64, new ByteArrayCodeReader(leftBytes.ToArray()), left.Start);
        var rightDecoder = Decoder.Create(64, new ByteArrayCodeReader(rightBytes.ToArray()), right.Start);
        while (leftDecoder.IP < left.End && rightDecoder.IP < right.End)
        {
            leftDecoder.Decode(out var insA);
            rightDecoder.Decode(out var insB);
            if (insA.IsInvalid || insB.IsInvalid || insA.Length == 0 || insA.Length != insB.Length || insA.Code != insB.Code)
                return false;

            var offA = (int)(insA.IP - left.Start);
            var offB = (int)(insB.IP - right.Start);
            var spanA = leftBytes.Slice(offA, insA.Length);
            var spanB = rightBytes.Slice(offB, insB.Length);

            if (insA.Op0Kind is IcedOpKind.NearBranch64 or IcedOpKind.NearBranch32 or IcedOpKind.NearBranch16)
            {
                if (!SameTarget(insA.NearBranchTarget, insB.NearBranchTarget)) return false;
                var coA = leftDecoder.GetConstantOffsets(in insA);
                var coB = rightDecoder.GetConstantOffsets(in insB);
                if (coA.ImmediateOffset != coB.ImmediateOffset || coA.ImmediateSize != coB.ImmediateSize) return false;
                if (!EqualExcept(spanA, spanB, coA.ImmediateOffset, coA.ImmediateSize)) return false;
            }
            else if (insA.IsIPRelativeMemoryOperand)
            {
                if (!insB.IsIPRelativeMemoryOperand || insA.IPRelativeMemoryAddress != insB.IPRelativeMemoryAddress)
                    return false;
                var coA = leftDecoder.GetConstantOffsets(in insA);
                var coB = rightDecoder.GetConstantOffsets(in insB);
                if (coA.DisplacementOffset != coB.DisplacementOffset || coA.DisplacementSize != coB.DisplacementSize) return false;
                if (!EqualExcept(spanA, spanB, coA.DisplacementOffset, coA.DisplacementSize)) return false;
            }
            else if (!spanA.SequenceEqual(spanB))
            {
                return false;
            }
        }
        return leftDecoder.IP == left.End && rightDecoder.IP == right.End;
    }

    private ReadOnlySpan<byte> SliceCode(ulong start, ulong end) =>
        end > start && facts.Code is X64CodeMap x64
            ? x64.Slice(start, end)
            : end > start ? facts.Code.Image.ReadUpTo(start, checked((int)(end - start))) : [];

    private static bool EqualExcept(ReadOnlySpan<byte> a, ReadOnlySpan<byte> b, int maskOffset, int maskSize)
    {
        for (var i = 0; i < a.Length; i++)
        {
            if (maskSize > 0 && i >= maskOffset && i < maskOffset + maskSize) continue;
            if (a[i] != b[i]) return false;
        }
        return true;
    }
}
