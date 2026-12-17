using Cpp2CS.Facts;
using Cpp2CS.Contracts;
using Cpp2CS.Model;

namespace Cpp2CS.Front.Arm64;

/// <summary>ARM64 前端对平台专有代码模式的识别。</summary>
public sealed class Arm64CodePatterns(BaseFacts facts) : INativeCodePatterns
{
    public int SharedFieldTemplateWidth(ulong address) => SharedFieldTemplates.WriteWidth(facts, address);

    public bool IsThreadStaticLookup(ulong target)
    {
        var code = facts.Code;
        if (code.Word(target) != 0xb9411400 || code.Word(target + 4) is not { } branch || !A64.IsB(branch)) return false;
        var lookup = A64.Imm26Target(branch, target + 4);
        return code.Word(lookup + 16) == 0x53107c13 && code.Word(lookup + 20) == 0x12003c14
            && code.Word(lookup + 32) is { } get && A64.IsBl(get)
            && code.At(A64.Imm26Target(get, lookup + 32))?.Import == "pthread_getspecific"
            && code.Word(lookup + 36) == 0xf8735808 && code.Word(lookup + 40) == 0xf8745900;
    }

    public ulong? AdjustorThunkTarget(ulong entryAddress)
    {
        if (facts.Code.At(entryAddress) is not { Size: 8 } thunk || thunk.Start != entryAddress
            || facts.Code.Word(entryAddress) != 0x91004000
            || facts.Code.Word(entryAddress + 4) is not { } jump || !A64.IsB(jump)) return null;
        return A64.Imm26Target(jump, entryAddress + 4);
    }

    public bool IsDirectTrampolineTo(ulong entry, ulong target) =>
        facts.Code.At(entry) is { Size: 8 }
        && facts.Code.Word(entry) == 0x91004000
        && facts.Code.Word(entry + 4) is { } jump && A64.IsB(jump) && A64.Imm26Target(jump, entry + 4) == target;

    public bool AreIdenticalBodies(CodeFunction left, CodeFunction right) => NativeCopy.Equal(left, right, facts.Code.Word);
}
