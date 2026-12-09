using System.Buffers.Binary;
using System.Security.Cryptography;
using Iced.Intel;

namespace Cpp2CS.Image;

/// <summary>MSVC 已知完整处理器及无调用解码器的原生格式见证；不证明外部处理逻辑或托管异常投影。</summary>
internal static class WindowsFh4LayoutProof
{
    internal enum Match { UnknownHandler, UnverifiedDecoder, NonSeparatedNonCatch, Verified }
    // 独立的 MSVC 14.44 x64 libvcruntime.lib（SHA-256 E4F8DAF356D63592FF6D6F7AD90C8C9DA4C1230273AD113A9A2B56AFD6BFCB04）。
    // 比对完整 COFF COMDAT，归零列明的重定位字段，并独立核对其目标与只读数据。
    private const string HandlerHash = "B068507C5A60121447C4E982F23524470E287E29F49507E64BD110D82DB461E2";
    private const string DecoderHash = "0E9C1A708E8C7E8E16369652B7E6AFBAA2185978615C73CFF1A5B3367D4BE54D";
    private const string WrapperHash = "1DA1F663044FFD41D13FC0C0F3F3AF030395D7FDCCF56530E71263C70BD8E33F";

    internal static Match Identify(ImageDocument image, FunctionTable functions, ulong handler)
    {
        if (!WindowsCoffReference.Matches(image, functions, handler, 200, [65, 78, 87, 123, 174], HandlerHash)) return Match.UnknownHandler;
        var ptd = WindowsCoffReference.Relative(image, handler + 65);
        if (!image.IsExecutable(ptd) || WindowsCoffReference.Relative(image, handler + 78) != ptd || WindowsCoffReference.Relative(image, handler + 87) != ptd) return Match.UnknownHandler;
        var wrapper = WindowsCoffReference.Relative(image, handler + 174);
        if (!WindowsCoffReference.Matches(image, functions, wrapper, 75, [49, 56], WrapperHash)
            || !image.IsExecutable(WindowsCoffReference.Relative(image, wrapper + 49)) || !image.IsExecutable(WindowsCoffReference.Relative(image, wrapper + 56))) return Match.UnknownHandler;
        var decoder = WindowsCoffReference.Relative(image, handler + 123);
        if (functions.Locate(decoder) is not { } hit || hit.Root.Start != decoder || hit.Root.Fragments.Length != 0
            || hit.Range.Size < 116 || image.SectionAt(decoder) is not { Executable: true } section
            || (section.Flags & 1) != 0) return Match.UnverifiedDecoder;
        var prefix = image.ReadUpTo(decoder, 116);
        if (prefix.Length != 116 || WindowsCoffReference.Relative(decoder + 33, prefix[33..]) != image.PreferredBase) return Match.UnverifiedDecoder;
        var lengths = image.PreferredBase + BinaryPrimitives.ReadUInt32LittleEndian(prefix[63..]);
        var shifts = image.PreferredBase + BinaryPrimitives.ReadUInt32LittleEndian(prefix[70..]);
        if (!WindowsExceptionFacts.Readable(image, lengths, 16) || !WindowsExceptionFacts.Readable(image, shifts, 16)
            || !image.ReadUpTo(lengths, 16).SequenceEqual(System.Convert.FromHexString("FFFEFFFDFFFEFFFCFFFEFFFDFFFEFFFB"))
            || !image.ReadUpTo(shifts, 16).SequenceEqual(System.Convert.FromHexString("1912190B191219041912190B19121900"))) return Match.UnverifiedDecoder;
        if (WindowsCoffReference.Matches(image, functions, decoder, 300, [33, 63, 70, 160, 167, 249, 256], DecoderHash)
            && image.PreferredBase + image.ReadU32(decoder + 160) == lengths
            && image.PreferredBase + image.ReadU32(decoder + 249) == lengths
            && image.PreferredBase + image.ReadU32(decoder + 167) == shifts
            && image.PreferredBase + image.ReadU32(decoder + 256) == shifts) return Match.Verified;

        // 从同一个 COFF 成员分出 header->BBT->unwind/try 前缀，以及普通根的所有可达后缀。
        if (!WindowsCoffReference.HashMatches(image, decoder, 116, [33, 63, 70], "C93436D8F0A9515D490F5FA6B9D647079D55CB8591C87741FA0C054FC2BBB850"))
            return Match.UnverifiedDecoder;
        return OrdinaryPaths(image, hit.Range, false) || OrdinaryPaths(image, hit.Range, true)
            ? Match.NonSeparatedNonCatch : Match.UnverifiedDecoder;
    }

    // 从 COFF 核实的后缀起点到 RET。前两条分别完整定义零寄存器和输入游标，
    // 两个易失寄存器均先写后读，因此允许其物理分配对调。其余寄存器、指令及顺序全部匹配。
    private static bool OrdinaryPaths(ImageDocument image, FunctionRange range, bool swap)
    {
        var pc = range.Start + 116;
        ulong ipMap = 0;
        using var bytes = new MemoryStream();
        var encoder = Encoder.Create(64, new StreamCodeWriter(bytes));
        using var original = new MemoryStream();
        var originalEncoder = Encoder.Create(64, new StreamCodeWriter(original));
        for (var index = 0; index < 17; index++)
        {
            if (!range.Contains(pc) || !X64InstructionReader.Read(image, pc, range.End, out var op)) return false;
            original.SetLength(0);
            if (!originalEncoder.TryEncode(op, pc, out _, out _) || !image.Read(pc, op.Length)
                .SequenceEqual(original.GetBuffer().AsSpan(0, (int)original.Length))) return false;
            pc = op.NextIP;
            if (index is 3 or 5 or 9)
            {
                if (op.Op0Kind != OpKind.NearBranch64 || !range.Contains(op.NearBranch64)) return false;
                // JNE(rawIP) 或 JE(!IsSeparated) 必到同一复制块；JE(!IsCatch) 到还原寄存器的返回块。
                if (index == 3) ipMap = op.NearBranch64;
                else
                {
                    if (index == 5 && op.NearBranch64 != ipMap) return false;
                    pc = op.NearBranch64;
                }
                op.NearBranch64 = 0;
            }
            if (swap)
            {
                for (var i = 0; i < op.OpCount; i++)
                    if (op.GetOpKind(i) == OpKind.Register) op.SetOpRegister(i, Swap(op.GetOpRegister(i)));
                op.MemoryBase = Swap(op.MemoryBase);
                op.MemoryIndex = Swap(op.MemoryIndex);
            }
            if (!encoder.TryEncode(op, 0, out _, out _)) return false;
        }
        // 独立 COFF 偏移 [0x74,0x85)、[0xe1,0xed)、[0x111,0x12c)，三个条件转移的目标已单验。
        return System.Convert.ToHexString(SHA256.HashData(bytes.GetBuffer().AsSpan(0, (int)bytes.Length))) ==
            "C33A0B9FA012C2D2E1012236A197A0A758987B98137416772002FF80A28E3660";
    }

    private static Register Swap(Register register) => register switch
    {
        Register.RDX => Register.R8, Register.R8 => Register.RDX,
        Register.EDX => Register.R8D, Register.R8D => Register.EDX,
        Register.DL => Register.R8L, Register.R8L => Register.DL,
        _ => register,
    };
}
