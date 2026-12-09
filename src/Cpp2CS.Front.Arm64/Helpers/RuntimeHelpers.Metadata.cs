namespace Cpp2CS.Front.Arm64;

public sealed partial class RuntimeHelpers
{
    private readonly HashSet<ulong> metadataDecoders = [];

    private void FindMetadataDecoders(IEnumerable<ulong> slotTargets)
    {
        var seen = new HashSet<ulong>();
        foreach (var target in slotTargets)
            if (MetadataEntry(target) is { } entry && seen.Add(entry.Decoder) && IsMetadataDecoder(entry.Decoder))
                metadataDecoders.Add(entry.Decoder);
    }

    // 源实现的 void 入口在调用 MetadataCache 后执行完整屏障；返回值入口只是带原始实参的尾跳。
    private (ulong Decoder, bool Returns)? MetadataEntry(ulong target) =>
        ArmMetadataEntry(target, map.Word, DirectBody, a => map.At(a) is { } f && f.Start == a ? f.Size : null);

    internal static (ulong Decoder, bool Returns)? ArmMetadataEntry(ulong target, Func<ulong, uint?> word,
        Func<ulong, ulong?> direct, Func<ulong, ulong?> size)
    {
        if (direct(target) is not { } entry || size(entry) is not { } length) return null;
        var returns = true;
        if (length == 20 && word(entry) == 0xf81f0ffe && word(entry + 4) is { } call && A64.IsBl(call)
            && word(entry + 8) == A64.DmbIsh && word(entry + 12) == 0xf84107fe && word(entry + 16) == 0xd65f03c0)
        {
            if (direct(A64.Imm26Target(call, entry + 4)) is not { } callee) return null;
            entry = callee;
            returns = false;
        }
        // MetadataCache::InitializeRuntimeMetadata(uintptr_t*): 设置 throwOnError=true，X0 仍是槽地址。
        return size(entry) == 8 && word(entry) == 0x52800021
            && word(entry + 4) is { } tail && A64.IsB(tail) && direct(A64.Imm26Target(tail, entry + 4)) is { } decoder
            ? (decoder, returns) : null;
    }

    // 独立基准取自具名运行时参考实现 GlobalMetadata::InitializeRuntimeMetadata(uintptr_t*, bool)。
    // 完整函数包括原子读取与重试、已初始化快出口、七个令牌分支、空结果与发布/返回路径。
    // 只归一链接时会变的地址字段；这些字段指向的表、全局单元与跨单元目标还需逐项核实。
    private bool IsMetadataDecoder(ulong start) => MatchesArmMetadataDecoder(start, map.Image, map.Word, DirectBody,
        a => map.At(a) is { Region: CodeRegion.Runtime } f && f.Start == a ? f.Size : null,
        a => BarrierAt(a) is { Destination: 0, StoredValue: null });

    internal static bool MatchesArmMetadataDecoder(ulong start, ImageDocument image, Func<ulong, uint?> instruction,
        Func<ulong, ulong?> direct, Func<ulong, ulong?> runtimeSize, Func<ulong, bool> barrier)
    {
        if (runtimeSize(start) != 428) return false;
        const string reference = "8D9D881901725E26E68117CEB7C3B1237802D54628E1838DBC1B96248559542A";
        // ADRP 页、ADD/LDR 页内偏移及两处跨编译单元 BL；未列出的任何指令位必须完整相同。
        const uint pageBits = 0x9f00001f, immediateBits = 0xffc003ff, branchBits = 0xfc000000;
        ReadOnlySpan<ReferenceField> fields =
        [
            new(0x34, pageBits), new(0x38, immediateBits), new(0x70, pageBits), new(0x74, immediateBits),
            new(0x84, pageBits), new(0x88, immediateBits), new(0x8c, pageBits), new(0x90, immediateBits),
            new(0xbc, pageBits), new(0xc0, immediateBits), new(0xcc, pageBits), new(0xd0, immediateBits),
            new(0xd4, pageBits), new(0xd8, immediateBits), new(0x100, branchBits), new(0x104, immediateBits),
            new(0x128, pageBits), new(0x12c, immediateBits), new(0x130, pageBits), new(0x134, immediateBits),
            new(0x198, immediateBits), new(0x1a0, branchBits),
        ];
        if (image.SectionAt(start) is not { Executable: true } text || (text.Flags & 1) != 0 || !text.Contains(start + 427)
            || !NativeReferenceBody.Matches(image, start, 428, fields, reference)) return false;
        uint Word(int offset) => instruction(start + (ulong)offset)!.Value;
        ulong Page(int offset) => A64.AdrpPage(Word(offset), start + (ulong)offset);
        ulong Global(int page, int read) => Page(page) + A64.AccessOffset(Word(read));
        ulong Call(int offset) => A64.Imm26Target(Word(offset), start + (ulong)offset);

        // 对应 TypeInfo、Il2CppType、MethodDef、FieldInfo、StringLiteral、MethodRef、FieldRva 的七个入口。
        var table = Page(0x34) + A64.AddImmediate(Word(0x38));
        ReadOnlySpan<byte> cases = [4, 8, 0, 13, 27, 0, 54];
        if (image.SectionAt(table) is not { Executable: false } section || (section.Flags & 1) != 0 || !section.Contains(table + 6)
            || !image.ReadUpTo(table, cases.Length).SequenceEqual(cases)) return false;

        var registration = Global(0x70, 0x74);
        var header = Global(0x84, 0x88);
        var metadata = Global(0x8c, 0x90);
        var strings = Global(0xbc, 0xc0);
        ulong[] globals = [registration, header, metadata, strings];
        bool RuntimeEntry(ulong a) => runtimeSize(a).HasValue;
        return metadata == registration + 8 && header == metadata + 8 && strings == registration + 64
            && globals.All(a => (a & 7) == 0 && image.SectionAt(a) is { Executable: false } sec
                && (sec.Flags & 1) != 0 && sec.Contains(a + 7))
            && header == Global(0xcc, 0xd0) && header == Global(0x128, 0x12c)
            && metadata == Global(0xd4, 0xd8) && metadata == Global(0x130, 0x134)
            && strings == Global(0xbc, 0x104) && strings == Global(0xbc, 0x198)
            && RuntimeEntry(Call(0x50)) && RuntimeEntry(Call(0x68)) && RuntimeEntry(Call(0x160))
            && image.Exports.TryGetValue("il2cpp_string_new_len", out var create) && direct(create) is { } stringBody
            && RuntimeEntry(stringBody) && direct(Call(0x100)) == stringBody && barrier(Call(0x1a0));
    }
}
