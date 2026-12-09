namespace Cpp2CS.Image;

internal sealed record ElfSection(string? Name, uint Type, ulong Flags, ulong VA, long Offset, ulong Size, uint Link, ulong Stride);
internal readonly record struct ElfSymbol(string Name, byte Info, ushort Section, ulong VA, ulong Size);

/// <summary>主映像与独立调试文件共用 ELF64 标头、节表和符号索引。</summary>
internal sealed class ElfTables
{
    internal ImageReader Reader { get; }
    internal ElfSection[] Sections { get; }
    internal uint ProgramCount { get; }
    internal ushort Machine { get; }
    internal InstructionSet InstructionSet => Machine == 183 ? InstructionSet.Arm64 : InstructionSet.X64;

    internal ElfTables(ImageReader reader)
    {
        Reader = reader;
        reader.Require(0, 64);
        Machine = reader.U16(18);
        if (reader.U32(0) != 0x464c457f || reader.Byte(4) != 2 || reader.Byte(5) != 1 || reader.Byte(6) != 1
            || Machine is not (183 or 62) || reader.U32(20) != 1 || reader.U16(16) is not (2 or 3) || reader.U16(52) != 64)
            throw new InvalidDataException("需要 little-endian ELF64 AArch64/x86-64 ET_EXEC/ET_DYN");
        var table = reader.Offset(reader.U64(40));
        ulong count = reader.U16(60);
        uint names = reader.U16(62);
        ProgramCount = reader.U16(56);
        if (table != 0)
        {
            if (reader.U16(58) != 64) throw new InvalidDataException("ELF section header 大小错误");
            reader.Require(table, 64);
            if (count == 0) count = reader.U64(table + 32);
            if (ProgramCount == 0xffff) ProgramCount = reader.U32(table + 44);
            if (names == 0xffff) names = reader.U32(table + 40);
            reader.Require(table, checked(count * 64));
        }
        else if (count != 0 || names != 0 || ProgramCount == 0xffff)
            throw new InvalidDataException("缺少 ELF 扩展编号所需 section table");

        long strings = 0;
        ulong length = 0;
        if (names != 0)
        {
            if (names >= count) throw new InvalidDataException("ELF section name table 索引越界");
            var header = table + names * 64L;
            if (reader.U32(header + 4) != 3) throw new InvalidDataException("ELF 节名未关联字符串表");
            strings = reader.Offset(reader.U64(header + 24));
            length = reader.U64(header + 32);
            reader.Require(strings, length);
        }
        Sections = new ElfSection[checked((int)count)];
        for (var i = 0; i < Sections.Length; i++)
        {
            var p = table + i * 64L;
            Sections[i] = new(length == 0 ? null : reader.String(strings, length, reader.U32(p)), reader.U32(p + 4),
                reader.U64(p + 8), reader.U64(p + 16), reader.Offset(reader.U64(p + 24)), reader.U64(p + 32), reader.U32(p + 40), reader.U64(p + 56));
        }
    }

    /// <summary>索引零是 ELF 保留的空符号。其余条目保留表中顺序，用于动态重定位或局部符号归属。</summary>
    internal IEnumerable<ElfSymbol> Symbols(ElfSection table)
    {
        if (table.Stride != 24 || table.Size % 24 != 0 || table.Link >= Sections.Length || Sections[table.Link] is not { Type: 3 } strings)
            throw new InvalidDataException("ELF 符号表长度、步长或关联字符串表无效");
        Reader.Require(strings.Offset, strings.Size);
        Reader.Require(table.Offset, table.Size);
        yield return new("", 0, 0, 0, 0);
        for (var p = table.Offset + 24; p < table.Offset + (long)table.Size; p += 24)
            yield return new(Reader.String(strings.Offset, strings.Size, Reader.U32(p)), Reader.Byte(p + 4),
                Reader.U16(p + 6), Reader.U64(p + 8), Reader.U64(p + 16));
    }
}
