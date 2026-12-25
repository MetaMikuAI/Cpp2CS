#nullable enable
using System;
using System.Buffers.Binary;
using System.Collections.Generic;
using System.IO;
using System.Linq;
using System.Text;
using Cpp2CS.Runtime;

namespace Cpp2CS.Input
{
    /// <summary>
    /// global-metadata.dat：文件头给出各段的位置，每段是定长的表或字节数据。表有哪些列、每列多宽由 <see cref="Il2CppFormat"/> 给出，这里不判断版本。
    /// </summary>
    internal sealed class MetadataFile
    {
        private const uint Magic = 0xFAB11BAF;
        private const int HeaderStart = 8;
        private readonly byte[] bytes;
        private readonly Dictionary<string, (int Offset, int Size, int? Count)> sections = [];
        private readonly Dictionary<string, int> widths = [];
        private readonly Dictionary<int, string> strings = [];
        private readonly Il2CppFormat format;

        /// <summary>
        /// 文件头版本对应的全部格式。它们的元数据部分相同，只有二进制里的结构不同。
        /// 文件头版本没有收录时在这里停止，不去猜它的结构。
        /// </summary>
        public IReadOnlyList<Il2CppFormat> Formats { get; }
        public int Version { get; }
        public ReadOnlySpan<byte> Bytes => bytes;

        private MetadataFile(byte[] bytes, int version, IReadOnlyList<Il2CppFormat> formats)
        {
            this.bytes = bytes;
            Version = version;
            Formats = formats;
            format = formats[0];
            var sized = format.Cell("Header.style") == "sized";
            var stride = sized ? 12 : 8;
            foreach (var (name, cell) in format.Fields("Header."))
            {
                if (name is "style" or "version") continue;
                var at = HeaderStart + int.Parse(cell) * stride;
                var section = (Offset: I32(at), Size: I32(at + 4), Count: sized ? I32(at + 8) : (int?)null);
                if (section.Offset < 0 || section.Size < 0 || (long)section.Offset + section.Size > bytes.Length)
                    throw new InvalidDataException($"元数据的 {name} 段越过文件末尾：0x{section.Offset:x}+0x{section.Size:x}");
                sections[name] = section;
            }
        }

        public static MetadataFile Open(string path)
        {
            var bytes = File.ReadAllBytes(path);
            if (bytes.Length < HeaderStart || BinaryPrimitives.ReadUInt32LittleEndian(bytes) != Magic)
                throw new NotSupportedException("元数据文件头不是标准的 global-metadata.dat：文件可能被加密或改过，需要先还原");
            var version = BinaryPrimitives.ReadInt32LittleEndian(bytes.AsSpan(4));
            var formats = Il2CppFormats.ForMetadata(version);
            return formats.Count > 0 ? new(bytes, version, formats)
                : throw new NotSupportedException($"尚未支持元数据版本 {version}，已收录的是 {Il2CppFormats.Supported}");
        }

        /// <summary>
        /// 较新的格式把几种索引按所指的表有多少项写成 1、2 或 4 字节。三种所指的表就在元数据里，类型表在二进制的注册表里，要由调用方给出项数。
        /// </summary>
        public void SetTypeCount(int count)
        {
            static int Width(int count) => count <= byte.MaxValue ? 1 : count <= ushort.MaxValue ? 2 : 4;
            widths["TypeIndex"] = Width(count);
            widths["TypeDefinitionIndex"] = Width(sections["typeDefinitions"].Count ?? int.MaxValue);
            widths["GenericContainerIndex"] = Width(sections["genericContainers"].Count ?? int.MaxValue);
            widths["ParameterIndex"] = Width(sections["parameters"].Count ?? int.MaxValue);
        }

        public bool Has(string section) => sections.ContainsKey(section);

        /// <summary>段里的项数。列宽还不知道时也能用：那样的格式在文件头里直接写了项数。</summary>
        public int Count(string section, string table) => sections[section].Count ?? Table(section, table).Count;

        public MetadataTable Table(string section, string table)
        {
            var (offset, size, count) = sections[section];
            var columns = new Dictionary<string, MetadataColumn>();
            var stride = 0;
            Add("", table);
            if (size % stride != 0 || count is { } written && written != size / stride)
                throw new InvalidDataException($"元数据的 {section} 段大小 0x{size:x} 与每项 {stride} 字节、共 {count?.ToString() ?? "未知"} 项不符");
            return new(this, offset, stride, size / stride, columns);

            void Add(string prefix, string from)
            {
                foreach (var (name, cell) in format.Fields(from + "."))
                {
                    if (cell == "AssemblyName") { Add(name + ".", cell); continue; }
                    var (width, kind) = cell switch
                    {
                        "i16" => (2, ColumnKind.Signed),
                        "u16" => (2, ColumnKind.Unsigned),
                        "i32" => (4, ColumnKind.Signed),
                        "u32" => (4, ColumnKind.Unsigned),
                        _ when cell.StartsWith("bytes", StringComparison.Ordinal) => (int.Parse(cell["bytes".Length..]), ColumnKind.Unsigned),
                        _ when widths.TryGetValue(cell, out var variable) => (variable, ColumnKind.Index),
                        _ => throw new InvalidDataException($"格式表里 {from}.{name} 的类型 {cell} 不认识"),
                    };
                    columns.Add(prefix + name, new(stride, width, kind));
                    stride += width;
                }
            }
        }

        /// <summary>只有一列索引的表。</summary>
        public int[] Indices(string section, string table)
        {
            var rows = Table(section, table);
            var result = new int[rows.Count];
            for (var i = 0; i < result.Length; i++) result[i] = rows[i]["index"];
            return result;
        }

        public string String(int index)
        {
            if (strings.TryGetValue(index, out var known)) return known;
            var tail = Data("strings", index);
            var end = tail.IndexOf((byte)0);
            if (end < 0) throw new InvalidDataException($"元数据字符串 0x{index:x} 没有结尾");
            return strings[index] = Encoding.UTF8.GetString(tail[..end]);
        }

        /// <summary>段内从 index 起到段末的字节。</summary>
        public ReadOnlySpan<byte> Data(string section, int index)
        {
            var (offset, size, _) = sections[section];
            if (index < 0 || index > size) throw new InvalidDataException($"元数据的 {section} 段没有 0x{index:x} 这个位置");
            return bytes.AsSpan(offset + index, size - index);
        }

        internal int I32(int offset) => BinaryPrimitives.ReadInt32LittleEndian(bytes.AsSpan(offset, 4));
    }

    /// <summary>Index 是按所指的表缩短过的索引：无符号，全为 1 表示没有。</summary>
    internal enum ColumnKind { Signed, Unsigned, Index }

    internal readonly record struct MetadataColumn(int Offset, int Width, ColumnKind Kind);

    internal sealed class MetadataTable(MetadataFile file, int offset, int stride, int count, Dictionary<string, MetadataColumn> columns)
    {
        public int Count => count;

        public MetadataRow this[int row] => (uint)row < (uint)count ? new(this, offset + row * stride)
            : throw new InvalidDataException($"元数据表只有 {count} 项，没有第 {row} 项");

        public bool Has(string column) => columns.ContainsKey(column);

        public IEnumerable<MetadataRow> Rows => Enumerable.Range(0, count).Select(i => this[i]);

        internal ReadOnlySpan<byte> Cell(int start, string column, out ColumnKind kind)
        {
            if (!columns.TryGetValue(column, out var at)) throw new InvalidOperationException($"这个版本的元数据表没有 {column} 列");
            kind = at.Kind;
            return file.Bytes.Slice(start + at.Offset, at.Width);
        }
    }

    /// <summary>元数据表的一项，按列名取值；列名与 libil2cpp 头文件一致。</summary>
    internal readonly struct MetadataRow(MetadataTable table, int start)
    {
        /// <summary>索引与个数；没有所指时是 -1。</summary>
        public int this[string column]
        {
            get
            {
                var cell = table.Cell(start, column, out var kind);
                return cell.Length switch
                {
                    1 => kind == ColumnKind.Index && cell[0] == byte.MaxValue ? -1 : cell[0],
                    2 when kind == ColumnKind.Signed => BinaryPrimitives.ReadInt16LittleEndian(cell),
                    2 => BinaryPrimitives.ReadUInt16LittleEndian(cell) is var value && kind == ColumnKind.Index && value == ushort.MaxValue ? -1 : value,
                    _ => BinaryPrimitives.ReadInt32LittleEndian(cell),
                };
            }
        }

        public uint U32(string column) => BinaryPrimitives.ReadUInt32LittleEndian(table.Cell(start, column, out _));

        public ReadOnlySpan<byte> Bytes(string column) => table.Cell(start, column, out _);
    }
}
