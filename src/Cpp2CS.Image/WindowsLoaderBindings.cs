using System.Buffers.Binary;

namespace Cpp2CS.Image;

public sealed record WindowsImport(string Library, string? Name, ushort? Ordinal)
{
    public override string ToString() => $"{Library}!{Name ?? (Ordinal is { } n ? $"#{n}" : "<bound>")}";
}

/// <summary>PE32+ 映像的加载器绑定：导入地址表（IAT）与 LoadConfig 目录中的 SecurityCookie / GuardCF 调度槽。</summary>
public sealed class WindowsLoaderBindings
{
    public IReadOnlyDictionary<ulong, WindowsImport> Imports { get; private init; } = new Dictionary<ulong, WindowsImport>();
    public ulong? GuardDispatchSlot { get; private init; }
    public ulong? SecurityCookieSlot { get; private init; }
    public string? ImportProblem { get; private init; }
    private ulong[] configSlots = [];
    internal IEnumerable<ulong> StartupSlots => Imports.Keys.Concat(configSlots);

    internal static WindowsLoaderBindings Read(ImageDocument image, (uint Rva, uint Size) imports, (uint Rva, uint Size) config)
    {
        // IMAGE_LOAD_CONFIG_DIRECTORY64 给出槽地址：offset 88 为 SecurityCookie，112/120 为 GuardCF 函数指针槽。
        ulong? Slot(int offset)
        {
            var length = offset + 8;
            if (config.Rva == 0 || config.Size < length) return null;
            var prefix = image.ReadUpTo(image.PreferredBase + config.Rva, length);
            if (prefix.Length < length || BinaryPrimitives.ReadUInt32LittleEndian(prefix) < length) return null;
            var slot = BinaryPrimitives.ReadUInt64LittleEndian(prefix[offset..]);
            return slot != 0 && image.Resolve(slot) is { Range: not null, AvailableBytes: >= 8 } ? slot : null;
        }
        var securityCookie = Slot(88);
        var dispatch = Slot(120);
        var slots = new Dictionary<ulong, WindowsImport>();
        var problem = ReadImports(image, imports, slots);
        return new()
        {
            Imports = problem is null ? slots : new Dictionary<ulong, WindowsImport>(),
            ImportProblem = problem,
            GuardDispatchSlot = dispatch is { } address && image.Resolve(address).Kind == AddressKind.FileBacked ? address : null,
            SecurityCookieSlot = securityCookie,
            configSlots = new[] { securityCookie, Slot(112), dispatch }.OfType<ulong>().ToArray(),
        };
    }

    private static string? ReadImports(ImageDocument image, (uint Rva, uint Size) directory, Dictionary<ulong, WindowsImport> slots)
    {
        if (directory == default) return null;
        if (directory.Rva == 0 || directory.Size < 20) return "import-directory-invalid";
        var start = image.PreferredBase + directory.Rva;
        for (ulong offset = 0; offset + 20 <= directory.Size; offset += 20)
        {
            var row = image.ReadUpTo(start + offset, 20);
            if (row.Length != 20) break;
            if (row.IndexOfAnyExcept((byte)0) < 0) return null;
            var ilt = BinaryPrimitives.ReadUInt32LittleEndian(row);
            var timestamp = BinaryPrimitives.ReadUInt32LittleEndian(row[4..]);
            var libraryRva = BinaryPrimitives.ReadUInt32LittleEndian(row[12..]);
            var iat = BinaryPrimitives.ReadUInt32LittleEndian(row[16..]);
            if (libraryRva == 0 || iat == 0 || Name(image, libraryRva) is not { } library) return "import-descriptor-invalid";
            var bound = ilt == 0 && timestamp != 0;
            var lookup = image.PreferredBase + (ilt == 0 ? iat : ilt);
            var table = image.PreferredBase + iat;
            var limit = Math.Min(image.Resolve(lookup).AvailableBytes, image.Resolve(table).AvailableBytes);
            var terminated = false;
            for (ulong i = 0; i + 8 <= limit; i += 8)
            {
                var bytes = image.ReadUpTo(lookup + i, 8);
                if (bytes.Length != 8 || image.Resolve(table + i).Kind != AddressKind.FileBacked) break;
                var value = BinaryPrimitives.ReadUInt64LittleEndian(bytes);
                if (value == 0) { terminated = true; break; }
                WindowsImport import;
                if (bound) import = new(library, null, null);
                else if ((value >> 63) != 0 && (value & 0x7fffffffffff0000UL) == 0) import = new(library, null, (ushort)value);
                else if (value <= uint.MaxValue - 2 && Name(image, (uint)value + 2) is { } symbol) import = new(library, symbol, null);
                else return "import-lookup-invalid";
                if (!slots.TryAdd(table + i, import)) return "import-slot-overlaps";
            }
            if (!terminated) return "import-table-unterminated";
        }
        return "import-directory-unterminated";
    }

    private static string? Name(ImageDocument image, uint rva) => image.ReadAsciiZ(image.PreferredBase + rva, 4096);
}
