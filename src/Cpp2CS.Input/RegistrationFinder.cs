#nullable enable
using System;
using System.Collections.Generic;
using System.IO;
using System.Linq;
using Cpp2CS.Image;
using Cpp2CS.Runtime;

namespace Cpp2CS.Input
{
    /// <summary>注册表的位置，以及结构与它相符的格式。</summary>
    internal sealed record RegistrationLocation(ulong Code, ulong Metadata, IReadOnlyList<Il2CppFormat> Formats);

    /// <summary>
    /// 在映像里找 Il2CppCodeRegistration 与 Il2CppMetadataRegistration，并留下结构相符的格式。
    /// 只用加载器重定位过的指针：名为 mscorlib.dll 的模块在模块数组里，数组的地址和长度写在 CodeRegistration 里；类型定义的个数在 MetadataRegistration 里成对出现两次。
    /// </summary>
    internal static class RegistrationFinder
    {
        private const string CoreModule = "mscorlib.dll";
        /// <summary>注册表各张表的项数上限，只用来认出不是个数的值。</summary>
        private const uint CountLimit = 1 << 26;

        public static RegistrationLocation Find(ImageDocument image, MetadataFile metadata)
        {
            var modules = metadata.Count("images", "Image");
            var types = metadata.Count("typeDefinitions", "Type");
            var arrays = ModuleArrays(image, modules).ToArray();
            var found = new List<RegistrationLocation>();
            foreach (var shape in metadata.Formats.GroupBy(f => f.Offset("CodeModules")))
                foreach (var array in arrays)
                {
                    var code = array - (ulong)shape.Key;
                    var fitting = shape.Where(f => Fits(image, f, "Code", code) && ModulesFit(image, f, image.RelocatedPointer(array)!.Value, modules)).ToArray();
                    if (fitting.Length > 0) found.Add(new(code, 0, fitting));
                }
            if (arrays.Length == 0) throw new InvalidDataException($"找不到有 {modules} 个模块、其中有 {CoreModule} 的模块数组：二进制与元数据不配套，或者数据节被改过");
            if (found.Count == 0) throw new NotSupportedException($"代码注册表的结构与元数据版本 {metadata.Version} 已收录的格式都不相符");
            if (found.Count > 1) throw new InvalidDataException($"代码注册表有 {found.Count} 处候选：{string.Join("、", found.Select(f => $"0x{f.Code:x}"))}");

            var formats = found[0].Formats;
            var registrations = image.RelocatedPointers.Select(p => p.Key - (ulong)formats[0].Offset("RegistrationFieldOffsets"))
                .Where(at => Count(image, at, formats[0], "RegistrationFieldOffsetCount") == types && Count(image, at, formats[0], "RegistrationTypeSizeCount") == types
                    && Fits(image, formats[0], "Registration", at)).ToArray();
            return registrations is [var only] ? found[0] with { Metadata = only }
                : throw new InvalidDataException($"按 {types} 个类型定义找到 {registrations.Length} 处元数据注册表，应当恰好一处");
        }

        /// <summary>指向模块数组的指针所在的位置，它前面是数组的长度。</summary>
        private static IEnumerable<ulong> ModuleArrays(ImageDocument image, int count)
        {
            var names = Strings(image, CoreModule);
            var core = image.RelocatedPointers.Where(p => names.Contains(p.Value)).Select(p => p.Key).ToHashSet();
            var starts = image.RelocatedPointers.Where(p => core.Contains(p.Value))
                .SelectMany(p => Enumerable.Range(0, count).Select(i => p.Key - (ulong)i * sizeof(ulong))).ToHashSet();
            return image.RelocatedPointers.Where(p => starts.Contains(p.Value) && Word(image, p.Key - sizeof(ulong)) == (uint)count).Select(p => p.Key);
        }

        private static HashSet<ulong> Strings(ImageDocument image, string text)
        {
            var pattern = System.Text.Encoding.ASCII.GetBytes(text + "\0");
            var result = new HashSet<ulong>();
            foreach (var range in image.Ranges)
            {
                var data = image.Bytes.Span.Slice((int)range.FileOffset, (int)range.FileSize);
                for (int at = 0, next; (next = data[at..].IndexOf(pattern)) >= 0; at += next + 1) result.Add(range.Address + (ulong)(at + next));
            }
            return result;
        }

        private static bool ModulesFit(ImageDocument image, Il2CppFormat format, ulong array, int count)
        {
            var indirect = format.Offset("RgctxIndirect") != 0;
            for (var i = 0; i < count; i++)
            {
                if (image.RelocatedPointer(array + (ulong)i * sizeof(ulong)) is not { } module || !Fits(image, format, "Module", module)) return false;
                if (Count(image, module, format, "ModuleRgctxCount") == 0) continue;
                // 一项的内容写在定义里，或者由第 8 字节处的指针指到别处；看第一项就能分开。
                var first = image.RelocatedPointer(module + (ulong)format.Offset("ModuleRgctxs"))!.Value;
                if (image.RelocatedPointer(first + sizeof(ulong)).HasValue != indirect) return false;
            }
            return true;
        }

        /// <summary>
        /// 个数的位置上是不大的数而不是指针，指针的位置上是重定位过的指针或空，个数不为零时紧随其后的指针不为空。
        /// 结构错开一个字段，个数与指针就会对调，所以能分开长短不同的结构。
        /// </summary>
        private static bool Fits(ImageDocument image, Il2CppFormat format, string prefix, ulong at)
        {
            var needed = false;
            foreach (var (name, cell) in format.Fields(prefix).OrderBy(f => int.Parse(f.Cell)))
            {
                if (name.EndsWith("Size", StringComparison.Ordinal)) continue;
                var address = at + ulong.Parse(cell);
                if (Word(image, address) is not { } word) return false;
                var pointer = image.RelocatedPointer(address).HasValue;
                if (name.EndsWith("Count", StringComparison.Ordinal))
                {
                    if (pointer || word >= CountLimit) return false;
                    needed = word > 0;
                }
                else
                {
                    if (!pointer && (word != 0 || needed)) return false;
                    needed = false;
                }
            }
            return true;
        }

        private static long Count(ImageDocument image, ulong at, Il2CppFormat format, string field) =>
            Word(image, at + (ulong)format.Offset(field)) is { } word ? (uint)word : -1;

        private static ulong? Word(ImageDocument image, ulong address)
        {
            var place = image.Resolve(address);
            return place.Kind == AddressKind.FileBacked && place.AvailableBytes >= sizeof(ulong) ? image.ReadU64(address) : null;
        }
    }
}
