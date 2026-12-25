#nullable enable
using System;
using System.Collections.Generic;
using System.IO;
using System.Linq;
using System.Text;
using Cpp2CS.Image;
using Cpp2CS.Runtime;

namespace Cpp2CS.Input
{
    /// <summary>Il2CppTypeEnum。</summary>
    internal enum ElementKind : byte
    {
        End = 0x00, Void = 0x01, Boolean = 0x02, Char = 0x03, I1 = 0x04, U1 = 0x05, I2 = 0x06, U2 = 0x07, I4 = 0x08, U4 = 0x09, I8 = 0x0a, U8 = 0x0b,
        R4 = 0x0c, R8 = 0x0d, String = 0x0e, Ptr = 0x0f, ByRef = 0x10, ValueType = 0x11, Class = 0x12, Var = 0x13, Array = 0x14, GenericInst = 0x15,
        TypedByRef = 0x16, I = 0x18, U = 0x19, FnPtr = 0x1b, Object = 0x1c, SzArray = 0x1d, MVar = 0x1e, Enum = 0x55, TypeIndex = 0xff,
    }

    /// <summary>二进制里的一个 Il2CppType。Data 的含义随种类而定：类型定义或泛型参数的编号，或者指向元素类型、数组描述、泛型类的指针。</summary>
    internal readonly record struct RuntimeType(ulong Pointer, ulong Data, uint Attributes, ElementKind Kind, bool IsByRef);

    internal readonly record struct MethodSpec(int Method, int TypeArguments, int MethodArguments);

    /// <summary>注册表指向的各张运行时表。字段位置由格式给出，指针一律经加载器重定位。</summary>
    internal sealed class RuntimeTables
    {
        private readonly ImageDocument image;
        private readonly Il2CppFormat format;
        private readonly ulong code, metadata;
        private readonly int byRefBit;

        public RuntimeTables(ImageDocument image, Il2CppFormat format, ulong code, ulong metadata)
        {
            this.image = image;
            this.format = format;
            this.code = code;
            this.metadata = metadata;
            byRefBit = format.Offset("TypeByrefBit");
        }

        public ulong Pointer(ulong address) => image.ReadPointer(address) ?? throw new InvalidDataException($"0x{address:x} 引用外部符号，不是注册表指针");

        public uint U32(ulong address) => image.ReadU32(address);

        public ulong[] Pointers(ulong array, long count)
        {
            if (count == 0) return [];
            if (array == 0) throw new InvalidDataException($"注册表数组为空指针但长度为 {count}");
            var result = new ulong[count];
            for (long i = 0; i < count; i++) result[i] = Pointer(array + (ulong)i * sizeof(ulong));
            return result;
        }

        public string CString(ulong address)
        {
            var bytes = image.ReadUpTo(address, 512);
            var end = bytes.IndexOf((byte)0);
            if (end < 0) throw new InvalidDataException($"0x{address:x} 处字符串未终止");
            return Encoding.UTF8.GetString(bytes[..end]);
        }

        /// <summary>结构里的一个字段。这个版本没有它时为 null。</summary>
        public ulong? Field(ulong at, string name) => format.Offset(name) is >= 0 and var offset ? at + (ulong)offset : null;

        public ulong[] CodeArray(string pointer, string count) => Array(code, pointer, count);
        public ulong[] MetadataArray(string pointer, string count) => Array(metadata, pointer, count);

        /// <summary>结构里由一个个数和一个指针表示的指针数组；这个版本没有这张表或表为空时为空。</summary>
        public ulong[] Array(ulong at, string pointer, string count) =>
            Field(at, pointer) is { } array && Pointer(array) is not 0 and var start ? Pointers(start, U32(at + (ulong)format.Offset(count))) : [];

        /// <summary>同上，返回数组的起点和项数，用于项不是指针的表。</summary>
        public (ulong Start, uint Count) Table(ulong at, string pointer, string count) =>
            Field(at, pointer) is { } array ? (Pointer(array), U32(at + (ulong)format.Offset(count))) : (0, 0);

        public ulong[] TypePointers() => MetadataArray("RegistrationTypes", "RegistrationTypeCount");

        public RuntimeType TypeAt(ulong pointer)
        {
            var bits = U32(pointer + 8);
            return new(pointer, Pointer(pointer), bits & 0xffff, (ElementKind)(bits >> 16 & 0xff), (bits >> byRefBit & 1) != 0);
        }

        /// <summary>Il2CppGenericInst 的实参。</summary>
        public ulong[] InstanceArguments(ulong instance) => Pointers(Pointer(instance + (ulong)format.Offset("GenericInstArguments")), U32(instance));

        /// <summary>Il2CppGenericClass 的泛型定义与类型实参。</summary>
        public (ulong Definition, ulong Arguments) GenericClass(ulong at) =>
            (Pointer(at + (ulong)format.Offset("GenericClassType")), Pointer(at + (ulong)format.Offset("GenericClassArguments")));

        /// <summary>Il2CppArrayType 的元素类型与维数。</summary>
        public (ulong Element, int Rank) ArrayType(ulong at) => (Pointer(at + (ulong)format.Offset("ArrayTypeElement")), image.Read(at + (ulong)format.Offset("ArrayTypeRank"), 1)[0]);

        public MethodSpec[] MethodSpecs()
        {
            var (start, count) = Table(metadata, "RegistrationMethodSpecs", "RegistrationMethodSpecCount");
            var size = (ulong)format.Offset("MethodSpecSize");
            return Enumerable.Range(0, (int)count).Select(i => start + (ulong)i * size).Select(row => new MethodSpec(image.ReadI32(row), image.ReadI32(row + 4), image.ReadI32(row + 8))).ToArray();
        }

        /// <summary>泛型方法表：{ 方法实例, { 代码, invoker, this 调整桩 } }，后三项是序号；没有调整桩的版本第四项为 -1。</summary>
        public (int Spec, int Method, int Adjustor)[] GenericMethods()
        {
            var (start, count) = Table(metadata, "RegistrationGenericMethodTable", "RegistrationGenericMethodTableCount");
            var size = (ulong)format.Offset("GenericMethodRowSize");
            return Enumerable.Range(0, (int)count).Select(i => start + (ulong)i * size)
                .Select(row => (image.ReadI32(row), image.ReadI32(row + 4), Field(row, "GenericMethodRowAdjustor") is { } adjustor ? image.ReadI32(adjustor) : -1)).ToArray();
        }

        /// <summary>按模块名（即程序集文件名）取方法代码表，下标是方法令牌的行号减一。</summary>
        public Dictionary<string, ulong[]> ModuleMethods() =>
            CodeArray("CodeModules", "CodeModuleCount").ToDictionary(m => CString(Pointer(m + (ulong)format.Offset("ModuleName"))), m => Array(m, "ModuleMethods", "ModuleMethodCount"));

        /// <summary>第 field 个字段的偏移；没有登记时为 -1。值类型的实例字段按装箱对象计，含对象头。</summary>
        public int FieldOffset(ulong offsets, int field) =>
            offsets != 0 && image.Resolve(offsets + (ulong)field * 4) is { Kind: AddressKind.FileBacked, AvailableBytes: >= 4 } ? image.ReadI32(offsets + (ulong)field * 4) : -1;
    }
}
