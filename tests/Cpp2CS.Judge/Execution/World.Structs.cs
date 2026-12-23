using Cpp2CS.Facts;
using Cpp2CS.Model;

namespace Cpp2CS.Judge.Execution;

internal sealed partial class World
{
    private readonly HashSet<ulong> padding = [];
    private readonly Dictionary<TypeRef, int[]> structPadding = new();
    private readonly Dictionary<(int, TypeRef), byte[]> structReturns = new();
    private readonly Dictionary<(int Call, int Argument, TypeRef Type), byte[]> callWrites = new();

    /// <summary>和返回值共用同一个 World：含引用的后值必须只分配一次，不能在两侧分别生成对象。</summary>
    public byte[] CallWriteBytes(int ordinal, int argument, TypeRef type)
    {
        if (!callWrites.TryGetValue((ordinal, argument, type), out var value))
            callWrites.Add((ordinal, argument, type), value = ValueBytes(type, $"call{ordinal}.out{argument}"));
        return value;
    }

    /// <summary>堆在每一侧开始执行时都是空的：上一次执行在堆上登记的填充要去掉，否则同一地址换成别的对象后，它的真实字节会被当成填充。</summary>
    public void ForgetHeapPadding() => padding.RemoveWhere(address => address - HeapBase < HeapSize);

    public bool Observable(ulong address) => Compared(address) && !padding.Contains(address);

    /// <summary>仅排除已由字段布局证明的结构体填充；普通对象/运行时数据的比较规则不变。</summary>
    private int[] PaddingOffsets(TypeRef type)
    {
        if (structPadding.TryGetValue(type, out var cached)) return cached;
        if (!NativeAbiTypes.IsStruct(type)) return structPadding[type] = [];
        var bytes = new bool[StorageSize(type)];
        foreach (var leaf in Index.StructAbi.Classifier.Leaves(type))
            for (var i = 0; i < leaf.Size; i++) bytes[leaf.Offset + i] = true;
        var list = new List<int>();
        for (var i = 0; i < bytes.Length; i++) if (!bytes[i]) list.Add(i);
        return structPadding[type] = list.ToArray();
    }

    public void RegisterValue(ulong address, TypeRef type)
    {
        foreach (var offset in PaddingOffsets(type)) padding.Add(address + (ulong)offset);
    }

    public void RegisterObject(ulong address, TypeRef type)
    {
        if (NativeAbiTypes.IsStruct(type))
        {
            RegisterValue(address + (ulong)RuntimeLayout.ObjectHeaderSize, type);
            return;
        }
        for (var current = type as DefinitionRef; current is not null;
             current = current.Definition.BaseType?.Substitute(current.Arguments, []) as DefinitionRef)
            if (Layouts.Of(current) is { } layout)
                foreach (var field in layout.Fields) RegisterValue(address + (ulong)field.Offset, field.Type);
    }

    public void RegisterArray(ulong address, TypeRef element, long length, int elementSize)
    {
        var offsets = PaddingOffsets(element);
        if (offsets.Length == 0) return;
        for (long i = 0; i < length; i++)
        {
            var item = address + (ulong)RuntimeLayout.ArrayData + (ulong)(i * elementSize);
            foreach (var offset in offsets) padding.Add(item + (ulong)offset);
        }
    }

    public byte[] ValueBytes(TypeRef type, string key)
    {
        if (!Aapcs64Classifier.IsStruct(type)) return StructAbi.Bytes(Value(type, key, 0), StorageSize(type));
        var result = new byte[StorageSize(type)];
        foreach (var leaf in Index.StructAbi.Classifier.Leaves(type))
            StructAbi.Bytes(Value(leaf.Type, $"{key}.{leaf.Path}", 0), leaf.Size).CopyTo(result, leaf.Offset);
        return result;
    }

    private ulong? stringDataOffset;

    /// <summary>
    /// 返回值是运行时常量的调用：RuntimeHelpers.OffsetToStringData 是字符串首字符的偏移，随意给一个数会让两侧都去读字符串之外的内存。
    /// 按入口地址认：几个方法共用这份机器码时，返回的都是这个数。调用事件照常记。
    /// </summary>
    public byte[]? ConstantReturn(MethodRef callee, TypeRef type)
    {
        stringDataOffset ??= Types.CorlibDefinition("System.Runtime.CompilerServices.RuntimeHelpers")?.Methods.FirstOrDefault(m => m is { Name: "get_OffsetToStringData", IsStatic: true, Parameters.Count: 0 }) is { } method
            ? Index.CodeAddress(new(method, [], [])) : 0;
        return stringDataOffset != 0 && !Aapcs64Classifier.IsStruct(type) && Index.CodeAddress(callee) == stringDataOffset ? StructAbi.Bytes((ulong)RuntimeLayout.StringChars, StorageSize(type)) : null;
    }

    public byte[] ReturnBytes(int ordinal, TypeRef type)
    {
        if (!Aapcs64Classifier.IsStruct(type)) return StructAbi.Bytes(ReturnValue(ordinal, type), StorageSize(type));
        if (!structReturns.TryGetValue((ordinal, type), out var bytes))
            structReturns.Add((ordinal, type), bytes = ValueBytes(type, $"return{ordinal}"));
        return bytes;
    }
}
