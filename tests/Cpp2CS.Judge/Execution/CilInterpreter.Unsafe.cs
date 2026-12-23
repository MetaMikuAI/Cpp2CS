using Cpp2CS.Model;

namespace Cpp2CS.Judge.Execution;

/// <summary>
/// System.Runtime.CompilerServices.Unsafe 的成员。库里的方法体只是占位，IL2CPP 编译时换成取址和加偏移（生成的 C++ 里是 il2cpp_unsafe_*），
/// 语义取自公开文档。形状里 &amp; 是引用，* 是指针，i 是整数，o 是对象；没有列出的成员仍是普通调用。
/// </summary>
internal static class UnsafeMembers
{
    public static bool Known(MethodDef method) => method.IsStatic && Shape(method) is
        "As(o)" or "As(&)" or "AsRef(*)" or "AsRef(&)" or "AsPointer(&)" or "SizeOf()" or "Add(&i)" or "AddByteOffset(&i)";

    public static string Shape(MethodDef method) => $"{method.Name}({string.Concat(method.Parameters.Select(p => p.Type switch
    {
        ByRefRef => '&',
        PointerRef => '*',
        GenericParameterRef => 'T',
        DefinitionRef d when ManagedTypes.PrimitiveName(d) is "Object" || d.Definition.FullName == "System.Object" => 'o',
        _ => 'i',
    }))})";
}

internal sealed partial class CilInterpreter
{
    private static StackValue UnsafeMember(CilSide side, MethodRef member, StackValue[] values)
    {
        // int 是有符号的元素个数；IntPtr 与 ulong 都是 64 位，按模相加。
        ulong Bytes(bool elements) => unchecked((ulong)values[1].Integer * (elements ? (ulong)side.World.StorageSize(member.MethodArguments[^1]) : 1));
        StackValue Offset(bool elements) => StackValue.O(side.Derived(values[0].Bits, unchecked(values[0].Bits + Bytes(elements))));
        return member.Method.Name switch
        {
            "As" => values[0],
            "AsRef" => StackValue.O(values[0].Bits),
            "AsPointer" => StackValue.I8(values[0].Bits),
            "SizeOf" => StackValue.I4(side.World.StorageSize(member.MethodArguments[^1])),
            "Add" => Offset(elements: true),
            "AddByteOffset" => Offset(elements: false),
            _ => throw new InvalidOperationException($"没有实现 {member}"),
        };
    }
}
