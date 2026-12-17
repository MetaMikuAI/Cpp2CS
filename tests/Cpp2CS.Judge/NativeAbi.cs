using Cpp2CS.Facts;
using Cpp2CS.Ir;
using Cpp2CS.Model;

namespace Cpp2CS.Judge;

internal enum NativeAbiKind { Void, Integer, Pointer, Float, Aggregate }

internal sealed record NativeAbiShape(NativeAbiKind Kind, int Size, int Alignment, int FloatWidth = 0, int[]? HfaOffsets = null)
{
    public string Category => Kind != NativeAbiKind.Aggregate ? Kind.ToString()
        : HfaOffsets is { Length: > 0 } h ? $"HFA{h.Length}x{FloatWidth}"
        : Size <= 16 ? "打包≤16" : "间接>16";
}

/// <summary>Width 截到类型的存储大小，仍可含内部/尾部填充；对照必须另按 Leaves 比较可观察的字段。</summary>
internal sealed record NativeAbiPiece(Storage Register, int Width, int Offset);

internal sealed record NativeAbiLocation(NativeAbiShape Shape, bool Indirect, NativeAbiPiece[] Pieces, int? StackOffset = null)
{
    public override string ToString() => $"{Shape.Category}/{(Indirect ? "副本地址:" : "")}" +
        (StackOffset is { } s ? $"sp+{s}" : string.Join(",", Pieces.Select(p => $"{p.Register}:{p.Width}@{p.Offset}")));
}

/// <summary>独立分类器产出的完整原生调用签名（含栈参数区长度、隐藏返回缓冲区与 MethodInfo 位置）。</summary>
internal sealed record NativeAbiSignature(
    NativeAbiLocation? This,
    NativeAbiLocation[] Parameters,
    NativeAbiLocation MethodInfo,
    NativeAbiLocation? Return,
    int StackBytes);

internal sealed record NativeAbiLeaf(int Offset, int Size, TypeRef Type, string Path);

/// <summary>对照器独立 ABI 分类器契约（不引用、不调用前端的 IManagedAbi，用于布置原生实参与逐项核对前端分类）。</summary>
internal interface INativeAbiClassifier
{
    NativeAbiShape Describe(TypeRef type);
    NativeAbiLeaf[] Leaves(TypeRef type);
    NativeAbiSignature Classify(MethodRef method);
}

/// <summary>各独立分类器共用的基础元数据类型识别（不涉及调用约定分类规则）。</summary>
internal static class NativeAbiTypes
{
    internal static readonly NativeAbiShape Pointer = new(NativeAbiKind.Pointer, 8, 8);

    public static bool IsStruct(TypeRef type) => type is DefinitionRef { Definition.IsValueType: true, Definition.IsEnum: false } d
        && Primitive(d) is null;

    internal static NativeAbiShape? Primitive(DefinitionRef type)
    {
        if (type.Definition is not { Assembly: "mscorlib.dll", Namespace: "System", DeclaringType: null } t) return null;
        return t.Name switch
        {
            "Void" => new(NativeAbiKind.Void, 0, 1),
            "Boolean" or "Byte" or "SByte" => new(NativeAbiKind.Integer, 1, 1),
            "Char" or "Int16" or "UInt16" => new(NativeAbiKind.Integer, 2, 2),
            "Int32" or "UInt32" => new(NativeAbiKind.Integer, 4, 4),
            "Int64" or "UInt64" => new(NativeAbiKind.Integer, 8, 8),
            "IntPtr" or "UIntPtr" => Pointer,
            "Single" => new(NativeAbiKind.Float, 4, 4, 32),
            "Double" => new(NativeAbiKind.Float, 8, 8, 64),
            _ => null,
        };
    }

    internal static NativeAbiLeaf[] CollectLeaves(TypeRef type, FieldLayouts layouts, Func<TypeRef, NativeAbiShape> describe)
    {
        var leaves = new List<NativeAbiLeaf>();
        void Visit(TypeRef current, int offset, string path, HashSet<TypeRef> active)
        {
            if (!IsStruct(current))
            {
                var shape = describe(current);
                leaves.Add(new(offset, shape.Size, current, path));
                return;
            }
            if (!active.Add(current)) throw new NotSupportedException($"递归值类型 {current}");
            var layout = layouts.Of((DefinitionRef)current) ?? throw new NotSupportedException($"布局未知 {current}");
            foreach (var slot in layout.Fields)
                Visit(slot.Type, offset + slot.Offset - RuntimeLayout.ObjectHeaderSize,
                    path.Length == 0 ? slot.Field.Name : path + "." + slot.Field.Name, active);
            active.Remove(current);
        }
        Visit(type, 0, "", []);
        return leaves.ToArray();
    }
}
