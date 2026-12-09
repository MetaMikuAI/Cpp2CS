namespace Cpp2CS.Model;

/// <summary>托管类型的值类别和实际存储宽度。原生绑定只对所属入口提供布局见证。</summary>
internal static class ValueRepresentation
{
    internal static (TypeKind Kind, int? FixedSize, bool SignedInteger)? Primitive(TypeRef type)
    {
        var name = type switch
        {
            DefinitionRef { Definition: { Assembly: "mscorlib.dll", Namespace: "System", DeclaringType: null } d, Arguments.Count: 0 } => d.Name,
            PrimitiveRef { Name: "nint" } => "IntPtr",
            PrimitiveRef { Name: "void" } => "Void",
            _ => null,
        };
        return name switch
        {
            "Void" => (TypeKind.Void, 0, false),
            "Boolean" => (TypeKind.Bool, 1, false),
            "Byte" or "SByte" => (TypeKind.Int, 1, name == "SByte"),
            "Char" or "UInt16" or "Int16" => (TypeKind.Int, 2, name == "Int16"),
            "UInt32" or "Int32" => (TypeKind.Int, 4, name == "Int32"),
            "UInt64" or "Int64" => (TypeKind.Int, 8, name == "Int64"),
            "Single" => (TypeKind.Float, 4, false),
            "Double" => (TypeKind.Double, 8, false),
            "IntPtr" or "UIntPtr" => (TypeKind.Pointer, null, name == "IntPtr"),
            _ => null,
        };
    }

    // 未绑定形参及全共享 Any 既可能是对象引用，也可能是值；struct 约束只证明值语义。
    internal static bool? IsReference(TypeRef type) => type switch
    {
        ArrayRef or GenericParameterRef { IsReference: true } => true,
        GenericParameterRef { NativeScalar: not null } or GenericParameterRef { NativeAggregate: not null } => false,
        GenericParameterRef { Parameter: { } p } when p.Attributes.HasFlag(System.Reflection.GenericParameterAttributes.NotNullableValueTypeConstraint) => false,
        GenericParameterRef { NativeShared: true, Binding.Layout: { } witness } => IsReference(witness),
        GenericParameterRef => null,
        DefinitionRef { Definition.IsValueType: false } d => SharedTypes.IsVariableSized(d) ? null : true,
        _ => false,
    };

    internal static TypeKind? Kind(TypeRef type)
    {
        if (IsReference(type) == true) return TypeKind.Reference;
        return type switch
        {
            PointerRef or ByRefRef => TypeKind.Pointer,
            GenericParameterRef { NativeScalar: { } scalar } => Kind(scalar),
            GenericParameterRef { NativeAggregate: not null } => TypeKind.Struct,
            DefinitionRef d when SharedTypes.IsVariableSized(d) => null,
            _ => Primitive(ManagedTypes.Underlying(type))?.Kind ?? (type is DefinitionRef ? TypeKind.Struct : null),
        };
    }

    internal static int Size(TypeRef type, ITypeLayouts layouts) => layouts.TrySizeAndAlignment(type)?.Size ?? -1;

    internal static int StorageBits(TypeRef type, TypeKind? kind, ITypeLayouts layouts)
    {
        if (kind is null or TypeKind.Void) return -1;
        var bytes = Size(type, layouts);
        return bytes is > 0 and <= int.MaxValue / 8 ? bytes * 8 : -1;
    }

    internal static bool IsScalar(this TypeKind? kind) => kind is TypeKind.Bool or TypeKind.Int or TypeKind.Reference
        or TypeKind.Pointer or TypeKind.Float or TypeKind.Double;

    internal static bool IsFloating(this TypeKind kind) => kind is TypeKind.Float or TypeKind.Double;

    internal static int ScalarBits(TypeRef type, TypeKind? kind, ITypeLayouts layouts) =>
        kind.IsScalar() ? StorageBits(type, kind, layouts) : -1;
}
