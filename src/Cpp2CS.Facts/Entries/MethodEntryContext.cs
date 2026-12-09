using Cpp2CS.Ir;

namespace Cpp2CS.Facts;

/// <summary>同一机器入口各托管本体共有的定义和隐藏参数位置。签名只在全部可分类时提供。</summary>
public sealed record MethodEntryContext(MethodRef? Method, Storage? MethodInfo, AbiSignature[] Signatures, bool OutsideTypeInitializer)
{
    // 某一候选未知或完整物理位置不同，都无法为整个入口提供同一隐藏实参。
    public static AbiPiece? CommonMethodInfo(AbiPiece? first, IEnumerable<AbiPiece?> others) =>
        first is not null && others.All(piece => piece == first) ? first : null;

    // 共享入口的每个签名必须在完整的同一寄存器位置传递同一托管类型。
    private IEnumerable<AbiValue> CommonRegisterValues()
    {
        if (Signatures.Length == 0) yield break;
        foreach (var value in Signatures[0].Arguments.Where(v => v is { Passing: Passing.Registers, Pieces.Length: > 0 }))
            if (Signatures.Skip(1).All(s => s.Arguments.Any(v => v.Passing == Passing.Registers
                && v.Pieces.SequenceEqual(value.Pieces) && TypeRefs.SameInstantiation(v.Type, value.Type))))
                yield return value;
    }

    public IEnumerable<AbiValue> CommonRegisterArguments() => CommonRegisterValues().Where(v => v.Pieces.Length == 1);

    // 入口对象可以是整个实参，也可以是按值聚合中恰好占据一个 GPR 的完整引用字段。
    public IEnumerable<(Storage Register, TypeRef Type)> CommonObjectRegisters(ITypeLayouts layouts)
    {
        foreach (var value in CommonRegisterValues())
            foreach (var piece in value.Pieces)
            {
                if (piece.Register.Bank != Bank.Gpr || piece.Width != layouts.DataLayout.PointerBits) continue;
                TypeRef? type = null;
                if (value.Pieces.Length == 1 && piece.Offset == 0) type = value.Type;
                else if (value.Pieces.Length > 1 && value.Type is DefinitionRef { Definition.IsValueType: true } aggregate
                    && aggregate.HasInstantiation(static _ => false))
                    type = layouts.FixedInstanceFieldType(aggregate, piece.Offset, piece.Width, FieldStorage.Unboxed);
                if (type is DefinitionRef reference && ManagedTypes.IsReferenceType(reference))
                    yield return (piece.Register, reference);
            }
    }

    public static MethodEntryContext At(ProgramFacts facts, IManagedAbi abi, ulong address)
    {
        var methods = facts.Registrations.BodyMethodsAt(address);
        if (methods.Length == 0) return new(null, null, [], false);
        var signatures = methods.Select(m => abi.Classify(m, out _)).OfType<AbiSignature>().ToArray();
        var method = methods.Length == 1 ? methods[0] : methods.All(m => m.Method == methods[0].Method) ? MethodRef.Open(methods[0].Method) : null;
        var outsideTypeInitializer = methods.All(m => m.Method.Name != ".cctor");
        if (signatures.Length != methods.Length) return new(method, null, [], outsideTypeInitializer);
        var hidden = CommonMethodInfo(abi.MethodInfoPiece(signatures[0]), signatures.Skip(1).Select(s => abi.MethodInfoPiece(s)));
        return new(method, hidden?.Register, signatures, outsideTypeInitializer);
    }
}
