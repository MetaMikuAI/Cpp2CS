namespace Cpp2CS.Judge.Execution;

internal enum ContractIntrinsic
{
    None, RunClassConstructor, StringLength, UnsafeAs, CompareExchangeReference,
    SingleToInt32Bits, DoubleToInt64Bits, Int32BitsToSingle, Int64BitsToDouble,
    AbsSingle, Abs, Sqrt, Floor, Ceiling, Truncate, Round,
}

/// <summary>两侧只共享契约的适用范围，计算分别由 CIL 解释器和原生机器码完成。</summary>
internal static class ContractIntrinsics
{
    public static ContractIntrinsic Classify(MethodRef callee, ManagedTypes types) => callee.Method switch
    {
        { Owner.FullName: "System.Runtime.CompilerServices.RuntimeHelpers", Name: "RunClassConstructor" } => ContractIntrinsic.RunClassConstructor,
        { Owner.FullName: "System.String", IsStatic: false, Name: "get_Length", Parameters.Count: 0 } => ContractIntrinsic.StringLength,
        { Owner.FullName: "System.Runtime.CompilerServices.Unsafe", IsStatic: true, Name: "As", Parameters.Count: 1 } => ContractIntrinsic.UnsafeAs,
        { Owner.FullName: "System.Threading.Interlocked", IsStatic: true, Name: "CompareExchange", GenericParameters.Count: 1, Parameters.Count: 3 }
            when callee.MethodArguments is [var type] && types.Kind(type) == TypeKind.Reference => ContractIntrinsic.CompareExchangeReference,
        { Owner.FullName: "System.BitConverter", IsStatic: true, Parameters.Count: 1 } conversion => conversion.Name switch
        {
            "SingleToInt32Bits" => ContractIntrinsic.SingleToInt32Bits,
            "DoubleToInt64Bits" => ContractIntrinsic.DoubleToInt64Bits,
            "Int32BitsToSingle" => ContractIntrinsic.Int32BitsToSingle,
            "Int64BitsToDouble" => ContractIntrinsic.Int64BitsToDouble,
            _ => ContractIntrinsic.None,
        },
        { Owner.FullName: "System.Math", IsStatic: true, Parameters: [var parameter] } math =>
            (math.Name, ManagedTypes.PrimitiveName(parameter.Type)) switch
            {
                ("Abs", "Single") => ContractIntrinsic.AbsSingle,
                ("Abs", "Double") => ContractIntrinsic.Abs,
                ("Sqrt", "Double") => ContractIntrinsic.Sqrt,
                ("Floor", "Double") => ContractIntrinsic.Floor,
                ("Ceiling", "Double") => ContractIntrinsic.Ceiling,
                ("Truncate", "Double") => ContractIntrinsic.Truncate,
                ("Round", "Double") => ContractIntrinsic.Round,
                _ => ContractIntrinsic.None,
            },
        _ => ContractIntrinsic.None,
    };

    // 折叠入口不能仅凭其中一个候选就取消普通调用事件。
    public static bool CanEnter(IReadOnlyList<MethodRef> methods, MethodDef tested, ManagedTypes types)
    {
        if (methods.Count == 0) return false;
        for (var i = 0; i < methods.Count; i++)
            if (methods[i].Method == tested || Classify(methods[i], types) == ContractIntrinsic.None)
                return false;
        return true;
    }
}
