namespace Cpp2CS.Judge.Execution;

internal enum ContractIntrinsic
{
    None, RunClassConstructor, StringLength, UnsafeMember, CompareExchangeReference,
    ReferenceOrContainsReferences, SingleToInt32Bits, DoubleToInt64Bits, Int32BitsToSingle, Int64BitsToDouble,
    AbsSingle, Abs, Sqrt, Floor, Ceiling, Truncate, Round,
    ReferenceValue, ReferenceCreate, ArrayData, StringData, SpanData,
}

/// <summary>两侧只共享契约的适用范围，计算分别由 CIL 解释器和原生机器码完成。</summary>
internal static class ContractIntrinsics
{
    public static ContractIntrinsic Classify(MethodRef callee, ManagedTypes types) => callee.Method switch
    {
        { Owner.FullName: "System.Runtime.CompilerServices.RuntimeHelpers", Name: "RunClassConstructor" } => ContractIntrinsic.RunClassConstructor,
        // 随类型实参在编译期确定：原生代码里没有这次调用。
        { Owner.FullName: "System.Runtime.CompilerServices.RuntimeHelpers", IsStatic: true, Name: "IsReferenceOrContainsReferences", GenericParameters.Count: 1, Parameters.Count: 0 }
            => ContractIntrinsic.ReferenceOrContainsReferences,
        { Owner.FullName: "System.String", IsStatic: false, Name: "get_Length", Parameters.Count: 0 } => ContractIntrinsic.StringLength,
        { Owner.FullName: "System.Runtime.CompilerServices.Unsafe" } member when UnsafeMembers.Known(member) => ContractIntrinsic.UnsafeMember,
        // 首元素的引用。接收者为空时抛空引用，数组没有元素时仍给出它后面的地址。
        { Owner.FullName: "System.Array", IsStatic: false, Name: "GetRawSzArrayData", Parameters.Count: 0 } => ContractIntrinsic.ArrayData,
        { Owner.FullName: "System.String", IsStatic: false, Name: "GetRawStringData", Parameters.Count: 0 } => ContractIntrinsic.StringData,
        { Owner.FullName: "System.Runtime.InteropServices.MemoryMarshal", IsStatic: true, Name: "GetReference", Parameters: [{ Type: DefinitionRef { Definition: { Namespace: "System", Name: "Span`1" or "ReadOnlySpan`1" or "Span" or "ReadOnlySpan" } span } }] }
            when SpanPointer(span) is not null => ContractIntrinsic.SpanData,
        { Owner.FullName: "System.Threading.Interlocked", IsStatic: true, Name: "CompareExchange", GenericParameters.Count: 1, Parameters.Count: 3 }
            when callee.MethodArguments is [var type] && types.Kind(type) == TypeKind.Reference => ContractIntrinsic.CompareExchangeReference,
        // 编译器内建：库里的方法体只抛 NotSupportedException，编译时直接换成取出里面的引用。
        { Owner: { Namespace: "System", Name: "ByReference`1" or "ByReference" }, IsStatic: false, Name: "get_Value", Parameters.Count: 0 } => ContractIntrinsic.ReferenceValue,
        { Owner: { Namespace: "System", Name: "ByReference`1" or "ByReference" }, IsStatic: false, Name: ".ctor", Parameters: [{ Type: ByRefRef }] } => ContractIntrinsic.ReferenceCreate,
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

    /// <summary>Span 里放首元素引用的字段。另有一套实现用对象加偏移表示，没有这个字段，它的方法照普通调用处理。</summary>
    public static FieldDef? SpanPointer(TypeDef span) => span.Fields.FirstOrDefault(f => f is { IsStatic: false, Name: "_pointer" });

    /// <summary>
    /// 实现体只做数值计算、走到它不说明调用了哪个方法：Math 上按契约计算的函数，以及取整用到的 ModF（把小数部分与整数部分分开，写进调用方给的位置）。
    /// </summary>
    public static bool ComputesOnly(IReadOnlyList<MethodDef> implemented, ManagedTypes types) => implemented.Count > 0
        && implemented.All(m => m.Owner.FullName == "System.Math" && (m.Name == "ModF" || Classify(MethodRef.Open(m), types) != ContractIntrinsic.None));

    /// <summary>折叠在一起的既有按契约计算的内建，又有普通方法：只看地址不知道调用的是哪一个。</summary>
    public static bool Mixed(IReadOnlyList<MethodRef> methods, ManagedTypes types) => methods.Count > 1
        && methods.Any(m => Classify(m, types) != ContractIntrinsic.None) && methods.Any(m => Classify(m, types) == ContractIntrinsic.None);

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
