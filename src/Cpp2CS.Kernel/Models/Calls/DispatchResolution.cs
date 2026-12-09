using Cpp2CS.Facts;
using Cpp2CS.Ir;
using Cpp2CS.Machine.Flow;
using Cpp2CS.Kernel.Models.Typing;
using Cpp2CS.Kernel.Models.Values;

namespace Cpp2CS.Kernel.Models.Calls;

/// <summary>
/// 分派解析：虚调用按接收者的静态类型与虚表槽号确定声明方法，接口调用按接口与槽号，委托调用取 Invoke。
/// 解析结果记在调用上（<see cref="Call.Resolved"/>），之后的内存效果与下降按该方法的机器签名进行。
/// 内存提升前后均可查询；新增目标后由调用方按新签名重做内存提升。
/// </summary>
internal static class DispatchResolution
{
    /// <summary>只读发现调用目标；事实与图改写分开，供内存与分派共同求解。</summary>
    public static IReadOnlyDictionary<CallSite, MethodRef> Find(MachineFunction function, ValueModel values, TypeOracle oracle)
    {
        var targets = new Dictionary<CallSite, MethodRef>();
        foreach (var call in function.Blocks.SelectMany(b => b.Statements).OfType<Call>())
        {
            MethodRef? observed = call.Op switch
            {
                null when call.Kind is CallKind.Indirect or CallKind.TailIndirect && values.Operands(call) is [var pointer, ..]
                    => MethodPointer(pointer) ?? SplitDispatch(call, pointer, oracle),
                { Kind: OpKind.CallMethodPointer } when values.Operands(call) is [var pointer, ..] => MethodPointer(pointer),
                { Kind: OpKind.CallVirtual, Operand: int slot } when oracle.DispatchReceiver(call) is { } receiver => VirtualSlot(oracle.TypeOf(receiver), slot, oracle.Types, oracle.Substitute),
                _ => null,
            };
            if ((observed ?? DeclaredTarget(call)) is { } method) targets.Add(call.Site, method);
        }
        return targets;
    }

    /// <summary>普通托管调用在分派操作上携带的声明。接口槽给出接口方法；直接入口的注册实例和 invoker 的专用签名由各自的 ABI 解析。</summary>
    internal static MethodRef? DeclaredTarget(Call call) => call.Op switch
    {
        { Kind: OpKind.CallInterface, Operand: ValueTuple<object?, int> { Item1: DefinitionRef { Definition.IsInterface: true } itf } pair }
            => Slot(itf, pair.Item2, interfaceOnly: true),
        { Kind: OpKind.CallDelegate or OpKind.CallGenericVirtual or OpKind.CallMethodPointer, Operand: MethodRef method } => method,
        _ => null,
    };

    /// <summary>同一调用点的签名见证须同时满足已有绑定与分派声明，含当前原生入口赋予泛型参数的布局。</summary>
    internal static MethodRef? ConflictingTarget(MethodRef observed, MethodRef? established, MethodRef? declared)
    {
        if (established is not null && !NativeBindings.MethodInstances.Equals(established, observed)) return established;
        return declared is not null && !NativeBindings.MethodInstances.Equals(declared, observed) ? declared : null;
    }

    /// <summary>符号求值已确定 MethodInfo 时，偏移零的 methodPointer 读取指向该方法。</summary>
    private static MethodRef? MethodPointer(Sym value) => SymTable.Resolve(value) switch
    {
        EntitySym { Symbol: { Kind: SymbolKind.MethodPointer, Value: MethodRef method } } => method,
        ReadSym { Width: 64, Order: MemoryOrder.None, Address: EntitySym { Symbol: { Kind: SymbolKind.Method, Value: MethodRef method } } } => method,
        _ => null,
    };

    /// <summary>
    /// L2 按模板识别虚调用和接口调用时目标还是合流值；路径拆分之后目标成为单一读取，这里按同样的形态解析：
    /// 接口查找结果的方法指针，泛型虚方法解析结果的虚方法指针，或接收者类指针上虚表槽的方法指针。
    /// </summary>
    private static MethodRef? SplitDispatch(Call call, Sym pointer, TypeOracle oracle)
    {
        if (SymTable.Resolve(pointer) is not ReadSym { Width: 64 } target) return null;
        var row = DispatchLookupSource.FromField(target, VtableField.MethodPointer, oracle);
        if (row?.Site.Op is { Kind: OpKind.ResolveGenericVirtual, Operand: MethodRef generic }) return generic;
        if (oracle.DispatchReceiver(call) is not { } receiver || oracle.VirtualMethod(target, receiver, VtableField.MethodPointer) is not { } method) return null;
        return row is null || oracle.InterfaceMethodInfo(call, method, row) ? method : null;
    }

    /// <summary>类型（沿基类链）中占据虚表槽 slot 的虚方法，类型实参代入声明类型。</summary>
    internal static MethodRef? VirtualSlot(TypeRef? type, int slot, ManagedTypes types, Func<TypeRef, TypeRef>? substitute = null)
    {
        if (type is GenericParameterRef { IsReference: true } parameter)
            type = parameter.ReferenceBase is { } constraint ? substitute?.Invoke(constraint) ?? constraint : types.Object;
        if (type is ArrayRef) type = types.CorlibDefinition("System.Array") is { } array ? new DefinitionRef(array, []) : null;
        // 接口自身的槽号只供 interface offset 分派；对象虚表上的槽属于 Object。
        if (type is DefinitionRef { Definition.IsInterface: true }) type = types.Object;
        return type is DefinitionRef owner ? Slot(owner, slot, interfaceOnly: false) : null;
    }

    /// <summary>类型（沿基类链）中占据虚表槽 slot 的虚方法，类型实参代入声明类型。</summary>
    internal static MethodRef? Slot(DefinitionRef type, int slot, bool interfaceOnly, IReadOnlyList<TypeRef>? methodArguments = null)
    {
        if (slot is < 0 or >= ushort.MaxValue) return null;
        methodArguments ??= [];
        for (TypeRef? current = type; current is DefinitionRef d; current = interfaceOnly ? null : d.Definition.BaseType?.Substitute(d.Arguments, []))
        {
            MethodDef? declared = null;
            foreach (var method in d.Definition.Methods)
            {
                if (!method.IsVirtual || method.Slot != slot) continue;
                // 同一声明层的槽必须唯一。泛型虚方法还需要调用点给出方法实参。
                if (declared is not null) return null;
                declared = method;
            }
            if (declared is not null) return declared.GenericParameters.Count == methodArguments.Count ? new MethodRef(declared, d.Arguments, methodArguments) : null;
        }
        return null;
    }
}
