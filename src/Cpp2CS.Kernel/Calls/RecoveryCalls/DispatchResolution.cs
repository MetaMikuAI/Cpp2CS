using Cpp2CS.Facts;
using Cpp2CS.Ir;
using Cpp2CS.Machine.Flow;
using Cpp2CS.Recovery.Typing;
using Cpp2CS.Recovery.Values;

namespace Cpp2CS.Recovery.Calls;

/// <summary>
/// 分派解析：虚调用按接收者的静态类型与虚表槽号确定声明方法，接口调用按接口与槽号，委托调用取 Invoke。
/// 经确定的 MethodInfo 取出的方法指针不是分派，而是直接进入该方法体（共享代码里的 base 调用就是这种形态）。
/// 解析结果记在调用上（<see cref="Call.Resolved"/>、<see cref="Call.ExactEntry"/>），之后的内存效果与下降按该方法的机器签名进行。
/// 内存提升前后均可查询；新增目标后由调用方按新签名重做内存提升。
/// </summary>
internal static class DispatchResolution
{
    /// <summary>解析出的目标；Exact 表示直接进入该方法体，否则按接收者的实际类型分派。</summary>
    public readonly record struct Target(MethodRef Method, bool Exact)
    {
        public Call Apply(Call call) => call with { Resolved = Method, ExactEntry = Exact };
    }

    public static int Run(MachineFunction function, ValueModel values, TypeOracle oracle)
    {
        var targets = Find(function, values, oracle);
        foreach (var block in function.Blocks)
            for (var i = 0; i < block.Statements.Count; i++)
                if (block.Statements[i] is Call call && targets.TryGetValue(call.Site, out var target))
                    block.Statements[i] = target.Apply(call);
        return targets.Count;
    }

    /// <summary>只读发现调用目标；事实与图改写分开，供内存与分派共同求解。</summary>
    public static IReadOnlyDictionary<CallSite, Target> Find(MachineFunction function, ValueModel values, TypeOracle oracle)
    {
        var targets = new Dictionary<CallSite, Target>();
        foreach (var call in function.Blocks.SelectMany(b => b.Statements).OfType<Call>().Where(c => c.Resolved is null))
        {
            var pointer = call.Op is null && call.Kind is CallKind.Indirect or CallKind.TailIndirect || call.Op is { Kind: OpKind.CallMethodPointer };
            if (pointer && MethodPointer(call, values, oracle) is { } entry)
            {
                targets.Add(call.Site, new(entry, Exact: true));
                continue;
            }
            MethodRef? method = call.Op switch
            {
                null when pointer => SplitDispatch(call, values, oracle),
                { Kind: OpKind.CallDelegate, Operand: MethodRef invoke } => invoke,
                { Kind: OpKind.CallInterface, Operand: ValueTuple<object?, int> { Item1: DefinitionRef itf } pair } => Slot(itf, pair.Item2, interfaceOnly: true),
                { Kind: OpKind.CallVirtual, Operand: int slot } => Dispatched(call, values, oracle, receiver => Receives(receiver, oracle.TypeOf(receiver)) is { } type ? VirtualSlot(type, slot, oracle.Types, oracle.Substitute) : null),
                _ => null,
            };
            if (method is not null) targets.Add(call.Site, new(method, Exact: false));
        }
        return targets;
    }

    /// <summary>
    /// 经对象头分派的接收者是对象：还没有别的证据的字先被当成整数，那不是它的类型，等别的调用定下来再看。装箱得到的对象按值类型的虚表分派。
    /// </summary>
    private static TypeRef? Receives(Sym receiver, TypeRef? type) => type is DefinitionRef { Definition.IsValueType: true }
        && SymTable.Resolve(receiver) is not ResultSym { Site.Op.Kind: OpKind.Box } ? null : type;

    /// <summary>
    /// 符号求值已确定 MethodInfo 时，它的 methodPointer 指向该方法。virtualMethodPointer 供经对象头的分派使用：
    /// 静态方法与引用类型的方法没有接收者转换，它与 methodPointer 是同一入口；值类型的实例方法可能是跳过对象头的转接函数，不认。
    /// 实参里另有同一定义的其他实例时，共享代码按那个实例执行，也不认。
    /// </summary>
    private static MethodRef? MethodPointer(Call call, ValueModel values, TypeOracle oracle)
    {
        var operands = values.Operands(call);
        var method = SymTable.Resolve(operands[0]) switch
        {
            EntitySym { Symbol: { Kind: SymbolKind.Method, Value: MethodRef direct } } => direct,
            ReadSym { Width: 64, Address: EntitySym { Symbol: { Kind: SymbolKind.Method, Value: MethodRef direct } } } => direct,
            ReadSym { Width: 64 } read when oracle.Decompose(read.Address) is (EntitySym { Symbol: { Kind: SymbolKind.Method, Value: MethodRef named } }, var offset, null, _)
                && offset == oracle.Layout.MethodVirtualPointer && (named.Method.IsStatic || ManagedTypes.IsReferenceType(named.DeclaringType)) => named,
            _ => null,
        };
        return method is not null && operands.Skip(1).Any(o => SymTable.Resolve(o) is EntitySym { Symbol: { Kind: SymbolKind.Method, Value: MethodRef passed } }
            && passed.Method == method.Method && passed != method) ? null : method;
    }

    /// <summary>
    /// L2 按模板识别虚调用和接口调用时目标还是合流值；路径拆分之后目标成为单一读取，这里按同样的形态解析：
    /// 接口查找结果的方法指针，泛型虚方法解析结果的虚方法指针，或接收者类指针上虚表槽的方法指针。
    /// </summary>
    private static MethodRef? SplitDispatch(Call call, ValueModel values, TypeOracle oracle)
    {
        if (SymTable.Resolve(values.Operands(call)[0]) is not ReadSym { Width: 64 } target) return null;
        if (SymTable.Resolve(target.Address) is ResultSym { Site: Call { Op: { Kind: OpKind.InterfaceInvokeData, Operand: ValueTuple<object?, int> { Item1: DefinitionRef itf } lookup } } })
            return Slot(itf, lookup.Item2, interfaceOnly: true);
        if (oracle.Decompose(target.Address) is (ResultSym { Site: Call { Op: { Kind: OpKind.ResolveGenericVirtual, Operand: MethodRef generic } } }, var methodPointerOffset, null, _) && methodPointerOffset == oracle.Layout.MethodVirtualPointer)
            return generic;
        return oracle.Decompose(target.Address) is (_, var offset, null, _) && offset >= oracle.Layout.ClassVtable
            && (offset - oracle.Layout.ClassVtable) % oracle.Layout.VirtualInvokeDataSize == 0
            ? Dispatched(call, values, oracle, receiver => oracle.VirtualMethod(target, receiver)) : null;
    }

    /// <summary>按接收者解析的方法。接收者在哪个位置由方法自己的签名定：结果缓冲区占去第一个整数实参时在第二个，两者对得上才是它。</summary>
    private static MethodRef? Dispatched(Call call, ValueModel values, TypeOracle oracle, Func<Sym, MethodRef?> resolve)
    {
        foreach (var register in oracle.Convention.ReceiverPositions)
            if (Array.IndexOf(call.Sources, register) is >= 0 and var position && resolve(values.Operands(call)[1 + position]) is { } method
                && (oracle.Abi.Machine(method, out _)?.This is not { } self || self.Pieces[0].Register == register)) return method;
        return null;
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

    /// <summary>
    /// 分派只看虚表槽，写哪一层的声明都进入同一个重写。最近的重写是受保护的、调用方又不在它的派生类里时，沿基类取同一个槽上能访问的声明；没有时不变。
    /// </summary>
    internal static MethodRef Reachable(ManagedTypes types, TypeDef caller, MethodRef method, TypeRef receiver)
    {
        for (MethodRef? found = method; found is not null; found = found.DeclaringType is DefinitionRef { Definition: var owner } type
            && owner.BaseType?.Substitute(type.Arguments, []) is DefinitionRef parent ? Slot(parent, method.Method.Slot, interfaceOnly: false) : null)
            if (ManagedAccess.Method(types, caller, found, receiver)) return found;
        return method;
    }

    /// <summary>类型（沿基类链）中占据虚表槽 slot 的虚方法，类型实参代入声明类型。</summary>
    internal static MethodRef? Slot(DefinitionRef type, int slot, bool interfaceOnly)
    {
        for (TypeRef? current = type; current is DefinitionRef d; current = interfaceOnly ? null : d.Definition.BaseType?.Substitute(d.Arguments, []))
            if (d.Definition.Methods.FirstOrDefault(m => m.IsVirtual && m.Slot == slot && m.GenericParameters.Count == 0) is { } method)
                return new MethodRef(method, d.Arguments, []);
        return null;
    }
}
