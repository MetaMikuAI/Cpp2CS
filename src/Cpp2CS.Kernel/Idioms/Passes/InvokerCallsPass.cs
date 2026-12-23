using Cpp2CS.Facts;
using Cpp2CS.Ir;
using Cpp2CS.Machine.Flow;
using Cpp2CS.Recovery;
using Cpp2CS.Recovery.Calls;

namespace Cpp2CS.Idioms;

/// <summary>
/// MethodInfo.invoker_method 的参数数组拆为独立实参，保留值参数与返回值的存储地址；数组槽的内容由帧内存转发。
/// 完全共享代码只能经 invoker 调用签名含可变大小值的方法：invoker(指针, MethodInfo, 接收者, 参数数组, 返回存储)。
/// MethodInfo 可以是元数据实体，也可以是分派查找的结果；后者的指针取 virtualMethodPointer，是一次 callvirt。
/// </summary>
internal static class InvokerCallsPass
{
    internal static bool InvokerCalls(this IdiomState state) => Run(state.function, state.defs, state.self, state.owner.abi, state.facts.RuntimeLayout, IsConstrainedCall(state.owner), Unnamed(state.owner), state.Reject,
        (receiver, slot) => state.ReceiverTypes()?.Value(receiver) is { } type ? DispatchResolution.VirtualSlot(type, slot, state.owner.Shapes.Types) : null);

    private static Func<Call, bool> IsConstrainedCall(IdiomRewriter owner) => call => owner.HelperOf(call)?.Kind == HelperKind.ConstrainedCall;

    /// <summary>
    /// 直接调用的目标没有名字：既不是登记的托管方法，也没有认出是哪个运行时 helper（目录里只记下地址的 Unknown 不是名字），也不是导入函数的跳转桩。
    /// 有名字时为 null，否则给出目标在 helper 目录里有没有记录。
    /// </summary>
    private static Func<Call, bool?> Unnamed(IdiomRewriter owner) => call => call is { Kind: CallKind.Direct or CallKind.Tail, Target: Const target }
        && owner.HelperOf(call) is var helper && helper is null or { Kind: HelperKind.Unknown } && !owner.facts.EntriesAt(target.Value).Any(e => e.Method is not null)
        && owner.facts.AdjustorTargets.At(target.Value) is null && owner.facts.Unregistered.At(target.Value) is null
        && owner.facts.Code.RegionOf(target.Value) != CodeRegion.Plt ? helper is not null : null;

    private static bool Run(MachineFunction function, IdiomRewriter.Defs defs, MethodRef? self, IManagedAbi abi, RuntimeStructLayout layout, Func<Call, bool> isConstrained, Func<Call, bool?> unnamed,
        Action<string, ulong, string>? reject, Func<Expr, int, MethodRef?> virtualSlot)
    {
        Dictionary<Variable, Call>? lookups = null;
        foreach (var block in function.Blocks)
            for (var i = 0; i < block.Statements.Count; i++)
            {
                if (block.Statements[i] is not Call { Op: null } call) continue;
                Expr? Actual(int ordinal) => call.Integer(ordinal, abi.Convention);
                Expr? Input(int ordinal) => Actual(ordinal) is { } input ? defs.Expand(input) : null;
                Call? replacement = null;
                // 约束类型在生成代码时已确定：直接调用实现方法，MethodInfo 位上是约束解析项（目标没有登记，由这一项指名）。
                if (unnamed(call) is { } listed && Constrained(call, defs, self, abi, listed) is { } constrainedDirect)
                {
                    block.Statements[i] = call with { Op = new(OpKind.CallConstrained, constrainedDirect) };
                    return true;
                }
                if (call.Kind == CallKind.Direct)
                {
                    // il2cpp_codegen_runtime_constrained_call(klass, 约束项, boxBuffer, objBuffer, args, ret)；boxBuffer 只服务于运行时的装箱路径。
                    if (!isConstrained(call) || Input(1) is not Symbol { Kind: SymbolKind.Constrained, Value: ValueTuple<TypeRef, MethodRef> constrained }
                        || Input(0) is not Symbol { Kind: SymbolKind.Class, Value: TypeRef klass } || !klass.Equals(constrained.Item1)
                        || Actual(3) is not { } location || Actual(4) is not { } slots || Actual(5) is not { } buffer) continue;
                    var signature = abi.ConstrainedInvoker(self is not null ? (TypeRef)GenericContext.Instantiate(constrained.Item1, self)! : constrained.Item1,
                        self is not null ? (MethodRef)GenericContext.Instantiate(constrained.Item2, self)! : constrained.Item2);
                    if (Unsized(signature))
                    {
                        reject?.Invoke("invoker.signature", call.Address, "按址实参的大小未知");
                        continue;
                    }
                    replacement = Unpacked(call, new(OpKind.InvokeConstrainedGeneric, constrained), constrained.Item2, location, slots, buffer, abi);
                }
                else if (call.Kind == CallKind.Indirect && defs.Expand(call.Target) is Load { Width: 64 } target
                    && SplitPass.Split(target.Address) is (var info, var invokerOffset)
                    && invokerOffset == (ulong)layout.MethodInvoker
                    && Input(1) == info && Input(2) is { } receiver && Actual(3) is { } arguments && Actual(4) is { } output)
                {
                    MethodRef? method;
                    var dispatched = false;
                    if (info is Symbol { Kind: SymbolKind.Method, Value: MethodRef direct })
                    {
                        if (Input(0) != new Load(info, 64)) continue;
                        method = direct;
                    }
                    else
                    {
                        if (Input(0) != new Load(Offset(info, layout.MethodVirtualPointer), 64)) continue;
                        lookups ??= function.Blocks.SelectMany(b => b.Statements).OfType<Call>()
                            .Where(c => c.Op?.Kind is OpKind.InterfaceInvokeData or OpKind.ResolveGenericVirtual && c.Defines.Length > 0 && c.Defines[0] is not null)
                            .ToDictionary(c => c.Defines[0]);
                        method = Dispatched(info, receiver, defs, lookups, layout, virtualSlot);
                        dispatched = true;
                        if (method is null) continue;
                    }
                    if (Unsized(abi.Invoker(self is not null ? (MethodRef)GenericContext.Instantiate(method, self)! : method)))
                    {
                        reject?.Invoke("invoker.signature", call.Address, "按址实参的大小未知");
                        continue;
                    }
                    replacement = Unpacked(call, new(dispatched ? OpKind.InvokeVirtualGeneric : OpKind.InvokeGeneric, method), method, Actual(2)!, arguments, output, abi);
                }
                if (replacement is null) continue;
                var statements = new List<Stmt> { replacement };
                // invoker 自身返回 void，原保守 clobber 不能冒充目标方法的返回寄存器。
                statements.AddRange(call.Defines.OfType<Variable>().Select(v => new Define(call.Address, v, new Unknown("invoker 未定义返回寄存器", v.Width, UnknownKind.Clobbered))));
                block.Statements.RemoveAt(i);
                block.Statements.InsertRange(i, statements);
                return true;
            }
        return false;
    }

    /// <summary>
    /// 某个实参是约束解析项，且该方法签名的 MethodInfo 正落在这个实参的寄存器上：调用的就是这一项指名的方法。
    /// 接收者的位置传的是类型时，目标是在运行时分派受约束调用的包装函数，后面还跟着它自己的参数；签名要读的寄存器刚被别的调用破坏时，它们也不是这次的实参。
    /// listed 指目标在运行时函数目录里有记录、只是没认出是哪个：它更可能真是一个运行时函数，要求接收者是约束类型的地址，
    /// 签名要读的实参寄存器在调用处都有值；否则这一项只是留在寄存器里，不说明目标。
    /// </summary>
    private static (TypeRef, MethodRef)? Constrained(Call call, IdiomRewriter.Defs defs, MethodRef? self, IManagedAbi abi, bool listed)
    {
        foreach (var source in call.Sources)
        {
            Expr? Passed(Storage register) => call.ArgumentIndex(register) is >= 0 and var at ? defs.Expand(call.Arguments[at]) : null;
            if (Passed(source) is not Symbol { Kind: SymbolKind.Constrained, Value: ValueTuple<TypeRef, MethodRef> constrained }) continue;
            var constraint = self is not null ? (TypeRef)GenericContext.Instantiate(constrained.Item1, self)! : constrained.Item1;
            if (abi.ConstrainedMachine(constraint, self is not null ? (MethodRef)GenericContext.Instantiate(constrained.Item2, self)! : constrained.Item2) is not { MethodInfo: { } info } signature
                || info.Register != source || Unsized(signature)) continue;
            var registers = signature.Arguments.SelectMany(a => a.Pieces).Select(p => p.Register).Where(r => r.Bank is Bank.Gpr or Bank.Vec).ToArray();
            var address = signature.Arguments.FirstOrDefault(a => a.Index == -1) is { Pieces: [var receiver] } ? Passed(receiver.Register) : null;
            if (address is Symbol { Kind: SymbolKind.Class } || registers.Append(source).Any(call.Residual.Contains)) continue;
            if (!listed || registers.All(r => Passed(r) is not (null or Unknown)) && address is not null && Addresses(address, constraint, self, abi)) return constrained;
        }
        return null;
    }

    /// <summary>值是约束类型的地址：帧内的存储、静态存储、对象或结构体里的字段，或类型恰为它的 ref 形参。读出的指针可能是对象引用，不算。</summary>
    private static bool Addresses(Expr value, TypeRef constraint, MethodRef? self, IManagedAbi abi)
    {
        if (value is FrameAddress or Symbol { Kind: SymbolKind.StaticFields } or Binary { Op: BinOp.Add, Right: Const { Value: not 0 } }) return true;
        var register = value switch { Use { Variable: { Version: 0, Storage: var entry } } => entry, Entry { Storage: var entry } => entry, _ => (Storage?)null };
        return register is { } parameter && self is not null && abi.Machine(self, out _) is { } signature
            && signature.Arguments.Any(a => a.Pieces is [var piece] && piece.Register == parameter && a.Type is ByRefRef { Element: var element } && element.Equals(constraint));
    }

    private static bool Unsized(MachineSignature signature) => signature.Indirections.Any(a => a.Size <= 0 && !SharedTypes.IsVariableSized(a.Type is ByRefRef byRef ? byRef.Element : a.Type));

    /// <summary>参数数组拆成逐槽读取；结果写入返回存储，方法实体占 MethodInfo 的位置。</summary>
    private static Call Unpacked(Call call, RuntimeOp op, MethodRef method, Expr receiver, Expr arguments, Expr output, IManagedAbi abi)
    {
        var entity = new Symbol(SymbolKind.Method, method);
        var inputs = new List<Expr>();
        if (!method.Method.IsStatic) inputs.Add(receiver);
        for (var parameter = 0; parameter < method.Method.Parameters.Count; parameter++)
            inputs.Add(new Load(Offset(arguments, parameter * 8), 64));
        inputs.Add(entity);
        if (!ManagedTypes.IsVoid(method.Method.ReturnType)) inputs.Add(output);
        var invoker = abi.Invoker(method);
        return call with
        {
            Op = op,
            Target = entity,
            Arguments = inputs.ToArray(),
            Sources = [.. invoker.Arguments.Select(a => a.Pieces[0].Register), .. invoker.MethodInfo is { } info ? [info.Register] : Array.Empty<Storage>(), .. invoker.Return is { } returned ? [returned.Pieces[0].Register] : Array.Empty<Storage>()],
            Results = [],
            Defines = [],
            StackPointer = null,
        };
    }

    /// <summary>
    /// 分派查找得到的方法：接口槽 VirtualInvokeData.method，接收者类的虚表槽（按接收者的静态类型解析），或泛型虚方法的解析结果
    /// （其声明槽来自接口查找或接收者类的虚表）。
    /// 查找的对象必须就是接收者：invoker 不重新分派，接收者换了对象就不是这次查找的方法。
    /// </summary>
    private static MethodRef? Dispatched(Expr info, Expr receiver, IdiomRewriter.Defs defs, Dictionary<Variable, Call> lookups, RuntimeStructLayout layout, Func<Expr, int, MethodRef?> virtualSlot)
    {
        Call? InterfaceLookup(Expr slot) => slot is Load { Width: 64 } load && SplitPass.Split(load.Address) is (Use data, var methodOffset) && methodOffset == (ulong)layout.VirtualInvokeDataMethod
            && lookups.TryGetValue(data.Variable, out var lookup) && lookup.Op!.Kind == OpKind.InterfaceInvokeData && defs.Expand(lookup.Arguments[0]) == receiver ? lookup : null;
        if (InterfaceLookup(info) is { Op.Operand: ValueTuple<object?, int> { Item1: DefinitionRef owner } operand })
            return DispatchResolution.Slot(owner, operand.Item2, interfaceOnly: true);
        // 虚表就是接收者的类里的那一张，槽里取的是 method。
        if (info is Load { Width: 64 } slotted && SplitPass.Split(slotted.Address) is (Load { Width: 64, Address: var dispatched }, var at) && dispatched == receiver
            && at >= (ulong)(layout.ClassVtable + layout.VirtualInvokeDataMethod) && (at - (ulong)(layout.ClassVtable + layout.VirtualInvokeDataMethod)) % (ulong)layout.VirtualInvokeDataSize == 0)
            return virtualSlot(receiver, (int)((at - (ulong)(layout.ClassVtable + layout.VirtualInvokeDataMethod)) / (ulong)layout.VirtualInvokeDataSize));
        if (info is not Use resolved || !lookups.TryGetValue(resolved.Variable, out var generic)
            || generic.Op is not { Kind: OpKind.ResolveGenericVirtual, Operand: MethodRef method }) return null;
        var declared = defs.Expand(generic.Arguments[0]);
        var fromVtable = declared is Load { Width: 64 } entry && SplitPass.Split(entry.Address) is (Load { Width: 64, Address: var klassOwner }, _) && klassOwner == receiver;
        return fromVtable || InterfaceLookup(declared) is not null ? method : null;
    }

    private static Expr Offset(Expr value, int offset) => offset == 0 ? value : Fold.Simplify(new Binary(BinOp.Add, value, Expr.C((ulong)offset, 64), 64));
}
