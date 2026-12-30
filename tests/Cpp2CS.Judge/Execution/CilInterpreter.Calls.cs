using Cpp2CS.Model;
using Mono.Cecil;
using Mono.Cecil.Cil;

namespace Cpp2CS.Judge.Execution;

internal readonly record struct CallSite(MethodDef Caller, int Offset);

/// <summary>CIL 侧的一次调用。Within：它写在哪个进入的方法体里；写在被测方法自己的方法体里时为 null。</summary>
internal readonly record struct ExpectedCall(MethodRef Callee, MethodRef? Within);

internal sealed partial class CilInterpreter
{
    /// <summary>最多进入多少层调用。一串只转手调用下一个的方法（派生类的空构造函数沿基类一路调上去）在原生里压成一次调用，层数就是继承的层数。</summary>
    internal const int MaxDepth = 16;
    private const int MaxRetries = 64;
    private readonly HashSet<CallSite> entered = [];
    private readonly HashSet<MethodDef> active = [];
    private readonly Stack<MethodRef> within = [];
    /// <summary>有方法体可以进入、但层数已到上限的调用点：首差落在这里时说明不了恢复错了。</summary>
    private readonly HashSet<CallSite> tooDeep = [];
    private readonly Dictionary<(Instruction Instruction, MethodDef Target), MethodDefinition?> publishedCache = [];
    /// <summary>产物里没有方法体可以进入的调用点。</summary>
    private readonly HashSet<CallSite> unpublished = [];
    /// <summary>执行的是写出时没有用到的实例：只有它展开的被调方，产物里不一定有方法体。</summary>
    public bool OtherInstance { get; set; }
    public int EnteredCount => entered.Count;
    public void ResetCalls()
    {
        entered.Clear();
        active.Clear();
        within.Clear();
        tooDeep.Clear();
        unpublished.Clear();
        publishedCache.Clear();
    }

    // 每次重跑只加入一个未进入过、实际可进入的调用点。嵌套调用点也按定义和偏移去重。
    public bool Retry(CilSide side, NativeSide native, int eventIndex, out bool exhausted)
    {
        exhausted = false;
        if (!side.CallSites.TryGetValue(eventIndex, out var call)) return false;
        var missing = side.Unpublished.GetValueOrDefault(eventIndex);
        var raises = missing is not null && eventIndex < native.Events.Count && native.Events[eventIndex].Text.StartsWith("throw ", StringComparison.Ordinal)
            && native.Unidentified.All(u => u.Event != eventIndex) && Raised(side.World, call.Callee, missing) is not null;
        if (OtherInstance && !raises && missing is not null && Expanded(side.World, native, eventIndex, call.Callee, missing))
            throw new Unsupported($"原生展开了 {call.Callee.Method.Owner.FullName}.{call.Callee.Method.Name}，产物里没有它的方法体可以进入");
        if (!call.Eligible && !raises || entered.Contains(call.Site) && !tooDeep.Contains(call.Site)) return false;
        if (entered.Count == MaxRetries || tooDeep.Contains(call.Site))
        {
            exhausted = true;
            return false;
        }
        return entered.Add(call.Site);
    }

    /// <summary>原生在这里展开了这次调用：被调方登记的机器码在同样的实参上单独执行，头一个事件就是原生在这里的事件。</summary>
    private bool Expanded(World world, NativeSide native, int eventIndex, MethodRef callee, byte[][] arguments)
    {
        if (constructors is null || index.Registered(callee) is not { } code || eventIndex >= native.Events.Count) return false;
        try { return constructors.Alone(world, callee, code, arguments).Events is [{ Text: var first }, ..] && first == native.Events[eventIndex].Text; }
        catch (Exception e) when (e is Unsupported or InvalidDataException) { return false; }
    }

    /// <summary>
    /// 库里专门抛异常的方法：没有发布的方法体，登记的机器码按这一次的实参执行到底（它调用的方法也走进去），只造出一个默认构造的异常就抛出，没有别的事件和写入。
    /// 是时给出抛的哪种异常。IL2CPP 把用到它的地方换成内建之后，由运行时直接抛出同一种异常，两侧是同一件事。
    /// 会返回的方法不算：这一次的实参恰好让它抛出，说明不了写的是哪个方法。
    /// </summary>
    private DefinitionRef? Raised(World world, MethodRef callee, byte[][] arguments)
    {
        if (constructors is null || index.Registered(callee) is not { } code || noReturn?.IsNoReturn(code) != true) return null;
        try
        {
            return constructors.Alone(world, callee, code, arguments, through: true) is { Events: [{ Text: var only }], WriteLog.Count: 0, Result: { } result } && only == result
                && result.StartsWith("throw ", StringComparison.Ordinal) && !result.Contains('@') && Types.CorlibDefinition(result["throw ".Length..]) is not null ? Types.Corlib(result["throw ".Length..]) : null;
        }
        catch (Exception e) when (e is Unsupported or InvalidDataException) { return null; }
    }

    // 只执行本次发布的定义体，在该调用的闭合上下文里解释 VAR/MVAR。不能用另一次恢复的实例体替换输出。
    private MethodDefinition? Published(Instruction instruction, MethodRef callee)
    {
        if (!callee.IsClosed || SharedTypes.IsFullyShared(callee.DeclaringType) || callee.MethodArguments.Any(SharedTypes.IsFullyShared)) return null;
        var key = (instruction, callee.Method);
        if (publishedCache.TryGetValue(key, out var cached)) return cached;
        var reference = (MethodReference)instruction.Operand;
        MethodDefinition? body;
        try { body = reference.Resolve(); }
        catch (AssemblyResolutionException) { body = null; }
        // 约束到值类型的调用直接落到它的实现上，操作数写的是接口的方法。
        if (body is null || !model.Is(body, callee.Method)) body = model.Definition(callee.Method);
        return publishedCache[key] = body is { HasBody: true } && model.IsPublished(body) ? body : null;
    }

    private bool IsStringConstructor(MethodRef method) =>
        method.DeclaringType is DefinitionRef type && type.Definition == Types.String.Definition
        && method.Method is { Name: ".ctor", IsStatic: false };

    private StackValue? AtOrdinaryCall(CilSide side, CallSite site, Instruction instruction, MethodRef target, MethodRef callee, StackValue[] values)
    {
        var code = instruction.OpCode.Code;
        var newobjConstructor = code == Code.Newobj && target.Method is { Name: ".ctor", IsStatic: false } && !IsStringConstructor(target);
        // newobj 字符串生成的是对 String.CreateString 的调用，它和别的调用一样可以进入。
        var created = code == Code.Newobj && target.Method is { Name: "CreateString", IsStatic: false } && target.Method.Owner == Types.String.Definition;
        var eligible = (code == Code.Call || code == Code.Callvirt && !target.Method.IsOverridable || newobjConstructor || created)
            && callee.Method == target.Method && !IsTested(callee) && !active.Contains(callee.Method);
        var body = eligible ? Published(instruction, callee) : null;
        if (body is not null && active.Count >= MaxDepth)
        {
            tooDeep.Add(site);
            return OrdinaryCall(side, (site, true, callee), values);
        }
        var construction = eligible && newobjConstructor ? RuntimeConstruction(callee) : null;
        if (construction is { } machineCode && entered.Contains(site))
        {
            EnterConstruction(side, callee, machineCode, values);
            return null;
        }
        if (eligible && body is null && construction is null)
        {
            unpublished.Add(site);
            if (entered.Contains(site) && Raised(side.World, callee, [.. StructAbi.ArgumentTypes(callee).Zip(values, ToBytes)]) is { } raised) throw new CilThrow(raised);
        }
        if (body is null || !entered.Contains(site)) return OrdinaryCall(side, (site, body is not null || construction is not null, callee), values);
        active.Add(callee.Method);
        within.Push(callee);
        try { return Execute(side, body, callee, values, transparent: true); }
        finally
        {
            within.Pop();
            active.Remove(callee.Method);
        }
    }

    /// <summary>按已进入调用的实际泛型上下文收集静态字段，分别准备输入。</summary>
    public IEnumerable<FieldRef> StaticFields(MethodDefinition definition, MethodRef instance)
    {
        var pending = new Queue<(MethodDefinition Body, MethodRef Method, int Depth)>();
        var seen = new HashSet<MethodRef>();
        pending.Enqueue((definition, instance, 0));
        while (pending.TryDequeue(out var next))
        {
            if (!seen.Add(next.Method)) continue;
            var context = model.InContext(next.Method);
            foreach (var instruction in next.Body.Body.Instructions)
            {
                if (instruction.OpCode.Code is Code.Ldsfld or Code.Stsfld or Code.Ldsflda)
                    yield return context.Field((FieldReference)instruction.Operand);
                if (next.Depth >= MaxDepth || !entered.Contains(new(next.Method.Method, instruction.Offset))
                    || instruction.Operand is not MethodReference called) continue;
                var method = context.Method(called);
                if (instruction.Previous is { OpCode.Code: Code.Constrained, Operand: TypeReference constrained } && method.Method.IsVirtual && context.Type(constrained) is DefinitionRef { Definition.IsValueType: true } direct) method = Slot(direct, method);
                if (instruction.OpCode.Code == Code.Newobj && IsStringConstructor(method))
                {
                    if (StringCreateString(method) is not { } create) continue;
                    method = create;
                }
                if (Published(instruction, method) is { } body) pending.Enqueue((body, method, next.Depth + 1));
            }
        }
    }
}
