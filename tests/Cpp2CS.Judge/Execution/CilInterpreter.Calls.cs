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
    public int EnteredCount => entered.Count;
    public void ResetCalls()
    {
        entered.Clear();
        active.Clear();
        within.Clear();
        tooDeep.Clear();
        publishedCache.Clear();
    }

    // 每次重跑只加入一个未进入过、实际可进入的调用点。嵌套调用点也按定义和偏移去重。
    public bool Retry(CilSide side, int eventIndex, out bool exhausted)
    {
        exhausted = false;
        if (!side.CallSites.TryGetValue(eventIndex, out var call) || !call.Eligible || entered.Contains(call.Site) && !tooDeep.Contains(call.Site)) return false;
        if (entered.Count == MaxRetries || tooDeep.Contains(call.Site))
        {
            exhausted = true;
            return false;
        }
        return entered.Add(call.Site);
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
        return publishedCache[key] = body is { HasBody: true } && model.IsPublished(body) ? body : null;
    }

    private bool IsStringConstructor(MethodRef method) =>
        method.DeclaringType is DefinitionRef type && type.Definition == Types.String.Definition
        && method.Method is { Name: ".ctor", IsStatic: false };

    private StackValue? AtOrdinaryCall(CilSide side, CallSite site, Instruction instruction, MethodRef target, MethodRef callee, StackValue[] values)
    {
        var code = instruction.OpCode.Code;
        var newobjConstructor = code == Code.Newobj && target.Method is { Name: ".ctor", IsStatic: false } && !IsStringConstructor(target);
        var eligible = (code == Code.Call || code == Code.Callvirt && !target.Method.IsOverridable || newobjConstructor)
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
                if (instruction.OpCode.Code == Code.Newobj && IsStringConstructor(method)) continue;
                if (Published(instruction, method) is { } body) pending.Enqueue((body, method, next.Depth + 1));
            }
        }
    }
}
