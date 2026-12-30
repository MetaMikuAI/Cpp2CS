using System.Reflection;
using Cpp2CS.Facts;
using Cpp2CS.Model;

namespace Cpp2CS.Judge.Execution;

internal sealed partial class NativeMachine
{
    /// <summary>一组输入里最多走进登记方法多少次。</summary>
    internal int MaxSteps { get; set; } = 64;
    internal const string StepLimitReason = "原生走进登记方法的次数超过上限";
    private int steps;
    private bool through;
    private readonly Dictionary<ulong, IReadOnlySet<ulong>> direct = [];

    /// <summary>上一次执行里走进过登记方法。</summary>
    public bool SteppedInto => side.Stepped.Count > 0;

    /// <summary>
    /// 原生停在对 M 的调用上，CIL 在同一处调的是 M_Injected，而且写在进入的外层方法 P 里：P 单独编译时把 M 展开了，
    /// 被测方法的机器码把 P 展开、留下了对 M 的调用。这时走进 M 的机器码继续比较。
    /// M_Injected 是引擎的绑定生成器给 M 配的私有内部调用，源码里只有 M 调用它，M 也只把实参转手给它。所以 P 登记的机器码直接调用它、
    /// 又没有调用 M，就证明 P 里展开了 M。只凭“两边都调用了里面的同一个”不够：做法相近的两个方法也是这样，写错了会看不出来。
    /// 单独执行到底时（<see cref="Alone"/>）登记的方法都走进去；构造函数照记，异常带没带实参要看得出来。
    /// </summary>
    private bool StepsInto(ulong address)
    {
        if (through)
            return !function.Contains(address) && facts.Code.At(address) is { } called && called.Start == address
                && side.World.Index.MethodsAt(address).All(m => m.Method.Name != ".ctor") && !platform.HasInlineFence(address);
        if (side.CallOrdinal >= callees.Count || callees[side.CallOrdinal] is not { Within: { } within, Callee: { Method: var injected } inner }) return false;
        var index = side.World.Index;
        var (target, outer) = (index.CodeAddress(inner), index.CodeAddress(within));
        return outer != address && !function.Contains(address) && index.MethodsAt(address) is [{ Method: var wrapper }]
            && injected.ImplAttributes.HasFlag(MethodImplAttributes.InternalCall) && injected.Owner == wrapper.Owner && injected.Name == wrapper.Name + "_Injected"
            && facts.Code.At(address) is { } body && body.Start == address
            && DirectCallees(address).Contains(target) && DirectCallees(outer) is var own && own.Contains(target) && !own.Contains(address)
            && !platform.HasInlineFence(address);
    }

    private void CountStep()
    {
        if (++steps > MaxSteps) throw new Unsupported(StepLimitReason);
    }

    /// <summary>单元检查用：语料里没有合适的机器码时，由用例说明一个入口直接调用了谁。</summary>
    internal void AssumeDirectCallees(ulong entry, IEnumerable<ulong> targets) => direct[entry] = targets.ToHashSet();

    /// <summary>机器码里直接调用的入口。直接调到内部调用的实现体的，和按名字解析的，都换成那个方法登记的入口。</summary>
    private IReadOnlySet<ulong> DirectCallees(ulong entry)
    {
        if (direct.TryGetValue(entry, out var known)) return known;
        var found = new HashSet<ulong>();
        if (facts.Code.EntryIndex(entry) is >= 0 and var index)
            foreach (var reference in facts.Scan.Of(index))
                if (reference.Kind is RefKind.Call or RefKind.TailCall)
                {
                    found.Add(reference.Target);
                    foreach (var implemented in facts.InternalCalls.At(reference.Target)) found.Add(side.World.Index.CodeAddress(new(implemented, [], [])));
                }
                else if (reference.Kind is RefKind.Address or RefKind.Adr && ImageStrings.CString(facts.Model.Image, reference.Target) is { } name
                    && side.World.Index.InternalCall(name) is { } resolved) found.Add(side.World.Index.CodeAddress(resolved));
        direct.Add(entry, found);
        return found;
    }
}
