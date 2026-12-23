using Cpp2CS.Image;
using Cpp2CS.Ir;

namespace Cpp2CS.Machine.Flow;



/// <summary>
/// 判定被调用者是否不返回。证据来源：PLT 桩导入已知不返回的外部函数；调用方给出的事实（<see cref="AddEvidence"/>，如抛异常 helper）；
/// 在被调用者内找不到一条到达返回的路径；函数范围终点处的调用按尾调用判定。
/// 路径搜索先走不经过调用的边，只在需要时才递归判定路径上的被调用者，所以只触及少量函数。
/// 无法判断的情形（寄存器跳转、顺序执行越界、递归、深度超限）一律按“会返回”处理。
/// </summary>
public sealed class NoReturnOracle(IMachine machine, ICodeMap functions)
{
    private const int MaxDepth = 64;
    private readonly Dictionary<ulong, bool> known = new();
    /// <summary>各缓存结论在其求值起点之上需要的最深调用栈层数；查询时剩余深度不足则该结论不可复用。</summary>
    private readonly Dictionary<ulong, int> requiredDepth = new();
    private readonly List<ulong> stack = [];
    /// <summary>当前各活动求值帧内达到的最深调用栈层数。</summary>
    private readonly List<int> frameDepth = [];
    /// <summary>递归求值过程中被假设为“会返回”的最浅栈位置；比它深的帧得出的“会返回”不能缓存。</summary>
    private int assumedAt = int.MaxValue;

    private static readonly HashSet<string> NoReturnImports =
    [
        "__cxa_throw", "__cxa_rethrow", "_Unwind_Resume", "__cxa_bad_cast", "__cxa_bad_typeid", "__cxa_throw_bad_array_new_length",
        "__cxa_call_unexpected", "__cxa_pure_virtual", "__cxa_deleted_virtual", "abort", "exit", "_exit", "_Exit", "quick_exit",
        "__stack_chk_fail", "__assert2", "__assert_fail", "__fortify_fail", "pthread_exit", "longjmp", "siglongjmp", "_longjmp",
        "_ZSt9terminatev", "__std_terminate", "_CxxThrowException", "ExitProcess", "_invalid_parameter_noinfo_noreturn",
        "__report_gsfailure", "terminate", "_ZNSt6__ndk122__libcpp_verbose_abortEPKcz",
    ];

    public static bool IsNoReturnName(string name)
    {
        var at = name.IndexOf('@');
        if (at > 0) name = name[..at];
        return NoReturnImports.Contains(name) || name.StartsWith("_ZSt") && name.Contains("__throw_") || name.StartsWith("_ZNSt6__ndk120__throw_");
    }

    public IReadOnlyDictionary<ulong, bool> Known => known;

    /// <summary>为判定而搜索过的函数数（统计用）。</summary>
    public int Analyzed { get; private set; }

    public void AddEvidence(ulong target)
    {
        known[target] = true;
        requiredDepth[target] = 0;
    }

    public bool IsNoReturnImportSlot(Expr target) =>
        target is Load { Address: Const slot }
        && machine.Image.Imports.TryGetValue(slot.Value, out var import)
        && (IsNoReturnName(import) || machine.PlatformImports.IsNoReturnImport(import));

    /// <summary>PLT 桩导入的符号名。</summary>
    public string? ImportName(ulong target) => functions.At(target) is { Region: CodeRegion.Plt } stub && stub.Start == target ? stub.Import : null;

    public bool IsNoReturn(ulong target)
    {
        if (known.TryGetValue(target, out var cached))
        {
            var need = requiredDepth.GetValueOrDefault(target);
            if (stack.Count + need <= MaxDepth)
            {
                Reach(stack.Count + need);
                return cached;
            }
        }
        if (ImportName(target) is { } import) return Remember(target, IsNoReturnName(import) || machine.PlatformImports.IsNoReturnImport(import), 0);
        if (functions.At(target) is not { } range || range.Start != target) return Remember(target, false, 0);
        var position = stack.IndexOf(target);
        if (position >= 0)
        {
            assumedAt = Math.Min(assumedAt, position);
            return false;
        }
        // 深度超限按“会返回”近似；该近似与查询时的调用栈深度有关，该次查询不缓存“会返回”结论。
        if (stack.Count >= MaxDepth)
        {
            assumedAt = -1;
            return false;
        }
        var depth = stack.Count;
        stack.Add(target);
        frameDepth.Add(depth + 1);
        Analyzed++;
        var result = !Returns(target, range);
        var deepest = frameDepth[^1];
        frameDepth.RemoveAt(frameDepth.Count - 1);
        stack.RemoveAt(depth);
        Reach(deepest);
        // 假设“会返回”只会增加返回路径，所以“不返回”的结论总成立；“会返回”只在不依赖外层假设时缓存。
        if (result || assumedAt >= depth) Remember(target, result, deepest - depth);
        if (depth == 0 || assumedAt >= depth) assumedAt = int.MaxValue;
        return result;
    }

    private bool Remember(ulong target, bool result, int need)
    {
        if (!known.TryGetValue(target, out var existing))
        {
            known[target] = result;
            requiredDepth[target] = need;
        }
        else if (existing == result)
        {
            requiredDepth[target] = Math.Min(requiredDepth.GetValueOrDefault(target, need), need);
        }
        else if (result)
        {
            known[target] = true;
            requiredDepth[target] = need;
        }
        return result;
    }

    private void Reach(int deepest)
    {
        if (frameDepth.Count > 0) frameDepth[^1] = Math.Max(frameDepth[^1], deepest);
    }

    internal bool Returns(ulong entry, CodeFunction range)
    {
        bool InRange(ulong a) => range.Contains(a);
        ulong? PadAt(ulong a)
        {
            foreach (var region in machine.Exceptions.RegionsOf(range))
                if (a >= region.Start && a < region.End && region.LandingPad != 0 && InRange(region.LandingPad)) return region.LandingPad;
            return null;
        }

        // 异常表不列落地块的平台：处理体是另外的片段，做完回到本函数里的接续地址。哪次调用能抛到哪个处理体不细分，任何一次调用都可能到达。
        var catches = machine.Exceptions is IExceptionCfgExpander expander ? expander.Catches(range) : [];
        var caught = false;

        var seen = new HashSet<ulong>();
        var ready = new Stack<ulong>();
        // 等待判定的调用：(调用之后的地址, 被调用者)；尾调用的“之后”为 null
        var deferred = new Queue<(ulong? After, ulong Callee)>();
        ready.Push(entry);
        var statements = new List<Stmt>();
        while (true)
        {
            while (ready.Count > 0)
            {
                var address = ready.Pop();
                if (!seen.Add(address)) continue;
                statements.Clear();
                var size = machine.Lift(address, statements);
                if (size == 0) continue;
                var next = address + (ulong)size;
                // 无效果指令可能不产生 IR，仍按顺序执行到下一条指令。
                switch (statements.LastOrDefault())
                {
                    case Return:
                        return true;
                    case IndirectJump ij:
                        if (IsNoReturnImportSlot(ij.Target)) break;
                        return true;
                    case Call { Kind: CallKind.TailIndirect } tailCall:
                        if (IsNoReturnImportSlot(tailCall.Target)) break;
                        return true;
                    case Trap:
                        break;
                    case Jump jump when InRange(jump.Target):
                        ready.Push(jump.Target);
                        break;
                    case Jump jump:
                        deferred.Enqueue((null, jump.Target));
                        break;
                    case Call { Kind: CallKind.Tail, Target: Const tail }:
                        deferred.Enqueue((null, tail.Value));
                        break;
                    case Branch branch:
                        if (InRange(branch.Target)) ready.Push(branch.Target);
                        else deferred.Enqueue((null, branch.Target));
                        if (!InRange(next)) return true;
                        ready.Push(next);
                        break;
                    case Call call:
                        if (PadAt(address) is { } pad) ready.Push(pad);
                        if (!caught)
                        {
                            caught = true;
                            if (catches is null) return true;
                            foreach (var (handler, continuations) in catches)
                            {
                                if (continuations.Length == 0 || !continuations.All(InRange)) deferred.Enqueue((null, handler));
                                foreach (var continuation in continuations.Where(InRange)) deferred.Enqueue((continuation, handler));
                            }
                        }
                        if (call is { Kind: CallKind.Direct, Target: Const callee })
                            deferred.Enqueue((InRange(next) ? next : null, callee.Value));
                        else if (call.Kind == CallKind.Indirect && IsNoReturnImportSlot(call.Target))
                            break;
                        else if (InRange(next))
                            ready.Push(next);
                        else
                            return true;
                        break;
                    default:
                        if (!InRange(next)) return true;
                        ready.Push(next);
                        break;
                }
            }
            if (deferred.Count == 0) return false;
            var (after, target) = deferred.Dequeue();
            if (IsNoReturn(target)) continue;
            if (after is null) return true;
            ready.Push(after.Value);
        }
    }
}
