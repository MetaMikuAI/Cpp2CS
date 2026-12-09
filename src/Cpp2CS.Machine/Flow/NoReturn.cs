using Cpp2CS.Image;
using Cpp2CS.Ir;

namespace Cpp2CS.Machine.Flow;



/// <summary>
/// 判定被调用者是否不返回。证据来源：PLT 桩导入已知不返回的外部函数；调用方给出的事实（<see cref="AddEvidence"/>，如抛异常 helper）；
/// 或由被调用者自身的控制流证明无法正常返回。方法范围的终点本身不提供被调方法契约。
/// 路径搜索先走不经过调用的边，只在需要时才递归判定路径上的被调用者，所以只触及少量函数。
/// 无法判断的情形（寄存器跳转、顺序执行越界、递归、深度超限）一律按“会返回”处理。
/// </summary>
public sealed class NoReturnOracle
{
    private const int MaxDepth = 64;
    private readonly Func<ulong, CodeFunction?> rangeAt;
    private readonly Func<ulong, List<Stmt>, int> lift;
    private readonly int instructionLimit;
    private readonly Dictionary<ulong, bool> known = new();
    private readonly List<ulong> stack = [];
    /// <summary>本轮递归中被假设为“会返回”的最浅栈位置；比它深的帧得出的“会返回”不能缓存。</summary>
    private int assumedAt = int.MaxValue;

    public NoReturnOracle(IInstructionLifter machine, IFunctionDirectory functions) : this(functions.At, machine.Lift, int.MaxValue) { }

    internal NoReturnOracle(Func<ulong, CodeFunction?> rangeAt, Func<ulong, List<Stmt>, int> lift, int instructionLimit)
    {
        this.rangeAt = rangeAt;
        this.lift = lift;
        this.instructionLimit = instructionLimit;
    }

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

    public void AddEvidence(ulong target) => known[target] = true;

    /// <summary>PLT 桩导入的符号名。</summary>
    public string? ImportName(ulong target) => rangeAt(target) is { Region: CodeRegion.Plt } stub && stub.Start == target ? stub.Import : null;

    public bool IsNoReturn(ulong target)
    {
        if (known.TryGetValue(target, out var cached)) return cached;
        if (ImportName(target) is { } import) return known[target] = IsNoReturnName(import);
        if (rangeAt(target) is not { } range || range.Start != target) return known[target] = false;
        var position = stack.IndexOf(target);
        if (position >= 0)
        {
            assumedAt = Math.Min(assumedAt, position);
            return false;
        }
        // 深度超限：按“会返回”近似，调用帧的结论照常缓存（保守方向）
        if (stack.Count >= MaxDepth) return false;
        var depth = stack.Count;
        stack.Add(target);
        Analyzed++;
        var result = !Returns(target, range);
        stack.RemoveAt(depth);
        // 假设“会返回”只会增加返回路径，所以“不返回”的结论总成立；“会返回”只在不依赖外层假设时缓存
        if (result || assumedAt >= depth) known[target] = result;
        if (assumedAt >= depth) assumedAt = int.MaxValue;
        return result;
    }

    internal bool Returns(ulong entry, CodeFunction range)
    {
        bool InRange(ulong a) => range.Contains(a);
        ulong? PadAt(ulong a)
        {
            foreach (var region in range.ExceptionRegions)
                if (a >= region.Start && a < region.End && region.LandingPad != 0 && InRange(region.LandingPad)) return region.LandingPad;
            return null;
        }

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
                if (seen.Count > instructionLimit) return true;
                statements.Clear();
                var size = lift(address, statements);
                if (size == 0) return true;
                var next = address + (ulong)size;
                // 无效果指令可能不产生 IR，仍按顺序执行到下一条指令。
                switch (statements.LastOrDefault())
                {
                    case Return:
                    case Opaque:
                    case IndirectJump:
                    case Call { Kind: CallKind.TailIndirect }:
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
                        if (call is { Kind: CallKind.Direct, Target: Const callee })
                            deferred.Enqueue((InRange(next) ? next : null, callee.Value));
                        else if (InRange(next)) ready.Push(next);
                        else return true;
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
