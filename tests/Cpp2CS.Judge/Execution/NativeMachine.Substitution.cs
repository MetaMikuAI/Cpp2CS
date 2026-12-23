using Cpp2CS.Facts;
using Cpp2CS.Ir;
using Cpp2CS.Model;

namespace Cpp2CS.Judge.Execution;

/// <summary>核对身份时一次走入的三种走法。</summary>
internal enum SubstitutionKind
{
    /// <summary>照原样走，记下返回时的结果。</summary>
    Walk,
    /// <summary>改走登记的机器码，寄存器和栈原样留着，记下返回时的结果。</summary>
    Registered,
    /// <summary>记成一次调用，不走进去。</summary>
    Call,
}

/// <summary>第 Visit 次走进没有身份的函数时的走法；Method 是要核对的方法。</summary>
internal readonly record struct Substitution(int Visit, MethodRef Method, SubstitutionKind Kind);

internal sealed partial class NativeMachine
{
    private IReadOnlyList<Substitution> substitutions = [];
    /// <summary>本次执行走进过的没有身份的托管函数起点。</summary>
    private readonly HashSet<ulong> unidentified = [];
    /// <summary>正要换过去的函数：它的起点只在换过去的那一次算在里面，之后再到起点就是一次新的调用。</summary>
    private CodeFunction? substitute;
    private bool substituteEntered;
    /// <summary>要记下结果的那一次走入：返回到哪里、返回时的栈指针，结果经缓冲区返回时缓冲区的地址。</summary>
    private (ulong Return, ulong Sp, MethodRef Method, ulong? Buffer)? window;
    private NativeIdentity? identity;

    /// <summary>核对两份机器码是不是同一个方法；结论按这台机器和类型索引留着。</summary>
    public NativeIdentity Identity(WorldIndex index) => identity is { } known && known.Index == index ? known : identity = new(this, index);

    private void ResetSubstitutions(IReadOnlyList<Substitution>? requested)
    {
        substitutions = requested ?? [];
        unidentified.Clear();
        substitute = null;
        substituteEntered = false;
        window = null;
    }

    /// <summary>头一次走进没有登记的函数。identifiable：它可以是某个托管方法的副本；运行时的 helper 不是任何方法。</summary>
    private void WalkInto(CodeFunction body, uint size, bool identifiable)
    {
        if (identifiable)
        {
            unidentified.Add(body.Start);
            if (Substituted(body.Start)) return;
        }
        else side.Helpers.Add(body.Start);
        entered.Add(body);
        platform.EnterHelperFrame();
        lastBlockEndedWithIndirectJump = platform.EndsWithIndirectJump(body.Start, size);
    }

    /// <summary>记下这一次走进没有身份的函数；不照原样走时处理完并返回真。</summary>
    private bool Substituted(ulong address)
    {
        var visit = side.Unidentified.Count;
        side.Unidentified.Add((address, side.Events.Count));
        foreach (var substitution in substitutions)
        {
            if (substitution.Visit != visit) continue;
            FlushWrites();
            if (substitution.Kind == SubstitutionKind.Call)
            {
                Call(address, substitution.Method);
                return true;
            }
            var returned = side.World.Index.StructAbi.Signature(substitution.Method).Return;
            window = (platform.ReturnAddress, platform.StackArgBase, substitution.Method, returned is { Indirect: true } ? IndirectAddress(returned) : null);
            if (substitution.Kind == SubstitutionKind.Walk) return false;
            var target = side.World.Index.CodeAddress(substitution.Method);
            if (facts.Code.At(target) is not { } code || code.Start != target || function.Contains(target))
                throw new Unsupported($"{substitution.Method} 没有可以拿来核对的机器码");
            substitute = code;
            substituteEntered = false;
            platform.Pc = target;
            return true;
        }
        return false;
    }

    private bool InSubstitute(ulong address)
    {
        if (substitute is not { } code || !code.Contains(address)) return false;
        if (address != code.Start) return true;
        if (substituteEntered) return false;
        substituteEntered = true;
        platform.EnterHelperFrame();
        return true;
    }

    /// <summary>控制回到调用处、栈指针也回到原处，就是正常返回；尾调用的那一次随被测方法一起结束。经异常离开的不会到这里。</summary>
    private void CloseWindow(ulong address, bool finished = false)
    {
        if (window is not { } open || address != open.Return || !finished && platform.Sp != open.Sp) return;
        window = null;
        FlushWrites();
        var type = open.Method.Method.ReturnType.Substitute(open.Method.TypeArguments, open.Method.MethodArguments);
        side.Returned = side.World.Index.StructAbi.Signature(open.Method).Return is not { } returned ? "void"
            : string.Join(", ", side.World.Index.StructAbi.Observable(type, ReadLocation(returned, open.Buffer)).Select(v => $"0x{v:x}"));
    }

    /// <summary>
    /// 两个函数的机器码是否相同：提升成寄存器 SSA 逐条比较，自己范围里的地址按相对起点的偏移比，别的地址和常量要相等。
    /// 每个函数各有一个字节的元数据初始化标志，地址本来就不同，要求一一对应。返回寄存器算在内：只差返回值的两个函数不相同。
    /// </summary>
    public bool SameCode(ulong first, ulong second)
    {
        if (first == second) return true;
        if (Shape(first) is not { } left || Shape(second) is not { } right || left.Length != right.Length) return false;
        var (forward, backward) = (new Dictionary<ulong, ulong>(), new Dictionary<ulong, ulong>());
        for (var i = 0; i < left.Length; i++)
        {
            if (left[i] == right[i]) continue;
            if (Flag(left[i]) is not { } a || Flag(right[i]) is not { } b) return false;
            if (forward.TryGetValue(a, out var mapped) ? mapped != b : !forward.TryAdd(a, b)) return false;
            if (backward.TryGetValue(b, out var origin) ? origin != a : !backward.TryAdd(b, a)) return false;
        }
        return true;

        // 只按一个字节读写、不是元数据槽、也不在代码里的固定地址。
        ulong? Flag(string token) => token.StartsWith("[0x", StringComparison.Ordinal) && token.EndsWith("]:8", StringComparison.Ordinal)
            && ulong.TryParse(token[3..^3], System.Globalization.NumberStyles.HexNumber, System.Globalization.CultureInfo.InvariantCulture, out var address)
            && facts.Usages.At(address) is null && facts.Code.At(address) is null ? address : null;
    }

    /// <summary>函数体逐条语句的文本，切成记号；自己范围里的地址换成偏移。提升不完整时为 null。</summary>
    private string[]? Shape(ulong entry)
    {
        if (facts.Code.At(entry) is not { } code || code.Start != entry) return null;
        var lifted = fenceLifter.Lift(entry, new Intrinsic("return", [new Read(Storage.Gpr(0), 64), new Read(Storage.Gpr(1), 64), new Read(Storage.Vec(0), 128)], 64),
            returnPieces: null, simplify: true, promoteFrameSlots: false);
        if (!lifted.Succeeded || lifted.Function.Problems.Count > 0) return null;
        var tokens = new List<string>();
        foreach (var block in lifted.Function.Blocks)
        {
            tokens.Add($"+{block.Start - entry:x}:");
            foreach (var statement in block.Statements)
            {
                tokens.Add($"{statement.GetType().Name}");
                foreach (System.Text.RegularExpressions.Match token in Token.Matches(statement.ToString()!))
                    tokens.Add(token.Value.StartsWith("0x", StringComparison.Ordinal) && ulong.TryParse(token.Value[2..], System.Globalization.NumberStyles.HexNumber, System.Globalization.CultureInfo.InvariantCulture, out var value)
                        && code.Contains(value) ? $"+{value - entry:x}" : token.Value);
            }
        }
        return [.. tokens];
    }

    private static readonly System.Text.RegularExpressions.Regex Token = new(@"\[0x[0-9a-f]+\]:8\b|0x[0-9a-f]+|[^\s0-9a-zA-Z_]|\w+", System.Text.RegularExpressions.RegexOptions.Compiled);
}
