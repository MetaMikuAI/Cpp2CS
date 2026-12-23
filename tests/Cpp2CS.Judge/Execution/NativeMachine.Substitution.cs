using Cpp2CS.Facts;
using Cpp2CS.Model;

namespace Cpp2CS.Judge.Execution;

/// <summary>
/// 第 Visit 次走进没有身份的函数时换一种走法。AsCall 为假：改走 Method 登记的机器码，寄存器和栈原样留着，用来核对两份机器码做的事一样；
/// AsCall 为真：已经核对过，记成对 Method 的一次调用。
/// </summary>
internal readonly record struct Substitution(int Visit, MethodRef Method, bool AsCall);

internal sealed partial class NativeMachine
{
    private IReadOnlyList<Substitution> substitutions = [];
    /// <summary>本次执行走进过的没有身份的函数起点。</summary>
    private readonly HashSet<ulong> unidentified = [];
    /// <summary>正要换过去的函数：它的起点只在换过去的那一次算在里面，之后再到起点就是一次新的调用。</summary>
    private CodeFunction? substitute;
    private bool substituteEntered;

    private void ResetSubstitutions(IReadOnlyList<Substitution>? requested)
    {
        substitutions = requested ?? [];
        unidentified.Clear();
        substitute = null;
        substituteEntered = false;
    }

    /// <summary>头一次走进没有身份的函数：没有要求换走法时照机器码执行。</summary>
    private void WalkInto(CodeFunction body, uint size)
    {
        unidentified.Add(body.Start);
        if (Substituted(body.Start)) return;
        entered.Add(body);
        platform.EnterHelperFrame();
        lastBlockEndedWithIndirectJump = platform.EndsWithIndirectJump(body.Start, size);
    }

    /// <summary>记下这一次走进没有身份的函数；要换走法时处理完并返回真。</summary>
    private bool Substituted(ulong address)
    {
        var visit = side.Unidentified.Count;
        side.Unidentified.Add((address, side.Events.Count));
        foreach (var substitution in substitutions)
        {
            if (substitution.Visit != visit) continue;
            FlushWrites();
            if (substitution.AsCall) Call(address, substitution.Method);
            else
            {
                var target = side.World.Index.CodeAddress(substitution.Method);
                if (facts.Code.At(target) is not { } code || code.Start != target || function.Contains(target))
                    throw new Unsupported($"{substitution.Method} 没有可以拿来核对的机器码");
                substitute = code;
                substituteEntered = false;
                platform.Pc = target;
            }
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
}
