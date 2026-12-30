using Cpp2CS.Machine.Flow;
using Cpp2CS.Ir;

namespace Cpp2CS.Idioms;

/// <summary>libm 的有界栈出参调用；显式保留输出值及写入顺序。</summary>
internal static class MathImportNormalizer
{
    // C11 / POSIX modf：https://man7.org/linux/man-pages/man3/modf.3.html
    internal static Expr Fraction(Expr input, Expr integral)
    {
        var signedZero = new Select(new Compare(Cond.FEq, input, Expr.C(0, 64)), input,
            new Select(new Compare(Cond.FLt, input, Expr.C(0, 64)), Expr.C(1UL << 63, 64), Expr.C(0, 64), 64), 64);
        // 无穷也等于其截断结果；NaN 走相减，整数部分与小数部分都仍为 NaN。
        return new Select(new Compare(Cond.FEq, input, integral), signedZero, new Binary(BinOp.FSub, input, integral, 64), 64);
    }

    /// <param name="privateHome">入口 SP 之上归本函数使用的一段；结果也可以放在那里。</param>
    /// <param name="splits">这个地址是 modf：静态链接时没有导入名，由登记给它的内部调用 System.Math.ModF 指明。</param>
    internal static bool Run(MachineFunction function, Func<Variable> fresh, CallingConvention convention, (long Start, long End)? privateHome = null, Func<ulong, bool>? splits = null)
    {
        var changed = false;
        foreach (var block in function.Blocks)
            for (var i = 0; i < block.Statements.Count; i++)
            {
                // 标量导入按原型取参数有效位；向量寄存器的其余位不是浮点实参。
                if (block.Statements[i] is Call { Op: { Kind: OpKind.Import, Operand: string name } } scalar
                    && MathImportSignature.Find(name) is { } signature)
                {
                    var sources = convention.MathCallSignature(signature).Reads;
                    var positions = sources.Select(scalar.ArgumentIndex).ToArray();
                    if (positions.Any(p => p < 0)) continue;
                    var arguments = positions.Select((p, n) => Fold.Convert(ConvKind.Truncate, scalar.Arguments[p],
                        signature.Single || signature.IsInteger(n) ? 32 : 64)).ToArray();
                    if (scalar.Arguments.SequenceEqual(arguments) && scalar.Sources.SequenceEqual(sources)) continue;
                    block.Statements[i] = scalar with { Sources = sources, Arguments = arguments };
                    changed = true;
                    continue;
                }
                // void sincosf(float, float* sin, float* cos)。原导入保留，不拆成近似表达式。
                if (block.Statements[i] is Call
                    {
                        Kind: CallKind.Direct, Op: { Kind: OpKind.Import, Operand: "sincosf" },
                        Arguments: [var angle, FrameAddress { Offset: <= -4 } sine, FrameAddress { Offset: <= -4 } cosine],
                        Results.Length: 0, Defines.Length: 0
                    } pair && angle.Width >= 32
                    && Math.Abs(sine.Offset - cosine.Offset) >= 4)
                {
                    var sin = fresh(); var cos = fresh();
                    block.Statements[i] = pair with
                    {
                        Op = new(OpKind.ImportOutPair, "sincosf"),
                        Arguments = [Fold.Convert(ConvKind.Truncate, angle, 32)],
                        Sources = [convention.FloatArguments[0]],
                        Results = [sin.Storage, cos.Storage],
                        Defines = [sin, cos]
                    };
                    block.Statements.InsertRange(i + 1, [new Store(pair.Address, sine, new Use(sin, 32)),
                        new Store(pair.Address, cosine, new Use(cos, 32))]);
                    i += 2;
                    changed = true;
                    continue;
                }
                if (block.Statements[i] is not Call
                    {
                        Kind: CallKind.Direct, Op: null or { Kind: OpKind.Import, Operand: "modf" },
                        Arguments: [var operand, FrameAddress frame],
                        Results: [var register], Defines: [{ } result]
                    } call || call.Op is null && !(call.Target is Const target && splits?.Invoke(target.Value) == true) || register != convention.FloatResults[0]
                    || frame.Offset + 8 > 0 && !(privateHome is var (start, end) && frame.Offset >= start && frame.Offset + 8 <= end) || operand.Width < 64) continue;
                var input = fresh(); var integral = fresh();
                var value = new Use(input, 64); var integer = new Use(integral, 64);
                block.Statements.RemoveAt(i);
                block.Statements.InsertRange(i, [
                    new Define(call.Address, input, Fold.Convert(ConvKind.Truncate, operand, 64)),
                    new Define(call.Address, integral, new Unary(UnOp.FTrunc, value, 64)),
                    new Store(call.Address, frame, integer),
                    new Define(call.Address, result, Fraction(value, integer)),
                ]);
                i += 3;
                changed = true;
            }
        return changed;
    }
}
