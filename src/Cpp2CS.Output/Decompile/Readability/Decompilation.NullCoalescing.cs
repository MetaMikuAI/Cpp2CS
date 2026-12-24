using ICSharpCode.Decompiler.IL;
using ICSharpCode.Decompiler.IL.Transforms;

namespace Cpp2CS.Output;

public static partial class Decompilation
{
    /// <summary>
    /// 还原 a ?? b。C# 编译器把 a 留在求值栈上判空，反编译器只认这种写法；恢复出的 CIL 把 a 存进了局部，或者写成 a == null ? b : a。
    /// 只处理引用的判空：类型重载了相等运算符时这里是一次调用，不会匹配。
    /// </summary>
    private sealed class NullCoalescing : IILTransform
    {
        public void Run(ILFunction function, ILTransformContext context)
        {
            foreach (var choice in function.Descendants.OfType<IfInstruction>().ToArray())
                if (choice.Parent is not null) Conditional(choice, context);
            foreach (var block in function.Descendants.OfType<Block>().Where(b => b.Kind == BlockKind.ControlFlow).ToArray())
                for (var i = block.Instructions.Count - 1; i > 0; i--)
                    Assigned(block, i, context);
        }

        /// <summary>a == null ? b : a。a 是局部，或沿局部与 this 的字段：两次读取之间没有别的动作，可以并成一次。</summary>
        private static void Conditional(IfInstruction choice, ILTransformContext context)
        {
            var (fallback, value) = choice.Condition.MatchCompEqualsNull(out var tested) ? (choice.TrueInst, choice.FalseInst)
                : choice.Condition.MatchCompNotEqualsNull(out tested) ? (choice.FalseInst, choice.TrueInst) : (null, null);
            if (fallback is null || value is null || fallback.MatchLdNull() || fallback.ResultType != ICSharpCode.Decompiler.IL.StackType.Obj || !Path(tested!) || !tested!.Match(value).Success) return;
            var type = value.InferType(context.TypeSystem);
            var coalesced = new NullCoalescingInstruction(type, NullCoalescingKind.Ref, value, fallback);
            coalesced.AddILRange(choice);
            choice.ReplaceWith(coalesced);
        }

        private static bool Path(ILInstruction value) => value switch
        {
            LdLoc => true,
            LdObj { IsVolatile: false, Target: LdFlda { Target: var owner } } => Path(owner),
            _ => false,
        };

        /// <summary>v = a; if (v == null) { v = b; }。b 不能读 v，v 也不能被别的函数看到。b 是 null 时赋值没有作用。</summary>
        private static void Assigned(Block block, int index, ILTransformContext context)
        {
            if (index >= block.Instructions.Count || !block.Instructions[index].MatchIfInstruction(out var condition, out var body)) return;
            if (!condition.MatchCompEqualsNull(out var tested) || !tested.MatchLdLoc(out var variable) || !Block.Unwrap(body).MatchStLoc(variable, out var fallback)) return;
            if (fallback.MatchLdNull())
            {
                block.Instructions.RemoveAt(index);
                return;
            }
            if (block.Instructions[index - 1] is not StLoc assignment || assignment.Variable != variable || assignment.Value.MatchLdNull()) return;
            var owner = block.Ancestors.OfType<ILFunction>().First();
            if (variable.AddressCount != 0 || variable.LoadInstructions.Any(l => l.Ancestors.OfType<ILFunction>().First() != owner)
                || fallback.Descendants.OfType<LdLoc>().Any(l => l.Variable == variable) || fallback is LdLoc { Variable: var same } && same == variable) return;
            assignment.Value = new NullCoalescingInstruction(variable.Type, NullCoalescingKind.Ref, assignment.Value, fallback);
            block.Instructions.RemoveAt(index);
            ILInlining.InlineOneIfPossible(block, index - 1, InliningOptions.None, context);
        }
    }
}
