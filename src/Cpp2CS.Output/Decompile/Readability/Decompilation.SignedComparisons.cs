using ICSharpCode.Decompiler.CSharp;
using ICSharpCode.Decompiler.CSharp.Syntax;
using ICSharpCode.Decompiler.CSharp.Transforms;
using ICSharpCode.Decompiler.IL;
using ICSharpCode.Decompiler.Semantics;
using ICSharpCode.Decompiler.TypeSystem;

namespace Cpp2CS.Output;

public static partial class Decompilation
{
    /// <summary>32 位减法的符号位异或溢出位等于有符号小于，只合并重复读取的同一对局部变量。</summary>
    private sealed class SignedComparisons : IAstTransform
    {
        public void Run(AstNode rootNode, TransformContext context)
        {
            foreach (var test in rootNode.Descendants.OfType<BinaryOperatorExpression>().ToArray())
            {
                if (test.Operator is not (BinaryOperatorType.Equality or BinaryOperatorType.InEquality)
                    || SignBit(test.Left) is not BinaryOperatorExpression difference || !Difference(difference)
                    || SignBit(test.Right) is not BinaryOperatorExpression { Operator: BinaryOperatorType.BitwiseAnd } overflow
                    || Inner(overflow.Left) is not BinaryOperatorExpression { Operator: BinaryOperatorType.ExclusiveOr } operands
                    || Inner(overflow.Right) is not BinaryOperatorExpression { Operator: BinaryOperatorType.ExclusiveOr } result
                    || Inner(result.Right) is not BinaryOperatorExpression repeated || !Difference(repeated)
                    || difference.Left is not { } lhs || difference.Right is not { } rhs) continue;
                var left = Local(lhs);
                var right = Local(rhs);
                if (left == null || right == null || Local(operands.Left) != left || Local(operands.Right) != right
                    || Local(result.Left) != left || Local(repeated.Left) != left || Local(repeated.Right) != right) continue;

                AstNode outer = test;
                while (outer.Parent is ParenthesizedExpression parentheses) outer = parentheses;
                var less = test.Operator == BinaryOperatorType.InEquality;
                if (outer.Parent is UnaryOperatorExpression { Operator: UnaryOperatorType.Not } negated)
                {
                    outer = negated;
                    less = !less;
                }
                outer.ReplaceWith(new BinaryOperatorExpression(lhs.Clone(),
                    less ? BinaryOperatorType.LessThan : BinaryOperatorType.GreaterThanOrEqual, rhs.Clone()));
            }
        }

        private static Expression? SignBit(Expression? value) =>
            Inner(value) is BinaryOperatorExpression { Operator: BinaryOperatorType.InEquality } test && Constant(test.Right) == 0
            && Inner(test.Left) is BinaryOperatorExpression { Operator: BinaryOperatorType.BitwiseAnd } mask && Constant(mask.Right) == int.MinValue
                ? Inner(mask.Left) : null;

        private static bool Difference(BinaryOperatorExpression binary) => binary.Operator == BinaryOperatorType.Subtract
            && binary.Annotations.OfType<BinaryNumericInstruction>().Any(i =>
                i is { Operator: BinaryNumericOperator.Sub, CheckForOverflow: false, ResultType: StackType.I4 });

        private static ILVariable? Local(Expression? expression) => Inner(expression) is IdentifierExpression identifier
            && identifier.GetILVariable() is { AddressCount: 0 } local && local.Type.IsKnownType(KnownTypeCode.Int32) ? local : null;

        private static int? Constant(Expression? expression) => Inner(expression) is PrimitiveExpression { Value: int value } ? value
            : Inner(expression)?.Annotation<ResolveResult>()?.ConstantValue as int?;

        private static Expression? Inner(Expression? expression)
        {
            while (expression is ParenthesizedExpression parentheses) expression = parentheses.Expression;
            return expression;
        }
    }
}
