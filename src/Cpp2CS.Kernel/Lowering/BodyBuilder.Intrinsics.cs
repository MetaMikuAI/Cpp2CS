using Cpp2CS.Machine.Flow;

namespace Cpp2CS.Kernel.Lowering;

internal sealed partial class BodyBuilder
{
    // 标量共享会改变求值位置。在最终的语句处核对，包含隐式位搬运、条件分支和出边复制。
    private void CheckInstructionIntrinsics(IReadOnlyList<ManagedBlock> blocks)
    {
        var converter = types.CorlibDefinition(InstructionIntrinsics.BitsOwner);
        foreach (var block in blocks)
        {
            var statements = (List<ManagedStatement>)block.Statements;
            Block? source = null;
            for (var i = 0; i < statements.Count; i++)
            {
                var statement = statements[i];
                var math = false;
                var floating = false;
                foreach (var value in ManagedValues.Walk(statement))
                {
                    if (value is UnaryValue unary && InstructionIntrinsics.MathName(unary.Op) is not null) math = true;
                    if (value.Type.Equals(types.Single) || value.Type.Equals(types.Double)) floating = true;
                }
                if (!math && !floating) continue;

                source ??= analysis.Function.Blocks.First(b => b.Start == block.Address);
                // 同址多条语句取最早位置。异常边复制在抛出点之前，不能借用抛出点本身的效果。
                var index = source.Statements.FindIndex(s => s.Address == statement.Address);
                if (index < 0 && statement.Address == source.End && statement is ManagedJump)
                    index = source.Statements.Count;
                bool Initialized(TypeRef owner) => oracle.HasClassInitEvidence(owner, source, index);

                // 四个目标都是同一引用类型的静态方法，触发条件相同。未裁剪的具体签名由输出器核对。
                if (floating && converter is { IsValueType: false } && converter.Assembly != analysis.Method.Method.Owner.Assembly
                    && (!ClassInitialization.HasClassConstructor(converter) || Initialized(new DefinitionRef(converter, []))))
                    statement = statement with { CanCallBitConverter = true };
                if (math) statement = ManagedValues.Map(statement, Check);
                statements[i] = statement;

                ManagedValue Check(ManagedValue value)
                {
                    var mapped = ManagedValues.Map(value, Check);
                    if (mapped is not UnaryValue unary || InstructionIntrinsics.MathName(unary.Op) is not { } name) return mapped;
                    var target = InstructionIntrinsics.MathMethod(types, unary);
                    if (target is not null && (!ClassInitialization.TriggersOnCall(target, analysis.Method) || Initialized(target.DeclaringType)))
                        return mapped;
                    var reason = target is null ? $"核心库缺少 {InstructionIntrinsics.MathOwner}.{name}"
                        : $"{target.DeclaringType} 的类初始化没有依据，不能用 {name} 表达机器运算";
                    return Hole(statement.Address, reason, unary.Type, "recovery.RuntimeOperation") with { Inputs = [unary.Operand] };
                }
            }
        }
    }
}
