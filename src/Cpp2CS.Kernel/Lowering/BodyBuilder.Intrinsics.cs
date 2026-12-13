using Cpp2CS.Machine.Flow;

namespace Cpp2CS.Kernel.Lowering;

internal sealed partial class BodyBuilder
{
    // 只检查实际会写出的合成调用。原生托管调用有独立的绑定记录，newobj 有原生构造来源。
    private bool SynthesizesSelfCall(ManagedStatement statement)
    {
        var self = analysis.Method.Method;
        if (statement is ManagedCall call && call.Invocation.Method.Method == self
            && !callResolutions.Any(r => r.Site == call.Address && r.Selected?.Method == self)) return true;
        if (statement is ManagedCheck check && check.Exception.Method == self) return true;
        foreach (var value in ManagedValues.Walk(statement))
        {
            var target = value switch
            {
                NewObjectValue { Origin: null } created => created.Constructor,
                UnaryValue unary => InstructionIntrinsics.MathMethod(types, unary),
                StringLengthValue => types.CorlibMethod("System.String", "get_Length"),
                ArrayLengthValue { Array.Type: ArrayRef { IsVector: false } } => types.CorlibMethod("System.Array", "get_Length"),
                ArrayBoundValue bound => types.CorlibMethod("System.Array", bound.Lower ? "GetLowerBound" : "GetLength", types.Int32),
                _ => null,
            };
            if (target?.Method == self) return true;
        }
        return false;
    }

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

                // 核心库内只用重叠字段，不能合成 BitConverter 自调用。库外的四个目标触发条件相同。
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

    // K13 第 5 条：为每处待证字段访问记录其在访问点之前是否已有声明类型的类初始化依据（共用 HasClassInitEvidence，且不以自身作证）。
    private void AnnotatePendingAccesses(IReadOnlyList<ManagedBlock> blocks)
    {
        foreach (var block in blocks)
        {
            var statements = (List<ManagedStatement>)block.Statements;
            Block? source = null;
            for (var i = 0; i < statements.Count; i++)
            {
                var statement = statements[i];
                if (!PendingAccess.In(statement)) continue;
                source ??= analysis.Function.Blocks.First(b => b.Start == block.Address);
                var stmtIndex = source.Statements.FindIndex(s => s.Address == statement.Address);
                if (stmtIndex < 0 && statement.Address == source.End && statement is ManagedJump)
                    stmtIndex = source.Statements.Count;

                bool OwnerInitialized(TypeRef owner, ulong pendingAddress) =>
                    oracle.HasClassInitEvidenceAtSite(owner, source, stmtIndex, pendingAddress);

                ManagedValue Annotate(ManagedValue value)
                {
                    var mapped = ManagedValues.Map(value, Annotate);
                    return mapped switch
                    {
                        FieldValue { Pending: { } pending } field =>
                            field with { Pending = pending with { OwnerInitialized = OwnerInitialized(field.Field.DeclaringType, pending.Address) } },
                        StaticFieldValue { Pending: { } pending } field =>
                            field with { Pending = pending with { OwnerInitialized = OwnerInitialized(field.Field.DeclaringType, pending.Address) } },
                        _ => mapped,
                    };
                }

                statements[i] = ManagedValues.Map(statement, Annotate, Annotate);
            }
        }
    }
}
