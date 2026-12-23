using Cpp2CS.Model;
using Mono.Cecil;

namespace Cpp2CS.Judge.Execution;

internal static partial class ExecutionCheck
{
    /// <summary>
    /// 半数种子先执行不注入的 CIL，只用于枚举可达调用事件；计划随后冻结，两侧共享。
    /// 变异前建立同一份计划，不能根据变异后的行为改变抛出位置或异常类型。
    /// 返回按种子取计划的函数，用到时才预跑：进入调用点之后的重跑多半停在头几组输入，后面的计划用不上。
    /// 一轮之内进入哪些方法体已经定下，先后预跑结果相同。
    /// </summary>
    private static Func<int, ThrowPlan?> ThrowPlans(MethodRef tested, MethodDefinition definition, CecilModel cecil, CilInterpreter interpreter, WorldIndex index, ExecutionBudget budget, bool preferProtected = true)
    {
        if (!definition.Body.HasExceptionHandlers) return _ => null;
        var hints = HintsOf(definition, cecil);
        var exception = index.Types.Corlib("System.Exception");
        var choices = hints.Types.Concat(new[] { exception, index.Types.Corlib("System.InvalidOperationException"), index.Types.Corlib("System.NullReferenceException") })
            .Where(t => t is DefinitionRef d && (d.Definition.Attributes & System.Reflection.TypeAttributes.Abstract) == 0 && index.Types.IsAssignable(t, exception)).Distinct().ToArray();
        var signature = index.StructAbi.Signature(tested);
        var statics = interpreter.StaticFields(definition, tested).Distinct().ToArray();
        return Plan;

        ThrowPlan? Plan(int seed)
        {
            if (seed % 2 == 0) return null;
            var world = new World(index, seed, hints, InitializedOwner(tested)) { Budget = budget };
            try
            {
                foreach (var field in statics) world.PrepareStatic(field);
                var (_, values) = Arguments(world, interpreter, tested, signature);
                var pilot = interpreter.Run(world, definition, tested, values);
                budget.Spend(world.SynthesisSteps);
                var calls = preferProtected ? pilot.ProtectedCallEvents.Order().ToArray() : [];
                if (calls.Length == 0) calls = Enumerable.Range(0, pilot.CallEvents).ToArray();
                return calls.Length > 0 ? new(calls[(seed / 2) % calls.Length], choices[(seed / 2) % choices.Length]) : null;
            }
            catch (Unsupported) { return null; }
        }
    }
}
