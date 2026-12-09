using Mono.Cecil;
using Mono.Cecil.Cil;

namespace Cpp2CS.Output;

internal static class CilImplicitNullGuard
{
    // 显式运行时判空与同一局部上的 callvirt 共用一次异常语义。字段读取及可能抛出的参数计算保留在原位置。
    internal static Dictionary<Instruction, Instruction> Find(MethodBody body, IReadOnlySet<Instruction> implicitThrows,
        IReadOnlyDictionary<Instruction, Instruction> copies, IReadOnlyDictionary<Instruction, VariableDefinition> aliases)
    {
        var redirects = new Dictionary<Instruction, Instruction>();
        if (body.HasExceptionHandlers || implicitThrows.Count == 0) return redirects;
        var addressed = body.Instructions.Where(i => i.OpCode.Code is Code.Ldloca or Code.Ldloca_S)
            .Select(i => i.Operand).ToHashSet();
        foreach (var guard in body.Instructions)
        {
            if (guard.OpCode.Code is not (Code.Ldloc or Code.Ldloc_S) || guard.Operand is not VariableDefinition receiver
                || addressed.Contains(receiver) || receiver.VariableType.IsValueType
                || receiver.VariableType.MetadataType is not (MetadataType.Class or MetadataType.Object or MetadataType.String
                    or MetadataType.Array or MetadataType.GenericInstance)
                || guard.Next is not { OpCode.Code: Code.Ldnull, Next: { OpCode.Code: Code.Ceq, Next: { } branch } }
                || branch.OpCode.Code is not (Code.Brtrue or Code.Brtrue_S or Code.Brfalse or Code.Brfalse_S)
                || branch.Operand is not Instruction taken) continue;
            var nullTaken = branch.OpCode.Code is Code.Brtrue or Code.Brtrue_S;
            var thrower = Forward(nullTaken ? taken : branch.Next, copies);
            var ready = Forward(nullTaken ? branch.Next : taken, copies);
            if (thrower is not { OpCode.Code: Code.Newobj, Operand: MethodReference ctor, Next: { OpCode.Code: Code.Throw } fail }
                || !implicitThrows.Contains(fail) || ctor.Name != ".ctor" || ctor.Parameters.Count != 0
                || ctor.DeclaringType.FullName != "System.NullReferenceException"
                || ready == null || ready.OpCode.Code is not (Code.Ldloc or Code.Ldloc_S)
                || !ReferenceEquals(aliases.GetValueOrDefault(ready) ?? ready.Operand, aliases.GetValueOrDefault(guard) ?? receiver)) continue;
            var call = ready.Next;
            var arguments = 0;
            while (call != null && call.OpCode.Code is Code.Ldloc or Code.Ldloc_S or Code.Ldarg or Code.Ldarg_S
                or Code.Ldarg_0 or Code.Ldarg_1 or Code.Ldarg_2 or Code.Ldarg_3 or Code.Ldnull)
            {
                arguments++;
                call = call.Next;
            }
            if (call is { OpCode.Code: Code.Callvirt, Operand: MethodReference { HasThis: true } target }
                && !target.DeclaringType.IsValueType && target.Parameters.Count == arguments)
                redirects.Add(guard, ready);
        }
        return redirects;
    }

    private static Instruction? Forward(Instruction? op, IReadOnlyDictionary<Instruction, Instruction> copies)
    {
        var seen = new HashSet<Instruction>();
        while (op != null && (op.OpCode.Code is Code.Nop or Code.Br or Code.Br_S || copies.ContainsKey(op)))
        {
            if (!seen.Add(op)) return null;
            op = copies.TryGetValue(op, out var afterCopy) ? afterCopy : op.OpCode.Code == Code.Nop ? op.Next : op.Operand as Instruction;
        }
        return op;
    }
}
