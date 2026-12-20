using Cpp2CS.Ir;
using Mono.Cecil;
using Mono.Cecil.Cil;

namespace Cpp2CS.Output;

/// <summary>逐方法的 CIL 写出状态；程序集符号与证据由会话共享。</summary>
internal sealed partial class CilBodyWriter(Skeleton skeleton, ManagedTypes types, EmissionPolicy policy, EmissionSymbols symbols, IEmissionTransforms? transforms)
{
    private readonly Dictionary<Variable, VariableDefinition> locals = new();
    private readonly Dictionary<Variable, TypeRef> boxedLocals = new();
    private readonly Dictionary<Variable, TypeRef> localDeclaredTypes = new();
    private readonly Dictionary<PinnedArrayValue, VariableDefinition> pinnedArrays = new();
    private readonly Dictionary<ulong, Instruction> labels = new();
    private Dictionary<ModuleDefinition, (MethodReference At, MethodReference Fail, MethodDefinition Value)> unrecovered => symbols.Unrecovered;
    private Dictionary<ModuleDefinition, (MethodDefinition Of, MethodDefinition Do, MethodDefinition Result, MethodDefinition Completed, MethodDefinition CompletedVoid)> awaits => symbols.Awaits;
    private HashSet<Instruction> ExplicitInitializations => symbols.ExplicitInitializations;
    private MethodDefinition destination = null!;
    private MethodBody body = null!;
    private ILProcessor il = null!;
    // 封闭模板仍可能引用调用方的开放类型参数。
    public MethodDefinition? TypeContext { get; init; }
    private MethodDefinition Context => TypeContext ?? destination;
    private MethodRef methodContext = null!;

    private TypeReference TypeReference(TypeRef type) => skeleton.Reference(destination.Module, type, Context.DeclaringType, Context);
    private FieldReference FieldReference(FieldRef field) => skeleton.Reference(destination.Module, field, Context.DeclaringType, Context);
    private MethodReference MethodReference(MethodRef method) => skeleton.Reference(destination.Module, method, Context.DeclaringType, Context);

    public MethodBody Build(ManagedBody recovered, MethodDefinition method)
    {
        recovered = Recovery.Control.FinallyRecovery.Run(recovered);
        recovered.Trace?.Managed("finally", recovered);
        destination = method;
        body = new MethodBody(method) { InitLocals = true };
        il = body.GetILProcessor();
        methodContext = recovered.Method;
        regions = recovered.Regions;
        TrackBoxedLocals(recovered);
        var entryDefaults = transforms?.SkippedStatements(recovered, policy) ?? new HashSet<ManagedStatement>();
        foreach (var pinned in recovered.Blocks.SelectMany(b => b.Statements).SelectMany(s => ManagedValues.Of(s).Concat(ManagedValues.CopiedValues(s)))
            .SelectMany(ManagedValues.Walk).OfType<PinnedArrayValue>().Distinct())
        {
            var local = new VariableDefinition(new PinnedType(TypeReference(pinned.ArrayType)));
            body.Variables.Add(local);
            pinnedArrays.Add(pinned, local);
        }
        foreach (var block in recovered.Blocks) labels.Add(block.Address, Instruction.Create(OpCodes.Nop));
        foreach (var block in recovered.Blocks)
        {
            currentBlock = block.Address;
            il.Append(labels[block.Address]);
            foreach (var region in regions.Where(r => r.HandlerEntry == block.Address && r.Kind == ManagedRegionKind.Catch))
                il.Emit(OpCodes.Stloc, Local(region.Exception!));
            foreach (var statement in block.Statements)
                if (!entryDefaults.Contains(statement)) Statement(statement);
        }
        WriteExceptionTable(recovered);
        recovered.Trace?.Write("labels", TraceLabels);
        return body;
    }

    private void TraceLabels(Action<string> row)
    {
        var offsets = new Dictionary<Instruction, int>();
        var at = 0;
        foreach (var instruction in body.Instructions)
        {
            offsets.Add(instruction, at);
            at += instruction.GetSize();
        }
        var blocks = labels.ToDictionary(p => p.Value, p => p.Key);
        row("block\tkind\ttarget\tsourceIL\ttargetIL\tlocals");
        foreach (var (label, block) in blocks)
        {
            var accesses = new List<string>();
            var branches = new List<Instruction>();
            for (var ins = label.Next; ins is not null && !blocks.ContainsKey(ins); ins = ins.Next)
            {
                if (ins.Operand is VariableDefinition local) accesses.Add($"{ins.OpCode.Name}:V_{local.Index}");
                if (ins.Operand is Instruction target && blocks.ContainsKey(target)) branches.Add(ins);
            }
            void Emit(string kind, Instruction source, Instruction? target) =>
                row($"{block:x}\t{kind}\t{(target is null ? "" : $"{blocks[target]:x}")}\t{offsets[source]:x4}\t{(target is null ? "" : $"{offsets[target]:x4}")}\t{string.Join(',', accesses)}");
            foreach (var branch in branches) Emit(branch.OpCode.Name, branch, (Instruction)branch.Operand);
            if (branches.Count == 0) Emit("end", label, null);
            foreach (var r in regions.Where(r => r.Try.Contains(block))) Emit("handler", label, labels[r.HandlerEntry]);
        }
    }

    private VariableDefinition Local(LocalValue value)
    {
        if (!locals.TryGetValue(value.Variable, out var local))
            locals.Add(value.Variable, local = Temp(localDeclaredTypes.TryGetValue(value.Variable, out var declared) ? declared : value.Type));
        return local;
    }

    private VariableDefinition Temp(TypeRef type)
    {
        var local = new VariableDefinition(TypeReference(type));
        body.Variables.Add(local);
        return local;
    }

}
