using Mono.Cecil;
using Mono.Cecil.Cil;

namespace Cpp2CS.Output;

// 在 T 已证为引用类型时比较单层 catch。原 CIL 用于写出；以下简化仅用于核对引用实例。
internal sealed class CilReferenceCatch
{
    private readonly MethodBody body;
    private readonly MethodDefinition? initializer;
    private readonly bool allowReferenceBoxSkip;
    private readonly Instruction[] ops;
    private readonly Dictionary<Instruction, int> positions;
    private readonly Dictionary<Instruction, Instruction> skip = [];
    private readonly Dictionary<VariableDefinition, VariableDefinition> aliases = [];
    private readonly Dictionary<VariableDefinition, byte[]> typeKeys = [];
    private readonly HashSet<Instruction> incoming;
    private readonly ILookup<VariableDefinition, Instruction> uses;
    private readonly byte[] encoded;
    private readonly List<int> boundaries = [];
    private readonly ExceptionHandler handler;
    private readonly HashSet<TypeDefinition> loadedClasses = [];
    private bool hasThis;

    private CilReferenceCatch(MethodBody body, MethodDefinition? initializer, bool allowReferenceBoxSkip)
    {
        this.body = body;
        this.initializer = initializer;
        this.allowReferenceBoxSkip = allowReferenceBoxSkip;
        handler = body.ExceptionHandlers[0];
        ops = body.Instructions.ToArray();
        positions = ops.Select((op, i) => (op, i)).ToDictionary(x => x.op, x => x.i);
        uses = ops.Where(op => op.Operand is VariableDefinition).ToLookup(op => (VariableDefinition)op.Operand);
        incoming = ops.SelectMany(op => op.Operand switch { Instruction target => new[] { target }, Instruction[] targets => targets, _ => [] })
            .Append(ops[0]).Append(handler.HandlerStart).ToHashSet();
        encoded = CilBodyFingerprint.Describe(body.Method, body, boundaries);
    }

    internal static bool Same(MethodBody a, MethodBody b, MethodDefinition? initializer, bool allowReferenceBoxSkip = true)
    {
        if (a.Method != b.Method || !Ready(a) || !Ready(b)) return false;
        var left = new CilReferenceCatch(a, initializer, allowReferenceBoxSkip);
        var right = new CilReferenceCatch(b, initializer, allowReferenceBoxSkip);
        if (left.handler.CatchType.Resolve() is not { } type || right.handler.CatchType.Resolve() != type
            || !left.Prepare() || !right.Prepare()) return false;
        var mapped = new Dictionary<VariableDefinition, VariableDefinition>();
        var occupied = new HashSet<VariableDefinition>();
        var seen = new HashSet<(Instruction, Instruction)>();
        var work = new Queue<(Instruction, Instruction)>();
        work.Enqueue((left.ops[0], right.ops[0]));
        work.Enqueue((left.handler.HandlerStart, right.handler.HandlerStart));
        while (work.TryDequeue(out var pair))
        {
            if (left.Target(pair.Item1) is not { } x || right.Target(pair.Item2) is not { } y) return false;
            if (!seen.Add((x, y))) continue;
            if (seen.Count > 2L * (left.ops.Length + right.ops.Length) || x.OpCode != y.OpCode
                || left.Scope(x) != right.Scope(y) && !(allowReferenceBoxSkip && left.ScopeIndependent(x) && right.ScopeIndependent(y))) return false;
            if (x.Operand is VariableDefinition lv && y.Operand is VariableDefinition rv)
            {
                lv = left.aliases.GetValueOrDefault(lv) ?? lv;
                rv = right.aliases.GetValueOrDefault(rv) ?? rv;
                if (mapped.TryGetValue(lv, out var known)) { if (rv != known) return false; }
                else if (!occupied.Add(rv) || !left.TypeKey(lv).AsSpan().SequenceEqual(right.TypeKey(rv))) return false;
                else mapped.Add(lv, rv);
            }
            else if (x.Operand is not (Instruction or Instruction[]) && !left.Encoding(x).SequenceEqual(right.Encoding(y))) return false;
            var from = Edges(x);
            var to = Edges(y);
            if (from.Length != to.Length) return false;
            for (var i = 0; i < from.Length; i++) work.Enqueue((from[i], to[i]));
        }
        return true;

        static bool Ready(MethodBody b) => b.InitLocals && b.ExceptionHandlers is [
            {
                HandlerType: ExceptionHandlerType.Catch,
                HandlerStart: not null, HandlerEnd: not null, TryStart: not null, TryEnd: not null, CatchType: not null
            }]
            && !b.Variables.Any(v => v.IsPinned) && !b.Instructions.Any(op => op.OpCode.Code is Code.Localloc or Code.Jmp or Code.Calli
                or Code.Arglist or Code.Mkrefany or Code.Endfinally or Code.Endfilter or Code.Conv_I or Code.Conv_U or Code.Cpblk or Code.Initblk
                or Code.Ldloc_0 or Code.Ldloc_1 or Code.Ldloc_2 or Code.Ldloc_3 or Code.Stloc_0 or Code.Stloc_1 or Code.Stloc_2 or Code.Stloc_3
                || op.OpCode.OpCodeType == OpCodeType.Prefix && op.OpCode.Code != Code.Constrained)
            && CilStackTypes.Check(b.Method, b, requireEmptyLeave: true) == null;
    }

    private bool Prepare()
    {
        // 入口在首个条件分支前已经解析的普通类，后续 isinst 只检查对象。首次无保护的 this 读取也证明该次调用的接收者有效。
        var prefix = new HashSet<Instruction>();
        for (var at = ops[0]; at != null && prefix.Add(at) && Scope(at) == 0;)
        {
            if (at.OpCode.Code == Code.Ldtoken && at.Operand is TypeReference type && type is not (TypeSpecification or GenericParameter)
                && type.Resolve() is { IsClass: true, IsInterface: false, IsValueType: false, HasGenericParameters: false } known) loadedClasses.Add(known);
            if (at.OpCode.Code == Code.Ldarg_0 && at.Next is { OpCode.Code: Code.Ldfld, Operand: FieldReference field }
                && Scope(at.Next) == 0 && field.DeclaringType.Resolve() == body.Method.DeclaringType && !incoming.Contains(at.Next)) hasThis = true;
            at = at.OpCode.Code is Code.Br or Code.Br_S ? at.Operand as Instruction
                : at.OpCode.FlowControl is FlowControl.Next or FlowControl.Call ? at.Next : null;
        }
        if (ops.Any(op => op.OpCode.Code is Code.Starg or Code.Starg_S or Code.Ldarga or Code.Ldarga_S)) hasThis = false;
        foreach (var op in ops)
        {
            if (op.OpCode.Code == Code.Constrained && (op.Next?.OpCode.Code != Code.Callvirt || incoming.Contains(op.Next))) return false;
            if (allowReferenceBoxSkip && op.OpCode.Code == Code.Box && IsReferenceParameter(op.Operand)) skip.Add(op, op.Next);
            if (allowReferenceBoxSkip && op.OpCode.Code == Code.Ldtoken && IsReferenceParameter(op.Operand)
                && op.Next is { OpCode.Code: Code.Stloc, Operand: VariableDefinition handle } handleStore
                && !incoming.Contains(handleStore) && handle.VariableType.FullName == "System.RuntimeTypeHandle"
                && uses[handle].All(u => u == handleStore)) skip.Add(op, handleStore.Next);
            if (initializer != null && CilControlFlow.AfterEmptyOwnInitialization(op, body.Method, initializer, incoming) is { } after) skip.Add(op, after);
            if (op is not
                {
                    OpCode.Code: Code.Ldc_I4, Operand: int index, Next:
                    {
                        OpCode.Code: Code.Stloc, Operand: VariableDefinition tag,
                        Next: { OpCode.Code: Code.Br, Operand: Instruction head } jump
                    } store
                }
                || incoming.Contains(store) || incoming.Contains(jump)) continue;
            while (head.OpCode.Code == Code.Nop && head.Next != null) head = head.Next;
            if (head.OpCode.Code != Code.Ldloc || head.Operand != tag || head.Next is not { OpCode.Code: Code.Switch, Operand: Instruction[] table }
                || (uint)index >= (uint)table.Length || uses[tag].Any(use => use != head && use.OpCode.Code != Code.Stloc)) continue;
            skip.Add(op, table[index]);
        }
        // box T 是引用绑定上的恒等操作。只有所有目标用点均由同一赋值支配、而后源槽不再写入时才能复用源槽。
        foreach (var load in ops)
        {
            if (load is not
                {
                    OpCode.Code: Code.Ldloc, Operand: VariableDefinition source, Next:
                    {
                        OpCode.Code: Code.Box, Next:
                        { OpCode.Code: Code.Stloc, Operand: VariableDefinition target } store
                    } box
                }
                || !skip.ContainsKey(box) || incoming.Contains(box) || incoming.Contains(store) || source == target
                || !IsReferenceParameter(source.VariableType) || target.VariableType.MetadataType != MetadataType.Object
                || uses[source].Any(u => u.OpCode.Code is not (Code.Ldloc or Code.Stloc))
                || uses[target].Any(u => u != store && u.OpCode.Code != Code.Ldloc)) continue;
            var work = new Queue<(Instruction, bool)>();
            var seen = new HashSet<(Instruction, bool)>();
            work.Enqueue((ops[0], false)); work.Enqueue((handler.HandlerStart, false));
            while (work.TryDequeue(out var path))
            {
                if (Target(path.Item1) is not { } op) return false;
                if (!seen.Add((op, path.Item2))) continue;
                var same = path.Item2;
                if (op == store) same = true;
                else if (op.Operand == source && op.OpCode.Code == Code.Stloc) same = false;
                else if (op.Operand == target && !same) return false;
                foreach (var next in Edges(op)) work.Enqueue((next, same));
            }
            aliases.Add(target, source);
            skip.Add(load, store.Next);
        }
        return true;
    }

    private bool IsReferenceParameter(object? type) => type is GenericParameter { Position: 0, Type: GenericParameterType.Type } parameter
        && parameter.Owner is TypeReference owner && owner.Resolve() == body.Method.DeclaringType;

    private Instruction? Target(Instruction op)
    {
        for (var i = 0; i <= ops.Length; i++)
        {
            if (skip.TryGetValue(op, out var next)) op = next;
            else if (op.OpCode.Code == Code.Nop) op = op.Next;
            else if (op.OpCode.Code is Code.Br or Code.Br_S or Code.Leave or Code.Leave_S) op = (Instruction)op.Operand;
            else return op;
            if (op == null) return null;
        }
        return null;
    }

    private static Instruction[] Edges(Instruction op) => op.Operand switch
    {
        Instruction target => [op.Next, target],
        Instruction[] table => [op.Next, .. table],
        _ => op.OpCode.FlowControl is FlowControl.Throw or FlowControl.Return ? [] : [op.Next],
    };
    private int Scope(Instruction op)
    {
        var i = positions[op];
        return i >= positions[handler.TryStart] && i < positions[handler.TryEnd] ? 1
            : i >= positions[handler.HandlerStart] && i < positions[handler.HandlerEnd] ? 2 : 0;
    }
    private bool ScopeIndependent(Instruction op) => op.OpCode.Code is Code.Ldarg_0 or Code.Ldloc or Code.Ldloca or Code.Stloc
        or Code.Ldc_I4 or Code.Ldc_I4_0 or Code.Ldnull or Code.Ceq || op.OpCode.FlowControl == FlowControl.Cond_Branch
        || op.OpCode.Code == Code.Isinst && op.Operand is TypeReference type && type is not (TypeSpecification or GenericParameter)
            && loadedClasses.Contains(type.Resolve())
        || hasThis && op is
        {
            OpCode.Code: Code.Stfld, Operand: FieldReference field, Previous:
            {
                OpCode.Code: Code.Ldloc or Code.Ldnull,
                Previous.OpCode.Code: Code.Ldarg_0
            } value
        } && field.DeclaringType.Resolve() == body.Method.DeclaringType
            && !incoming.Contains(value) && !incoming.Contains(op);
    private ReadOnlySpan<byte> Encoding(Instruction op)
    {
        var i = positions[op];
        return encoded.AsSpan(boundaries[i], boundaries[i + 1] - boundaries[i]);
    }
    private byte[] TypeKey(VariableDefinition local)
    {
        if (typeKeys.TryGetValue(local, out var key)) return key;
        var descriptor = new MethodBody(body.Method);
        descriptor.Variables.Add(new VariableDefinition(local.VariableType));
        return typeKeys[local] = CilBodyFingerprint.Describe(body.Method, descriptor);
    }
}
