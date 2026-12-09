using Mono.Cecil;
using Mono.Cecil.Cil;

namespace Cpp2CS.Output;

/// <summary>供已独立检查的无 EH 方法比较控制流。原 CIL 仍用于写出和逐绑定核对。</summary>
public sealed class CilControlFlow
{
    private readonly MethodBody body;
    private readonly byte[] bytes;
    private readonly Dictionary<Instruction, (Instruction Source, int Position)> original;
    private readonly List<int> boundaries = [];
    private readonly Dictionary<Instruction, int> indices;

    private CilControlFlow(MethodBody body, Dictionary<Instruction, (Instruction Source, int Position)> original)
    {
        this.body = body;
        this.original = original;
        bytes = CilBodyFingerprint.Describe(body.Method, body, boundaries);
        indices = body.Instructions.Select((op, i) => (op, i)).ToDictionary(p => p.op, p => p.i);
    }

    public string? Difference(CilControlFlow other)
    {
        if (bytes.AsSpan().SequenceEqual(other.bytes)) return null;
        var (bisimilar, message) = OperationDifference(other);
        if (bisimilar) return null;
        return message ?? CilBodyFingerprint.Difference(body, other.body);
    }

    // 两侧沿相同分支逐条看，目标后的指令数变化不会掩盖真正不同的操作；无 EH 且局部签名一致时的有限双模拟即等价。
    private (bool Bisimilar, string? Message) OperationDifference(CilControlFlow other)
    {
        var sameShape = body.Method == other.body.Method
            && body.InitLocals == other.body.InitLocals
            && !body.HasExceptionHandlers && !other.body.HasExceptionHandlers
            && body.Variables.Count == other.body.Variables.Count
            && body.Variables.Zip(other.body.Variables)
                .All(p => p.First.IsPinned == p.Second.IsPinned && SameType(p.First.VariableType, p.Second.VariableType));
        var seen = new HashSet<(Instruction, Instruction)>();
        var work = new Queue<(Instruction, Instruction)>();
        work.Enqueue((body.Instructions[0], other.body.Instructions[0]));
        while (work.TryDequeue(out var pair))
        {
            var left = Resolve(pair.Item1);
            var right = Resolve(pair.Item2);
            if (!seen.Add((left, right))) continue;
            if ((long)seen.Count > 2L * (body.Instructions.Count + other.body.Instructions.Count)) return (false, null);
            var a = Edges(left);
            var b = Edges(right);
            if (left.OpCode != right.OpCode || a.Length != b.Length
                || left.Operand is not (Instruction or Instruction[]) && !Encoding(left).SequenceEqual(other.Encoding(right)))
                return (false, $"同一控制流路径上，基准{Location(left)}，见证{other.Location(right)}");
            for (var i = 0; i < a.Length; i++) work.Enqueue((a[i], b[i]));
        }
        return (sameShape, null);

        static Instruction Resolve(Instruction op) => op.OpCode == OpCodes.Br ? (Instruction)op.Operand : op;
        static Instruction[] Edges(Instruction op) => op.Operand switch
        {
            Instruction target => [op.Next, target],
            Instruction[] cases => [op.Next, ..cases],
            _ => op.OpCode.FlowControl is FlowControl.Return or FlowControl.Throw ? [] : [op.Next]
        };
    }

    private ReadOnlySpan<byte> Encoding(Instruction op)
    {
        var i = indices[op];
        return bytes.AsSpan(boundaries[i], boundaries[i + 1] - boundaries[i]);
    }

    private string Location(Instruction op)
    {
        var (source, position) = original[op];
        var operand = source.Operand switch
        {
            VariableDefinition v => $" V{v.Index} ({v.VariableType.FullName})",
            Instruction or Instruction[] or null => "",
            _ => $" {source.Operand}"
        };
        return $"原 CIL #{position + 1} {source.OpCode}{operand}";
    }

    internal static CilControlFlow? From(MethodBody source, IReadOnlySet<Instruction>? implicitNullThrows = null,
        MethodDefinition? emptyOwnInitializer = null, MethodDefinition? runClassConstructor = null)
    {
        if (source.HasExceptionHandlers || source.Instructions.Count == 0
            || source.Instructions.Any(op => op.OpCode.OpCodeType == OpCodeType.Prefix && op.OpCode.Code != Code.Constrained || op.OpCode.Code is Code.Jmp
                or Code.Ldloc_0 or Code.Ldloc_1 or Code.Ldloc_2 or Code.Ldloc_3 or Code.Stloc_0 or Code.Stloc_1 or Code.Stloc_2 or Code.Stloc_3))
            return null;

        var references = source.Instructions.Where(i => i.Operand is VariableDefinition).ToLookup(i => (VariableDefinition)i.Operand);
        var incoming = source.Instructions.SelectMany(i => i.Operand switch
            { Instruction target => new[] { target }, Instruction[] cases => cases, _ => [] }).ToHashSet();
        // constrained. 与唯一后继 callvirt 保持相邻，禁止跳到前缀之后。
        if (source.Instructions.Any(op => op.OpCode.Code == Code.Constrained && (op.Operand is not TypeReference
                || op.Next is not { OpCode.Code: Code.Callvirt } call || incoming.Contains(call)))) return null;
        var aliases = new Dictionary<Instruction, VariableDefinition>();
        var skippedCopies = new Dictionary<Instruction, Instruction>();
        var removable = new HashSet<VariableDefinition>();
        if (emptyOwnInitializer != null || runClassConstructor != null)
            foreach (var op in source.Instructions)
            {
                if (emptyOwnInitializer != null && AfterEmptyOwnInitialization(op, source.Method, emptyOwnInitializer, incoming) is { } after)
                    skippedCopies.Add(op, after);
                else if (runClassConstructor != null && AfterEmptyInterfaceInitialization(op, runClassConstructor, incoming) is { } afterInterface)
                    skippedCopies.Add(op, afterInterface);
            }
        foreach (var op in source.Instructions)
            if (!skippedCopies.ContainsKey(op) && op is { OpCode.Code: Code.Ldtoken, Next: { OpCode.Code: Code.Stloc,
                    Operand: VariableDefinition handle, Next: { } afterHandle } store }
                && !incoming.Contains(store) && !handle.IsPinned && handle.VariableType.FullName == "System.RuntimeTypeHandle"
                && references[handle].All(u => u == store))
            {
                skippedCopies.Add(op, afterHandle);
                removable.Add(handle);
            }
        FindReadOnlyFieldCopies(source, references, incoming, skippedCopies, aliases, removable);
        FindLocalCopies(source, references, incoming, skippedCopies, aliases, removable);
        var argumentCopies = FindArgumentCopies(source, references, incoming, skippedCopies, aliases, removable);
        var guards = implicitNullThrows == null || !source.InitLocals ? [] : CilImplicitNullGuard.Find(source, implicitNullThrows, skippedCopies, aliases);
        FindDominatedNullGuards(source, incoming, skippedCopies, aliases, guards);
        var labels = new Dictionary<Instruction, Instruction>();
        bool Transparent(Instruction op) => op.OpCode.Code is Code.Nop or Code.Br or Code.Br_S || guards.ContainsKey(op) || skippedCopies.ContainsKey(op);
        Instruction? Target(Instruction? op)
        {
            if (op == null || !Transparent(op)) return op;
            var path = new HashSet<Instruction>();
            while (op != null && Transparent(op))
            {
                if (labels.TryGetValue(op, out var known)) { op = known; break; }
                if (!path.Add(op)) return null;
                op = skippedCopies.TryGetValue(op, out var afterCopy) ? afterCopy : guards.TryGetValue(op, out var ready) ? ready
                    : op.OpCode.Code == Code.Nop ? op.Next : op.Operand as Instruction;
            }
            if (op != null) foreach (var step in path) labels.Add(step, op);
            return op;
        }

        var returns = new HashSet<Instruction>();
        // 取址、固定或动态分配栈存储可能使局部布局可观察，保留原返回槽。
        if (source.Method.ReturnType.MetadataType != MetadataType.Void && !source.Variables.Any(v => v.IsPinned)
            && !source.Instructions.Any(i => i.OpCode.Code == Code.Localloc))
        {
            var exactWidthReturn = source.Method.ReturnType.MetadataType is not (MetadataType.Boolean or MetadataType.Byte
                or MetadataType.SByte or MetadataType.Int16 or MetadataType.UInt16 or MetadataType.Char);
            var changed = true;
            while (changed)
            {
                changed = false;
                foreach (var local in source.Variables)
                {
                    if (!SameType(local.VariableType, source.Method.ReturnType)
                        || aliases.ContainsValue(local)
                        || references[local].Any(i => i.OpCode.Code is not (Code.Stloc or Code.Ldloc)))
                        continue;
                    foreach (var write in references[local].Where(i => i.OpCode.Code == Code.Stloc))
                    {
                        if (returns.Contains(write) || incoming.Contains(write) || skippedCopies.ContainsKey(write) || write.Previous is not { } value
                            || !exactWidthReturn && !(source.Method.ReturnType.MetadataType == MetadataType.Boolean
                                && (value.OpCode.Code is Code.Ldc_I4_0 or Code.Ldc_I4_1 || value.OpCode.Code == Code.Ldc_I4 && value.Operand is 0 or 1))
                            || Target(write.Next) is not { OpCode.Code: Code.Ldloc } read || !ReferenceEquals(read.Operand, local)
                            || aliases.ContainsKey(read)
                            || Target(read.Next) is not { } afterRead
                            || afterRead.OpCode.Code != Code.Ret && !returns.Contains(afterRead)) continue;
                        returns.Add(write);
                        removable.Add(local);
                        changed = true;
                    }
                }
            }
        }

        // 按相同的后继顺序重排真实操作。忽略纯跳转链；遇到纯跳转环或未知出口时保留严格比较。
        if (Target(source.Instructions[0]) is not { } first) return null;
        var order = new List<Instruction>();
        var next = new Dictionary<Instruction, Instruction>();
        var copies = new Dictionary<Instruction, Instruction>();
        var work = new Stack<Instruction>();
        work.Push(first);
        while (work.TryPop(out var op))
        {
            if (copies.ContainsKey(op)) continue;
            var copy = Instruction.Create(OpCodes.Nop);
            copies.Add(op, copy);
            order.Add(op);
            copy.OpCode = returns.Contains(op) ? OpCodes.Ret : argumentCopies.ContainsKey(op) ? OpCodes.Ldarg : op.OpCode;
            if (copy.OpCode.Code is Code.Ret or Code.Throw) continue;
            if (op.OpCode.FlowControl == FlowControl.Cond_Branch)
            {
                var targets = op.Operand switch { Instruction target => new[] { target }, Instruction[] cases => cases, _ => null };
                if (targets == null) return null;
                foreach (var target in targets.Reverse())
                {
                    if (Target(target) is not { } actual) return null;
                    work.Push(actual);
                }
            }
            else if (op.OpCode.Code != Code.Constrained && op.OpCode.FlowControl is not (FlowControl.Next or FlowControl.Call)) return null;
            if (Target(op.Next) is not { } fallthrough) return null;
            next.Add(op, fallthrough);
            work.Push(fallthrough);
        }

        var result = new MethodBody(source.Method) { InitLocals = source.InitLocals };
        var used = order.Where(i => !returns.Contains(i) && !argumentCopies.ContainsKey(i) && i.Operand is VariableDefinition)
            .Select(i => aliases.GetValueOrDefault(i) ?? (VariableDefinition)i.Operand).ToHashSet();
        var variables = new Dictionary<VariableDefinition, VariableDefinition>();
        if (!source.Variables.Any(v => v.IsPinned))
        {
            foreach (var op in order)
                if (!returns.Contains(op) && !argumentCopies.ContainsKey(op) && op.Operand is VariableDefinition raw)
                {
                    var original = aliases.GetValueOrDefault(op) ?? raw;
                    if (!variables.ContainsKey(original))
                    {
                        var local = new VariableDefinition(original.VariableType);
                        variables.Add(original, local);
                        result.Variables.Add(local);
                    }
                }
        }
        else
        {
            foreach (var original in source.Variables)
                if (!removable.Contains(original) || used.Contains(original))
                {
                    var local = new VariableDefinition(original.VariableType);
                    variables.Add(original, local);
                    result.Variables.Add(local);
                }
        }
        for (var i = 0; i < order.Count; ++i)
        {
            var op = order[i];
            var copy = copies[op];
            if (!returns.Contains(op))
                copy.Operand = op.Operand switch
                {
                    Instruction target => copies[Target(target)!],
                    Instruction[] cases => cases.Select(t => copies[Target(t)!]).ToArray(),
                    VariableDefinition when argumentCopies.TryGetValue(op, out var parameter) => parameter,
                    VariableDefinition local => variables[aliases.GetValueOrDefault(op) ?? local],
                    _ => op.Operand
                };
            result.Instructions.Add(copy);
            if (next.TryGetValue(op, out var fallthrough) && (i + 1 == order.Count || order[i + 1] != fallthrough))
                result.Instructions.Add(Instruction.Create(OpCodes.Br, copies[fallthrough]));
        }
        var positions = source.Instructions.Select((op, i) => (op, i)).Where(p => copies.ContainsKey(p.op))
            .ToDictionary(p => copies[p.op], p => (p.op, p.i));
        return new(result, positions);
    }

    // 当前值类型已经有可用的 this，元数据和原生登记同时排除了静态字段和 .cctor。
    internal static Instruction? AfterEmptyOwnInitialization(Instruction op, MethodDefinition method, MethodDefinition initializer,
        HashSet<Instruction> incoming)
    {
        if (op is not { OpCode.Code: Code.Ldtoken, Operand: GenericInstanceType owner, Next:
                { OpCode.Code: Code.Call, Operand: MethodReference run, Next: { } next } call }
            || incoming.Contains(call) || run.Resolve() != initializer || owner.ElementType.Resolve() != method.DeclaringType
            || owner.GenericArguments.Count != method.DeclaringType.GenericParameters.Count) return null;
        for (var i = 0; i < owner.GenericArguments.Count; i++)
            if (owner.GenericArguments[i] is not GenericParameter { Type: GenericParameterType.Type, Owner: TypeReference declared } t
                || t.Position != i || declared.Resolve() != method.DeclaringType) return null;
        return next;
    }

    // 无静态字段与 .cctor 的接口调用 RuntimeHelpers.RunClassConstructor 无副作用。
    private static Instruction? AfterEmptyInterfaceInitialization(Instruction op, MethodDefinition runClassConstructor, HashSet<Instruction> incoming)
    {
        if (op is not { OpCode.Code: Code.Ldtoken, Operand: TypeReference typeRef, Next:
                { OpCode.Code: Code.Call, Operand: MethodReference run, Next: { } next } call }
            || incoming.Contains(call) || run.Resolve() != runClassConstructor) return null;
        var resolved = typeRef is GenericInstanceType git ? git.ElementType.Resolve() : typeRef.Resolve();
        if (resolved is not { IsInterface: true } || resolved.Fields.Any(f => f.IsStatic)
            || resolved.Methods.Any(m => m.IsConstructor && m.IsStatic)) return null;
        return next;
    }

    // 按值参数从未被写入或取址时，可在原读取处直接加载。只接受单入口直线上的单一使用。
    private static Dictionary<Instruction, ParameterDefinition> FindArgumentCopies(MethodBody body,
        ILookup<VariableDefinition, Instruction> references, HashSet<Instruction> incoming,
        Dictionary<Instruction, Instruction> skipped, Dictionary<Instruction, VariableDefinition> aliases,
        HashSet<VariableDefinition> removable)
    {
        var result = new Dictionary<Instruction, ParameterDefinition>();
        if (body.Variables.Any(v => v.IsPinned) || body.Instructions.Any(i => i.OpCode.Code is
            Code.Localloc or Code.Arglist or Code.Conv_I or Code.Conv_U or Code.Cpblk or Code.Initblk or Code.Mkrefany)) return result;
        var addressable = body.Instructions.Where(i => i.OpCode.Code is Code.Starg or Code.Starg_S or Code.Ldarga or Code.Ldarga_S)
            .Select(i => i.Operand).ToHashSet();
        foreach (var read in body.Instructions)
        {
            if (read is not { OpCode.Code: Code.Ldarg, Operand: ParameterDefinition parameter,
                Next: { OpCode.Code: Code.Stloc, Operand: VariableDefinition local, Next: { } next } write }
                || parameter.ParameterType is ByReferenceType or PointerType || parameter.ParameterType != local.VariableType
                || incoming.Contains(write) || removable.Contains(local) || aliases.ContainsValue(local)) continue;
            var uses = references[local].Where(i => i != write).ToArray();
            if (uses.Length == 0)
            {
                skipped.Add(read, next);
                removable.Add(local);
                continue;
            }
            if (addressable.Contains(parameter) || uses.Any(u => u.OpCode.Code != Code.Ldloc || aliases.ContainsKey(u))) continue;
            if (uses is [var singleUse])
            {
                var cursor = next;
                while (cursor != singleUse && !incoming.Contains(cursor) && cursor.OpCode.FlowControl is FlowControl.Next or FlowControl.Call
                    && cursor.Next != null) cursor = cursor.Next;
                if (cursor == singleUse && !incoming.Contains(singleUse))
                {
                    skipped.Add(read, next);
                    result.Add(singleUse, parameter);
                    removable.Add(local);
                    continue;
                }
            }
            if (references[local].Count() == uses.Length + 1 && !aliases.ContainsValue(local)
                && DominatesAll(body, skipped, write, uses))
            {
                skipped.Add(read, next);
                foreach (var u in uses) result.Add(u, parameter);
                removable.Add(local);
            }
        }
        return result;

        static bool DominatesAll(MethodBody body, Dictionary<Instruction, Instruction> skipped, Instruction write, Instruction[] uses)
        {
            var preds = SkippedPredecessors(body, skipped);
            var pending = new Stack<Instruction>(uses);
            var seen = new HashSet<Instruction>();
            while (pending.TryPop(out var op))
            {
                if (!seen.Add(op)) continue;
                if (op == body.Instructions[0] || !preds.Contains(op)) return false;
                foreach (var before in preds[op])
                    if (before != write) pending.Push(before);
            }
            return true;
        }
    }

    // 未取址的同类型局部按值复制。每次使用都须证明全部来路经过该复制，且其后源槽没有再写入。
    private static void FindLocalCopies(MethodBody body, ILookup<VariableDefinition, Instruction> references,
        HashSet<Instruction> incoming, Dictionary<Instruction, Instruction> skipped, Dictionary<Instruction, VariableDefinition> aliases,
        HashSet<VariableDefinition> removable)
    {
        if (body.Variables.Any(v => v.IsPinned) || body.Instructions.Any(op => op.OpCode.Code == Code.Localloc)) return;
        var predecessors = body.Instructions.SelectMany(op => Successors(op).Select(to => (to, op))).ToLookup(edge => edge.to, edge => edge.op);
        var roots = new HashSet<VariableDefinition>();
        foreach (var read in body.Instructions)
        {
            if (read is not { OpCode.Code: Code.Ldloc, Operand: VariableDefinition original, Next: { OpCode.Code: Code.Stloc,
                    Operand: VariableDefinition target, Next: { } next } write } || incoming.Contains(write)
                || roots.Contains(target)) continue;
            var source = aliases.GetValueOrDefault(read) ?? original;
            if (source == target || source.VariableType != target.VariableType
                || references[source].Any(i => i.OpCode.Code is not (Code.Stloc or Code.Ldloc))) continue;
            var uses = references[target].Where(i => i != write).ToArray();
            if (uses.Length == 0 || uses.Any(i => i.OpCode.Code != Code.Ldloc) || !SameValue(uses, source, write)) continue;
            skipped.Add(read, next);
            foreach (var use in uses) aliases.Add(use, source);
            removable.Add(target);
            roots.Add(source);
        }

        bool SameValue(Instruction[] uses, VariableDefinition source, Instruction write)
        {
            var pending = new Stack<Instruction>(uses);
            var seen = new HashSet<Instruction>();
            while (pending.TryPop(out var op))
            {
                if (!seen.Add(op)) continue;
                if (op == body.Instructions[0] || !predecessors.Contains(op)) return false;
                foreach (var before in predecessors[op])
                {
                    if (before == write) continue;
                    if (before.OpCode.Code == Code.Stloc && before.Operand == source) return false;
                    pending.Push(before);
                }
            }
            return true;
        }

        static IEnumerable<Instruction> Successors(Instruction op)
        {
            if (op.Operand is Instruction one) yield return one;
            if (op.Operand is Instruction[] many) foreach (var branch in many) yield return branch;
            if (op.Next != null && (op.OpCode.FlowControl is FlowControl.Next or FlowControl.Call or FlowControl.Cond_Branch
                || op.OpCode.Code == Code.Constrained))
                yield return op.Next;
        }
    }

    // 非构造函数中，沿纯控制流路径再次读取同一 this 的 InitOnly 实例字段与前一次快照等价。
    private static void FindReadOnlyFieldCopies(MethodBody body, ILookup<VariableDefinition, Instruction> references,
        HashSet<Instruction> incoming, Dictionary<Instruction, Instruction> skipped, Dictionary<Instruction, VariableDefinition> aliases,
        HashSet<VariableDefinition> removable)
    {
        if (body.Method.IsConstructor || !body.Method.HasThis || body.Variables.Any(v => v.IsPinned)
            || body.Instructions.Any(op => op.OpCode.Code == Code.Localloc
                || op.OpCode.Code is Code.Starg or Code.Starg_S or Code.Ldarga or Code.Ldarga_S
                    && (op.Operand == null || ReferenceEquals(op.Operand, body.ThisParameter)))) return;

        var loads = new List<(Instruction Read, FieldDefinition Field, Instruction Write, VariableDefinition Local, Instruction Next)>();
        foreach (var read in body.Instructions)
        {
            if (read is not { OpCode.Code: Code.Ldarg_0,
                    Next: { OpCode.Code: Code.Ldfld, Operand: FieldReference fieldRef,
                        Next: { OpCode.Code: Code.Stloc, Operand: VariableDefinition local, Next: { } next } write } load }
                || skipped.ContainsKey(read) || incoming.Contains(load) || incoming.Contains(write)
                || removable.Contains(local) || ResolveField(fieldRef) is not { IsStatic: false } field
                || field.FieldType is RequiredModifierType
                || references[local].Any(i => i.OpCode.Code is not (Code.Stloc or Code.Ldloc))) continue;
            loads.Add((read, field, write, local, next));
        }
        if (loads.Count < 2) return;

        var predecessors = SkippedPredecessors(body, skipped);
        var roots = new HashSet<VariableDefinition>();
        foreach (var second in loads)
        {
            if (roots.Contains(second.Local) || removable.Contains(second.Local) || skipped.ContainsKey(second.Read)) continue;
            var uses = references[second.Local].Where(i => i != second.Write).ToArray();
            if (uses.Length == 0 || uses.Any(i => i.OpCode.Code != Code.Ldloc || aliases.ContainsKey(i))) continue;
            var earlier = loads.FirstOrDefault(first => first.Read != second.Read && first.Field == second.Field
                && first.Local != second.Local && SameType(first.Local.VariableType, second.Local.VariableType)
                && !removable.Contains(first.Local) && !skipped.ContainsKey(first.Read)
                && DominatedWithoutSideEffects(second.Read, first.Write, first.Local)
                && UnmodifiedAfter(uses, first.Local, second.Write));
            if (earlier.Read == null) continue;
            skipped.Add(second.Read, second.Next);
            foreach (var use in uses) aliases.Add(use, earlier.Local);
            removable.Add(second.Local);
            roots.Add(earlier.Local);
            predecessors = SkippedPredecessors(body, skipped);
        }

        bool DominatedWithoutSideEffects(Instruction target, Instruction write, VariableDefinition source)
        {
            var pending = new Stack<Instruction>();
            pending.Push(target);
            var seen = new HashSet<Instruction>();
            while (pending.TryPop(out var op))
            {
                if (!seen.Add(op)) continue;
                if (op == body.Instructions[0] || !predecessors.Contains(op)) return false;
                foreach (var before in predecessors[op])
                {
                    if (before == write) continue;
                    if (!skipped.ContainsKey(before) && !PureBetweenReadOnlyLoads(before, source)) return false;
                    pending.Push(before);
                }
            }
            return true;
        }

        bool UnmodifiedAfter(Instruction[] uses, VariableDefinition source, Instruction write)
        {
            var pending = new Stack<Instruction>(uses);
            var seen = new HashSet<Instruction>();
            while (pending.TryPop(out var op))
            {
                if (!seen.Add(op)) continue;
                if (op == body.Instructions[0] || !predecessors.Contains(op)) return false;
                foreach (var before in predecessors[op])
                {
                    if (before == write) continue;
                    if (before.OpCode.Code == Code.Stloc && before.Operand == source) return false;
                    pending.Push(before);
                }
            }
            return true;
        }

        static FieldDefinition? ResolveField(FieldReference fieldRef)
        {
            if (fieldRef is FieldDefinition def) return def;
            var owner = fieldRef.DeclaringType is GenericInstanceType git ? git.ElementType.Resolve() : fieldRef.DeclaringType?.Resolve();
            var matches = owner?.Fields.Where(f => f.Name == fieldRef.Name).Take(2).ToArray();
            return matches is [var single] ? single : fieldRef.Resolve();
        }

        static bool PureBetweenReadOnlyLoads(Instruction op, VariableDefinition source)
        {
            if (op.OpCode.Code is Code.Stloc or Code.Stloc_S && op.Operand == source) return false;
            return op.OpCode.FlowControl is FlowControl.Branch or FlowControl.Cond_Branch
                || op.OpCode.Code is Code.Nop or Code.Ldarg_0 or Code.Ldarg_1 or Code.Ldarg_2 or Code.Ldarg_3 or Code.Ldarg or Code.Ldarg_S
                    or Code.Ldloc or Code.Ldloc_S or Code.Stloc or Code.Stloc_S or Code.Ldnull or Code.Dup or Code.Pop
                    or Code.Ldc_I4 or Code.Ldc_I4_S or Code.Ldc_I4_M1 or Code.Ldc_I4_0 or Code.Ldc_I4_1 or Code.Ldc_I4_2 or Code.Ldc_I4_3
                    or Code.Ldc_I4_4 or Code.Ldc_I4_5 or Code.Ldc_I4_6 or Code.Ldc_I4_7 or Code.Ldc_I4_8 or Code.Ldc_I8 or Code.Ldc_R4 or Code.Ldc_R8
                    or Code.Ldfld or Code.Ldsfld or Code.Ldlen or Code.Ldtoken
                    or Code.Ceq or Code.Cgt or Code.Cgt_Un or Code.Clt or Code.Clt_Un
                    or Code.Add or Code.Sub or Code.Mul or Code.And or Code.Or or Code.Xor or Code.Not or Code.Neg or Code.Shl or Code.Shr or Code.Shr_Un
                    or Code.Conv_I1 or Code.Conv_I2 or Code.Conv_I4 or Code.Conv_I8 or Code.Conv_U1 or Code.Conv_U2 or Code.Conv_U4 or Code.Conv_U8
                    or Code.Conv_R4 or Code.Conv_R8 or Code.Conv_R_Un;
        }
    }

    // 所有来路均已通过同一未改写引用局部的非空分支时，后续重复判空分支不可达，可直接进入非空后继。
    private static void FindDominatedNullGuards(MethodBody body, HashSet<Instruction> incoming,
        Dictionary<Instruction, Instruction> skipped, Dictionary<Instruction, VariableDefinition> aliases,
        Dictionary<Instruction, Instruction> guards)
    {
        var addressed = body.Instructions.Where(i => i.OpCode.Code is Code.Ldloca or Code.Ldloca_S)
            .Select(i => i.Operand).ToHashSet();
        var checks = new List<(Instruction Guard, VariableDefinition Local, Instruction Branch, Instruction NonNull)>();
        foreach (var guard in body.Instructions)
        {
            if (skipped.ContainsKey(guard) || guard.OpCode.Code is not (Code.Ldloc or Code.Ldloc_S)
                || guard.Operand is not VariableDefinition raw) continue;
            var local = aliases.GetValueOrDefault(guard) ?? raw;
            if (addressed.Contains(local) || local.VariableType.IsValueType
                || local.VariableType.MetadataType is not (MetadataType.Class or MetadataType.Object or MetadataType.String
                    or MetadataType.Array or MetadataType.GenericInstance)
                || guard.Next is not { OpCode.Code: Code.Ldnull, Next: { OpCode.Code: Code.Ceq, Next: { } afterCeq } ceq } nil
                || incoming.Contains(nil) || incoming.Contains(ceq) || incoming.Contains(afterCeq)) continue;
            var inverted = false;
            var branch = afterCeq;
            if (afterCeq is { OpCode.Code: Code.Ldc_I4_0, Next: { OpCode.Code: Code.Ceq, Next: { } nextBranch } inv }
                && !incoming.Contains(inv) && !incoming.Contains(nextBranch))
            {
                inverted = true;
                branch = nextBranch;
            }
            if (branch.OpCode.Code is not (Code.Brtrue or Code.Brtrue_S or Code.Brfalse or Code.Brfalse_S)
                || branch.Operand is not Instruction taken || branch.Next == null) continue;
            var nullTaken = (branch.OpCode.Code is Code.Brtrue or Code.Brtrue_S) ^ inverted;
            var nonNull = nullTaken ? branch.Next : taken;
            var onNull = nullTaken ? taken : branch.Next;
            if (nonNull == onNull) continue;
            checks.Add((guard, local, branch, nonNull));
        }
        if (checks.Count < 2) return;

        var predecessors = SkippedPredecessors(body, skipped);
        var proving = new HashSet<Instruction>();
        foreach (var check in checks)
        {
            if (guards.ContainsKey(check.Guard) || proving.Contains(check.Branch)) continue;
            var witnesses = checks.Where(other => other.Branch != check.Branch && other.Local == check.Local
                && !guards.ContainsKey(other.Guard)).ToArray();
            if (witnesses.Length == 0) continue;
            var edges = witnesses.Select(w => (w.Branch, w.NonNull)).ToHashSet();
            var used = new HashSet<Instruction>();
            if (!DominatedByNonNull(check.Guard, check.Local, edges, used)) continue;
            guards.Add(check.Guard, check.NonNull);
            proving.UnionWith(used);
        }

        bool DominatedByNonNull(Instruction target, VariableDefinition local, HashSet<(Instruction Branch, Instruction NonNull)> edges,
            HashSet<Instruction> used)
        {
            var pending = new Stack<Instruction>();
            pending.Push(target);
            var seen = new HashSet<Instruction>();
            while (pending.TryPop(out var op))
            {
                if (!seen.Add(op)) continue;
                if (op == body.Instructions[0] || !predecessors.Contains(op)) return false;
                foreach (var before in predecessors[op])
                {
                    if (edges.Contains((before, op))) { used.Add(before); continue; }
                    if (before.OpCode.Code is Code.Stloc or Code.Stloc_S && before.Operand == local) return false;
                    pending.Push(before);
                }
            }
            return true;
        }
    }

    private static bool SameType(TypeReference a, TypeReference b) =>
        ReferenceEquals(a, b) || a.FullName == b.FullName && a.Scope?.Name == b.Scope?.Name;

    private static ILookup<Instruction, Instruction> SkippedPredecessors(MethodBody body, Dictionary<Instruction, Instruction> skipped)
    {
        var reachable = new HashSet<Instruction>();
        var work = new Stack<Instruction>();
        work.Push(body.Instructions[0]);
        while (work.TryPop(out var op))
            if (reachable.Add(op))
                foreach (var next in Edges(op)) work.Push(next);
        return reachable.SelectMany(op => Edges(op).Select(to => (to, op))).ToLookup(edge => edge.to, edge => edge.op);

        IEnumerable<Instruction> Edges(Instruction op)
        {
            if (skipped.TryGetValue(op, out var after)) { yield return after; yield break; }
            if (op.Operand is Instruction one) yield return one;
            if (op.Operand is Instruction[] many) foreach (var branch in many) yield return branch;
            if (op.Next != null && (op.OpCode.FlowControl is FlowControl.Next or FlowControl.Call or FlowControl.Cond_Branch
                || op.OpCode.Code == Code.Constrained))
                yield return op.Next;
        }
    }
}
