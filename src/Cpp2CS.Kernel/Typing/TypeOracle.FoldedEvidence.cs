using System.Reflection;
using Cpp2CS.Facts;
using Cpp2CS.Ir;
using Cpp2CS.Machine.Flow;
using Cpp2CS.Machine.Ssa;
using Cpp2CS.Recovery.Calls;
using Cpp2CS.Recovery.Memory;
using Cpp2CS.Recovery.Runtime;
using Cpp2CS.Recovery.Values;

namespace Cpp2CS.Recovery.Typing;

// 折叠调用的证据：构造结果的去向、对象与类是否已初始化、栈槽内容、返回值的用途与读宽。
public sealed partial class TypeOracle
{
    private HashSet<Variable>? observedVars;
    private Dictionary<Variable, List<Stmt>>? varUsers;

    private static bool ValueConstructor(MethodRef candidate) =>
        candidate.Method is { Name: ".ctor", IsStatic: false, Owner.IsValueType: true };

    /// <summary>两个值类型是同一个，或一个只包着另一个（表示链上的两层）。</summary>
    private bool Interchangeable(TypeRef a, TypeRef b) => SameOrInside(a, b) || Inside(b, a) is not null;

    // IL2CPP 对按值传递的结构体可能只复制栈上的位或把栈槽地址传给下一个调用。每条原样流入的路径独立约束构造类型。
    private IEnumerable<(DefinitionRef Type, bool Whole)> ConstructedCopyTypes(Call call, MethodRef[] candidates, IReadOnlyList<Sym> inputs)
    {
        var writes = call.Memory.Where(m => m.Write && m.Value == -1).ToArray();
        var promoted = writes is [var write] && WholeCell(write)
            && !call.Memory.Any(m => m.Write && m.Cell == write.Cell && m.Value != -1)
            && memory.Cells.FirstOrDefault(c => c.Storage == write.Cell) is { Promoted: true } cell
            && Array.IndexOf(call.Results, write.Cell) is (>= 0 and var position)
            && call.Defines[position] is { } result
            && values.Of(result) is OutSym { Argument: -1 } output && ReferenceEquals(output.Site, call)
            && output.Width == cell.Size * 8
            ? (cell, result, output)
            : ((Cell, Variable, OutSym)?)null;

        if (promoted is not { } p)
        {
            foreach (var expected in UnpromotedFrameConstructedTypes(call, candidates, inputs))
                yield return (expected, true);
            yield break;
        }

        var (promotedCell, promotedResult, promotedOutput) = p;
        var storageType = promotedCell.Space.Kind switch
        {
            LocalKind.Argument => Parameter(promotedCell.Space.Argument),
            LocalKind.Result => ReturnType,
            _ => promotedCell.Space.Element,
        };
        if (promotedCell.Start == 0 && Known(storageType, promotedCell.Size) is { } storage) yield return (storage, true);

        // 只沿等宽 SSA 复制与整槽取址传递身份。重解释即使在符号化后仍是同一段位，也不能据此认定类型。
        var pending = new Stack<Variable>();
        var seen = new HashSet<Variable>();
        pending.Push(promotedResult);
        while (pending.TryPop(out var variable))
        {
            if (!seen.Add(variable) || !varUsers!.TryGetValue(variable, out var users)) continue;
            bool Whole(Expr? expression) => expression is Use use && use.Variable == variable && use.Width == promotedOutput.Width;
            bool ReadsWhole(Call other, int value) =>
                other.Memory.Where(m => !m.Write && m.Value == value).ToArray() is [var read] && WholeCell(read)
                && other.ArgumentIndex(read.Cell) is >= 0 and var index && Whole(other.Arguments[index])
                && ReferenceEquals(values.CellContent(other, value, values.Arguments(other), write: false), promotedOutput);
            bool ReferencesWhole(Call other, MachineValue argument, IReadOnlyList<Sym> otherArgs)
            {
                if (PointerStorage(argument) is not { } ptrReg) return false;
                if (values.CapturedInput(other, ptrReg, otherArgs) is not { } ptrSym) return false;
                var resolvedPtr = SymTable.Resolve(values.Syms.Slice(ptrSym, 0, Abi.DataLayout.PointerBits));
                if (resolvedPtr is not LocalSym loc || loc.Space != promotedCell.Space || loc.Offset != promotedCell.Start) return false;
                var accesses = other.Memory.Where(m => m.Cell == promotedCell.Storage && m.Value == argument.Index).ToArray();
                if (accesses.Length == 0) return false;
                return ReferenceEquals(values.CellContent(other, argument.Index, otherArgs, write: false), promotedOutput);
            }
            foreach (var user in users)
            {
                switch (user)
                {
                    case Define copy when Whole(copy.Value) && copy.Target.Width == promotedOutput.Width
                        && ReferenceEquals(values.Of(copy.Target), promotedOutput):
                        pending.Push(copy.Target);
                        break;
                    case Store store when Whole(store.Value):
                        if (Locate(values.Operands(store)[0], promotedOutput.Width) is { } place && Destination(place) is { } field) yield return (field, true);
                        break;
                    case Return ret when Whole(ret.Value) || ret.Pieces is [{ Offset: 0 } piece] && Whole(piece.Value):
                        if (Known(ReturnType, promotedCell.Size) is { } returned) yield return (returned, true);
                        break;
                    case Call { Op: { } op } runtime when shapes(runtime).IsRuntime && runtime.Memory.Any(m => !m.Write):
                        // 装箱等操作由运行时合同给出指针所指的完整类型和逻辑值编号。
                        var runtimeInputs = values.Arguments(runtime).Take(runtime.OriginalArgumentCount).ToArray();
                        foreach (var input in RuntimeOps.Of(op.Kind)?.Inputs?.Invoke(runtime, runtimeInputs, this) ?? [])
                            if (input.Kind == RuntimeInputKind.Pointee && input.Low == 0
                                && (input.Width == 0 || input.Width == promotedOutput.Width) && ReadsWhole(runtime, input.Pointee)
                                && Known(input.Type, promotedCell.Size) is { } pointee) yield return (pointee, true);
                        break;
                    case Call other when !ReferenceEquals(other, call):
                        if (shapes(other) is not { IsFolded: false, Signature: { } signature } shape
                            || TryKnownCallee(other, shape) is not { } callee) break;
                        var otherArgs = values.Arguments(other);
                        foreach (var argument in signature.Arguments)
                        {
                            if (argument.Size != promotedCell.Size && argument.Transfer != Transfer.Reference) continue;
                            if (argument.Pieces.All(piece => shape.Unused.Contains(piece.Register))) continue;
                            if (argument.Transfer == Transfer.Reference)
                            {
                                if (!ReferencesWhole(other, argument, otherArgs)) continue;
                            }
                            else if (argument.Index < 0) continue;
                            else if (argument.Transfer == Transfer.Copy)
                            {
                                if (!ReadsWhole(other, argument.Index)) continue;
                            }
                            else if (argument.Transfer != Transfer.Value || argument.Pieces is not [{ Offset: 0 } part]
                                || part.Width != promotedOutput.Width || other.ArgumentIndex(part.Register) is not (>= 0 and var slot)
                                || !Whole(other.Arguments[slot])) continue;
                            var rawType = ArgumentType(other, callee, argument.Index);
                            if (argument.Transfer == Transfer.Reference && rawType is ByRefRef byRef) rawType = byRef.Element;
                            if (Known(rawType, promotedCell.Size) is { } expected) yield return (expected, true);
                        }
                        break;
                }
            }
        }

        // 大结构体按段搬进同一个位置：各段恰好铺满它、合起来就是整个值时，与一次整值写入相同。
        // 每一段都由完整的字段组成时，也可能是逐个字段抄进另一种结构体，不算整值写入。
        foreach (var store in PartialStores(promotedOutput))
            if (StoreGroupOf(store) is { } group && ReferenceEquals(group.Members[0], store) && ReferenceEquals(SymTable.Resolve(group.Value), promotedOutput)
                && Destination(group.Target) is { } moved) yield return (moved, group.Members.Any(m => values.Operands(m)[1] is SliceSym part
                    && types.Fields(moved).Any(f => Inner(f, part.Low) || Inner(f, part.Low + part.Width))));
        static bool Inner(ValueProjection field, int bit) => field.Bit < bit && bit < field.Bit + field.Width;

        // 写入位置的类型能作证：由字段、签名或分配点给出，不是从用途推断的栈槽；同一段字节也没有别的解释。
        DefinitionRef? Destination(Location place) => place.Path.All(Separate) && (place.Kind != LocationKind.Local
            || place.Base is LocalSym { Space: { Element: not null } or { Kind: LocalKind.Argument } }) ? Known(place.Type, promotedCell.Size) : null;
        DefinitionRef? Known(TypeRef? type, int expectedSize) => type is DefinitionRef definition && types.Kind(type) == TypeKind.Struct
            && types.Size(type) == expectedSize && NonOverlappingLayout(type) ? definition : null;

        static bool WholeCell(CellAccess access) => access.ValueBit == 0 && access.CellBit == 0
            && access.Width == access.ValueWidth && access.Width == access.Cell.Width;
    }

    /// <summary>把 whole 的一段写进内存的各条语句。</summary>
    private IReadOnlyList<Store> PartialStores(Sym whole)
    {
        if (partialStores is null)
        {
            partialStores = [];
            foreach (var store in values.Function.Blocks.SelectMany(b => b.Statements).OfType<Store>())
                if (values.Operands(store) is [_, SliceSym part, ..])
                {
                    var source = SymTable.Resolve(part.Base);
                    if (!partialStores.TryGetValue(source, out var stores)) partialStores[source] = stores = [];
                    stores.Add(store);
                }
        }
        return partialStores.GetValueOrDefault(whole) ?? [];
    }

    private Dictionary<Sym, List<Store>>? partialStores;

    // 针对没有提升的局部帧槽：仅在同一基本块内、整槽等宽且无重叠写或重解释时，从后继已知调用的参数类型推断构造类型。
    private IEnumerable<DefinitionRef> UnpromotedFrameConstructedTypes(Call call, MethodRef[] candidates, IReadOnlyList<Sym> inputs)
    {
        var valueCtors = candidates.Where(ValueConstructor).ToArray();
        if (valueCtors.Length == 0) yield break;
        Storage? commonThisReg = null;
        var commonSize = -1;
        foreach (var ctor in valueCtors)
        {
            if (Abi.Machine(ctor, out _) is not { This: { } self } || PointerStorage(self) is not { } reg) yield break;
            var size = types.Size(ctor.DeclaringType);
            if (size <= 0) yield break;
            if (commonThisReg is null) { commonThisReg = reg; commonSize = size; }
            else if (commonThisReg != reg || commonSize != size) yield break;
        }
        if (commonThisReg is not { } thisReg) yield break;
        if (values.CapturedInput(call, thisReg, inputs) is not { } rawThis) yield break;
        if (SymTable.Resolve(values.Syms.Slice(rawThis, 0, Abi.DataLayout.PointerBits)) is not LocalSym { Space.Kind: LocalKind.Frame, Offset: var slotOffset })
            yield break;

        var block = values.BlockOf(call);
        var start = block.Statements.IndexOf(call);
        if (start < 0) yield break;
        var slotBits = commonSize * 8;

        bool TryFrameOffset(Sym sym, out long off)
        {
            sym = SymTable.Resolve(sym);
            if (sym is LocalSym { Space.Kind: LocalKind.Frame, Offset: var direct }) { off = direct; return true; }
            if (sym is OpSym { Op: { Kind: OperatorKind.Binary, Binary: BinOp.Add }, Args: [var a, var b] })
            {
                if (TryFrameOffset(a, out var ba) && SymTable.Resolve(b) is ConstSym ca) { off = ba + (long)ca.Value; return true; }
                if (TryFrameOffset(b, out var bb) && SymTable.Resolve(a) is ConstSym cb) { off = bb + (long)cb.Value; return true; }
            }
            off = 0;
            return false;
        }
        bool Overlaps(long otherOff, int otherBytes) =>
            otherBytes <= 0 || otherOff < slotOffset + commonSize && slotOffset < otherOff + otherBytes;
        bool ExactSlot(Sym sym) => TryFrameOffset(sym, out var off) && off == slotOffset;

        for (var i = start + 1; i < block.Statements.Count; i++)
        {
            var stmt = block.Statements[i];
            if (stmt is Jump or Branch or IndirectJump or Return or Trap) yield break;
            foreach (var read in values.ReadsAt(stmt))
            {
                if (TryFrameOffset(read.Address, out var rOff) && Overlaps(rOff, Math.Max(1, read.Width / 8))
                    && (rOff != slotOffset || read.Width != slotBits))
                    yield break;
            }
            switch (stmt)
            {
                case Define:
                    continue;
                case Store store:
                    var ops = values.Operands(store);
                    if (ops.Count == 0 || !TryFrameOffset(ops[0], out var wOff) || Overlaps(wOff, Math.Max(1, store.Value.Width / 8)))
                        yield break;
                    continue;
                case OrderedAccess:
                    yield break;
                case Call other:
                    var otherShape = shapes(other);
                    if (otherShape is not { IsFolded: false, Signature: { } otherSig }
                        || TryKnownCallee(other, otherShape) is not { } otherCallee)
                    {
                        var unkArgs = values.Arguments(other);
                        if (unkArgs.Any(a => TryFrameOffset(a, out var aOff) && aOff < slotOffset + commonSize))
                            yield break;
                        continue;
                    }
                    var otherArgs = values.Arguments(other);
                    var mayWrite = false;
                    foreach (var argument in otherSig.Arguments)
                    {
                        if (argument.Pieces.All(piece => otherShape.Unused.Contains(piece.Register))) continue;
                        if (PointerStorage(argument) is not { } argReg) continue;
                        if (values.CapturedInput(other, argReg, otherArgs) is not { } argSym) continue;
                        var sliced = SymTable.Resolve(values.Syms.Slice(argSym, 0, Abi.DataLayout.PointerBits));
                        if (!TryFrameOffset(sliced, out var argOff)) continue;
                        if (argument.Transfer is Transfer.Reference or Transfer.Copy)
                        {
                            if (!Overlaps(argOff, argument.Size > 0 ? argument.Size : commonSize)) continue;
                            if (!ExactSlot(sliced)) yield break;
                            if (argument.Transfer == Transfer.Copy && argument.Size != commonSize) yield break;
                            var rawType = ArgumentType(other, otherCallee, argument.Index);
                            if (argument.Transfer == Transfer.Reference && rawType is ByRefRef byRef) rawType = byRef.Element;
                            if (rawType is DefinitionRef def && types.Kind(rawType) == TypeKind.Struct
                                && types.Size(rawType) == commonSize && NonOverlappingLayout(rawType))
                                yield return def;
                            if (argument.Transfer == Transfer.Reference) mayWrite = true;
                        }
                        else if (Overlaps(argOff, 1))
                        {
                            yield break;
                        }
                    }
                    if (otherSig.Return is { Transfer: Transfer.ResultBuffer } rb && PointerStorage(rb) is { } rbReg
                        && values.CapturedInput(other, rbReg, otherArgs) is { } rbSym
                        && TryFrameOffset(rbSym, out var rbOff) && Overlaps(rbOff, Math.Max(1, rb.Size)))
                        yield break;
                    if (mayWrite) yield break;
                    continue;
                default:
                    continue;
            }
        }
    }

    /// <summary>这个字段占的字节没有别的字段共用。</summary>
    private bool Separate(FieldRef field)
    {
        if (field.Field.Owner.IsValueType) return NonOverlappingLayout(field.DeclaringType);
        if (field.DeclaringType is not DefinitionRef owner || types.Layouts.Of(owner)?.Fields is not { } slots || slots.FirstOrDefault(s => s.Field == field.Field) is not { Field: not null } own) return true;
        int End(TypeRef type, int offset) => offset + types.StorageBits(type) / 8;
        return !slots.Any(s => s.Field != own.Field && s.Offset < End(own.Type, own.Offset) && own.Offset < End(s.Type, s.Offset));
    }

    private bool NonOverlappingLayout(TypeRef type)
    {
        if (type is not DefinitionRef structure || types.Layouts.Of(structure) is not { IsValueType: true } layout) return false;
        var end = 0;
        foreach (var field in types.Fields(structure))
        {
            if (field.Bit < end || !field.Fits(layout.ValueSize * 8)
                || field.Type is DefinitionRef inner && types.Kind(inner) == TypeKind.Struct && !NonOverlappingLayout(inner))
                return false;
            end = field.Bit + field.Width;
        }
        return true;
    }

    private static bool IsDirectBase(TypeRef type, TypeRef candidate) =>
        type is DefinitionRef d && d.Definition.BaseType?.Substitute(d.Arguments, []) is { } baseType
        && TypeRefs.SameInstantiation(candidate, baseType);

    private static bool IsDirectCtorTarget(MethodRef caller, MethodRef candidate) =>
        candidate.Method.IsReferenceConstructor
        && (TypeRefs.SameInstantiation(candidate.DeclaringType, caller.DeclaringType)
            || IsDirectBase(caller.DeclaringType, candidate.DeclaringType));

    private static CallBinding ConstructorProof(IReadOnlyList<MethodRef> ancestors) =>
        new(null, "祖先构造仅供内联证明") { ConstructorInputs = ancestors };

    private bool CheckConstructorEligibility(
        Call call,
        MethodRef candidate,
        MachineSignature candSig,
        IReadOnlyList<Sym> inputs,
        out bool proofOnly)
    {
        proofOnly = false;
        var isRefCtor = candidate.Method.IsReferenceConstructor;
        var selfSym = ReceiverIdentity(call, candSig, inputs);
        var callerIsRefCtor = method.Method.IsReferenceConstructor && method.Method.Owner.BaseType is not null;
        foreach (var arg in candSig.Arguments)
        {
            if (arg.Transfer == Transfer.ResultBuffer) continue;
            foreach (var piece in arg.Pieces)
            {
                if (values.CapturedInput(call, piece.Register, inputs) is not { } captured) continue;
                var identity = Unsliced(captured);
                if (arg.Index == -1 && ReferenceEquals(identity, selfSym)) continue;
                if (callerIsRefCtor && identity is ArgSym { Index: -1 } && CanReachWithoutThisInit(call))
                    return false;
                if (identity is ResultSym { Site.Op.Kind: OpKind.NewObject } allocArg && CanReachWithoutObjectInit(allocArg, call))
                    return false;
            }
        }

        if (callerIsRefCtor && selfSym is ArgSym { Index: -1 })
        {
            if (!CanReachWithoutThisInit(call)) return !isRefCtor;
            proofOnly = !IsDirectCtorTarget(method, candidate);
            return OnChain(method.DeclaringType);
        }

        // 新分配对象的构造链可能已被内联多层，入口只能约束声明类型在这条继承链上。
        if (selfSym is ResultSym { Site.Op.Kind: OpKind.NewObject } allocated && CanReachWithoutObjectInit(allocated, call))
        {
            if (ClassOperand(allocated.Site) is not { } type || !OnChain(type)) return false;
            proofOnly = !TypeRefs.SameInstantiation(type, candidate.DeclaringType);
            return true;
        }

        return !isRefCtor;

        bool OnChain(TypeRef? type) => isRefCtor && DeclaringInstance(type, candidate.Method.Owner) is { } owner
            && TypeRefs.SameInstantiation(owner, candidate.DeclaringType);
    }

    private bool CanReachWithoutThisInit(Call targetCall)
    {
        var entryBlock = values.Function.EntryBlock;
        var visited = new HashSet<Block>(ReferenceEqualityComparer.Instance);
        var queue = new Queue<Block>();
        visited.Add(entryBlock);
        queue.Enqueue(entryBlock);

        while (queue.TryDequeue(out var block))
        {
            var initHere = false;
            foreach (var stmt in block.Statements)
            {
                if (ReferenceEquals(stmt, targetCall)) return true;
                if (stmt is Call other && IsPotentialThisInitCall(other))
                {
                    initHere = true;
                    break;
                }
            }
            if (initHere) continue;
            foreach (var succ in block.NormalSuccessors)
                if (visited.Add(succ)) queue.Enqueue(succ);
        }
        return false;
    }

    private bool IsPotentialThisInitCall(Call other)
    {
        if (other.Op is not null) return false;
        if (other.Resolved is { } resolved)
        {
            if (!IsDirectCtorTarget(method, resolved)) return false;
            return PassesSymInReceiverSlot(other, shapes(other).Signature, s => s is ArgSym { Index: -1 });
        }
        var otherShape = shapes(other);
        if (otherShape.IsFolded) return CheckedInitialization(other, s => s is ArgSym { Index: -1 });
        foreach (var (cand, candSig, _) in otherShape.CandidateForms)
        {
            // 基类是泛型实例时，入口登记的是共享实例。
            if (candSig is not null && (IsDirectCtorTarget(method, cand) || cand.Method.Owner == (method.Method.Owner.BaseType as DefinitionRef)?.Definition && Constructs(other, cand, candSig, method.DeclaringType))
                && PassesSymInReceiverSlot(other, candSig, s => s is ArgSym { Index: -1 }))
                return true;
        }
        return false;
    }

    private bool CanReachWithoutObjectInit(ResultSym allocated, Call targetCall)
    {
        var allocBlock = values.BlockOf(allocated.Site);
        var allocIndex = allocBlock.Statements.IndexOf(allocated.Site);
        var allocType = ClassOperand(allocated.Site);
        var visited = new HashSet<Block>(ReferenceEqualityComparer.Instance);
        var queue = new Queue<(Block Block, int StartIndex)>();
        visited.Add(allocBlock);
        queue.Enqueue((allocBlock, allocIndex + 1));

        while (queue.TryDequeue(out var item))
        {
            var (block, startIdx) = item;
            var initHere = false;
            for (var i = startIdx; i < block.Statements.Count; i++)
            {
                var stmt = block.Statements[i];
                if (ReferenceEquals(stmt, targetCall)) return true;
                if (stmt is Call other && IsPotentialObjectInitCall(other, allocated, allocType))
                {
                    initHere = true;
                    break;
                }
            }
            if (initHere) continue;
            foreach (var succ in block.NormalSuccessors)
                if (visited.Add(succ)) queue.Enqueue((succ, 0));
        }
        return false;
    }

    private bool IsPotentialObjectInitCall(Call other, ResultSym allocated, TypeRef? allocType)
    {
        if (other.Op is not null) return false;
        var otherShape = shapes(other);
        if (other.Resolved is { } resolved)
            return Constructs(other, resolved, otherShape.Signature, allocType) && PassesSymInReceiverSlot(other, otherShape.Signature, s => ReferenceEquals(s, allocated));
        if (otherShape.IsFolded) return CheckedInitialization(other, s => ReferenceEquals(s, allocated));
        foreach (var (cand, candSig, _) in otherShape.CandidateForms)
        {
            if (candSig is not null && Constructs(other, cand, candSig, allocType)
                && PassesSymInReceiverSlot(other, candSig, s => ReferenceEquals(s, allocated)))
                return true;
        }
        return false;
    }

    /// <summary>
    /// 入口登记的构造 candidate 能否初始化刚分配的 allocated：声明类型按定义在分配类型的继承链上找，类型实参取自那一层。
    /// 共享代码只登记共享实例，登记的声明类型与分配类型不是同一实例，不能直接比较。MethodInfo 实参指名了实例时以指名的为准。
    /// </summary>
    private bool Constructs(Call call, MethodRef candidate, MachineSignature? signature, TypeRef? allocated)
    {
        if (!candidate.Method.IsReferenceConstructor) return false;
        if (allocated is null) return true;
        if (DeclaringInstance(allocated, candidate.Method.Owner) is not { } owner) return false;
        if (signature?.MethodInfo is { } info && values.CapturedInput(call, info.Register, values.Arguments(call)) is { } hidden
            && MetadataOperand(hidden) is { Kind: SymbolKind.Method, Value: MethodRef named } && named.Method == candidate.Method)
            return TypeRefs.SameInstantiation(named.DeclaringType, owner);
        return owner.Arguments.Zip(candidate.TypeArguments).All(p => TypeRefs.SameInstantiation(p.First, p.Second)
            || p.Second.Equals(types.SharedGenericArgument(p.First)) || SharedTypes.IsFullyShared(p.Second));
    }

    // 前序折叠调用也只能用核对后的构造身份截断未初始化路径。待证调用若失败，整个方法会留洞。
    private bool CheckedInitialization(Call call, Func<Sym, bool> receiver)
    {
        var binding = Binding(call);
        var targets = binding.Method is { } target ? [target] : binding.SurvivingCandidates ?? binding.ConstructorInputs;
        return targets.Count != 0 && targets.All(m => m.Method.IsReferenceConstructor
            && PassesSymInReceiverSlot(call, Abi.Machine(m, out _), receiver));
    }

    private bool PassesSymInReceiverSlot(Call other, MachineSignature? sig, Func<Sym, bool> match)
    {
        if (sig?.This is not { Transfer: Transfer.Value } selfVal) return false;
        if (PointerStorage(selfVal) is not { } reg) return false;
        var args = values.Arguments(other);
        var cap = values.CapturedInput(other, reg, args);
        return cap is not null && match(SymTable.Resolve(values.Syms.Slice(cap, 0, Abi.DataLayout.PointerBits)));
    }

    /// <summary>被调方不读的栈实参没有列在目标未定的调用上，既不支持也不否定候选。</summary>
    private static bool Unlisted(Call call, CallShape shape, Storage location) =>
        location.Bank == Bank.Stack && call.ArgumentIndex(location) < 0 && shape.ReadsStack?.Invoke(location) == false;

    /// <summary>
    /// 栈槽在这次调用时放着的值能否是 expected。同一个槽可以先后放不同类型的值，来源的类型也不等于变量的类型，所以只有硬冲突算不能；其余只记作内容证据：
    /// 调用点处的内容有完整类型时以它为准，否则看整个方法共用的单元类型；单元也没有类型时逐个字段看写入的值像不像这个字段。
    /// </summary>
    private bool HoldsAtCall(Call? call, LocalSym slot, TypeRef expected, bool written)
    {
        var cell = memory.Find(slot.Space, slot.Offset, 1);
        var cellType = cell is null ? null : CellType(cell);
        if (written || call is null || types.StorageBits(expected) is not (> 0 and var width) || width % 8 != 0)
        {
            if (cellType is not null) Note(cellType, slot.Offset - cell!.Start, expected);
            return true;
        }
        var whole = types.Kind(expected) == TypeKind.Struct ? WholeContent(call, slot, width / 8) : null;
        if (whole is not null) Note(whole, 0, expected);
        else if (cellType is not null) Note(cellType, slot.Offset - cell!.Start, expected);

        var parts = SlotContent(call, slot, width / 8);
        var unlike = new List<ValueLeaf>();
        var alike = new List<ValueLeaf>();
        foreach (var leaf in Leaves(expected))
        {
            var writes = parts.Where(p => p.Bit < leaf.Bit + leaf.Width && leaf.Bit < p.Bit + p.Width).ToArray();
            if (writes.Length == 0) unlike.Add(leaf);
            // 一个字段分几段写入时不逐段比较类型。
            if (writes is not [var part] || part.Bit > leaf.Bit || part.Bit + part.Width < leaf.Bit + leaf.Width) continue;
            var low = part.Low + leaf.Bit - part.Bit;
            if (part.Value is null)
            {
                if (part.Type is null) continue;
                if (Clashes(part.Type, low, leaf.Type)) return false;
                (MatchesAt(part.Type, low, leaf.Type) ? alike : unlike).Add(leaf);
                continue;
            }
            var stored = SymTable.Resolve(values.Syms.Slice(part.Value, low, leaf.Width));
            if (Held(stored is SliceSym { Width: < 64 } slice ? slice.Base : stored) is { } held && Opposed(held, leaf.Type)) return false;
            if (Resembles(stored, leaf) is { } like) (like ? alike : unlike).Add(leaf);
        }
        // 联合体里几个字段共用一段字节，有一个说得通就行。
        var strange = unlike.Any(u => !alike.Any(a => a.Bit < u.Bit + u.Width && u.Bit < a.Bit + a.Width));
        if (whole is null && cellType is null) contents = contents with { Other = contents.Other + (strange ? 1 : 0), Explained = contents.Explained + alike.Sum(a => a.Width) };
        return true;
    }

    /// <summary>写入的值本身是什么类型；只包着一个字段的结构体看里面那个字段。常量与来历不明的值没有类型。</summary>
    private TypeRef? Held(Sym value) => SymTable.Resolve(value) is var resolved && resolved is EntitySym { Symbol.Kind: SymbolKind.String } ? types.String
        : resolved is ConstSym or LocalSym or EntitySym ? null : Defined(resolved) is { } type ? types.Kind(type) == TypeKind.Struct ? Innermost(type).Type : type : null;

    /// <summary>写入的值像不像这个字段；说不清时为 null。</summary>
    private bool? Resembles(Sym stored, ValueLeaf leaf)
    {
        if (!IsDefinedAtCall(stored)) return false;
        // 引用存进 ByReference<T>：字段声明成 IntPtr，放的是 ref T。
        if (Defined(stored) is ByRefRef { Element: var referent } && leaf.Owner is { } holder && Referent(holder) is { } element) return SameOrInside(referent, element);
        // 指针、IntPtr、ref 与同宽整数互转没有机器码；两个引用类型之间，合流之后只剩公共的基类。
        bool Word(TypeRef type) => type is ByRefRef or PointerRef || types.Kind(type) is TypeKind.Pointer || types.Kind(type) == TypeKind.Int && types.Bits(type) == 64;
        if (stored is LocalSym) return Word(leaf.Type) ? null : false;
        if (Held(stored) is not { } held) return stored is ConstSym { Value: not 0 } && ManagedTypes.IsReferenceType(leaf.Type) ? false : null;
        if (Word(held) && Word(leaf.Type) || ManagedTypes.IsReferenceType(held) && (Word(leaf.Type) || ManagedTypes.IsReferenceType(leaf.Type) && types.IsAssignable(leaf.Type, held)))
            return TypeRefs.SameInstantiation(held, leaf.Type) ? true : null;
        return AreValueTypesCompatible(held, leaf.Type, allowStructScalarCoercion: true);
    }

    /// <summary>同一个类型，或枚举与它的底层整数。</summary>
    internal static bool SameValue(TypeRef a, TypeRef b) => TypeRefs.SameInstantiation(ManagedTypes.Underlying(a), ManagedTypes.Underlying(b));

    /// <summary>outer 的第 at 字节处沿嵌套的结构体字段能走到类型为 inner 的字段。</summary>
    private bool Nested(TypeRef outer, long at, TypeRef inner)
    {
        if (at < 0 || outer is not DefinitionRef structure || types.Kind(outer) != TypeKind.Struct) return false;
        foreach (var field in types.Fields(structure))
            if (field.Bit <= at * 8 && at * 8 < field.Bit + Math.Max(8, field.Width))
                if (field.Bit == at * 8 && SameValue(field.Type, inner) || Nested(field.Type, at - field.Bit / 8, inner)) return true;
        return false;
    }

    /// <summary>
    /// 调用时从 slot 开始的完整结构体值的类型。整个值一次写入时就是那个值的类型；分几段从同一个结构体复制过来时，按来源处的结构体认定。
    /// 值可以比 bytes 大：槽里放着整个结构体，被调方只按它开头的一部分使用。
    /// </summary>
    private DefinitionRef? WholeContent(Call call, LocalSym slot, int bytes)
    {
        DefinitionRef? Covering(int size) => coverings.TryGetValue((call, slot, size), out var known) ? known : coverings[(call, slot, size)] = Copied(size);
        DefinitionRef? Copied(int size)
        {
            var parts = SlotContent(call, slot, size).OrderBy(p => p.Bit).ToArray();
            if (parts is [{ Low: 0, Type: DefinitionRef single } only] && only.Width == size * 8 && types.Kind(single) == TypeKind.Struct && types.Size(single) == size) return single;
            return parts.Length > 1 && parts.All(p => p.Value is not null)
                && TypeOf(values.Syms.Concat(parts.Select(p => values.Syms.Slice(p.Value!, p.Low, p.Width)))) is DefinitionRef copied
                && types.Kind(copied) == TypeKind.Struct && types.Size(copied) == size ? copied : null;
        }
        // 候选里有更大的结构体时，槽里可能是那样一个完整的值，bytes 只是它的开头。
        foreach (var larger in shapes(call).CandidateForms.SelectMany(f => StructSizes(f.Method)).Where(s => s > bytes).Distinct().OrderDescending())
            if (Covering(larger) is { } covering) return covering;
        return Covering(bytes);
    }

    /// <summary>核对一次调用的各候选时共用的结果；类型求解会推进，换一次调用就清空。</summary>
    private readonly Dictionary<(Call Call, LocalSym Slot, int Size), DefinitionRef?> coverings = [];
    private readonly Dictionary<(Call Call, LocalSym Slot, int Size), List<SlotPart>> slotContents = [];

    private IEnumerable<int> StructSizes(MethodRef candidate) => candidate.Method.Parameters.Select(p => candidate.Concrete(p.Type)).Append(candidate.DeclaringType)
        .Where(t => types.Kind(t) == TypeKind.Struct).Select(t => types.Size(t));

    /// <summary>栈槽第 Bit 位起的 Width 位来自 Value（类型为 Type）的第 Low 位起；Value 与 Type 都为 null 时写过但内容不明。</summary>
    private sealed record SlotPart(int Bit, int Width, Sym? Value, TypeRef? Type, int Low);

    /// <summary>
    /// 调用时栈槽 [slot, slot + bytes) 的内容，按最后写入的各段给出；到达这里之前都没有写过的部分不在结果里。
    /// 值只沿唯一前驱往回找：到了合流处或落地块，前面可能写过的部分算内容不明；遇到可能改写它的语句，剩下的部分都算内容不明。
    /// </summary>
    private List<SlotPart> SlotContent(Call call, LocalSym slot, int bytes) =>
        slotContents.TryGetValue((call, slot, bytes), out var known) ? known : slotContents[(call, slot, bytes)] = TraceSlot(call, slot, bytes);

    private List<SlotPart> TraceSlot(Call call, LocalSym slot, int bytes)
    {
        var found = new List<SlotPart>();
        var open = new List<(int From, int To)> { (0, bytes * 8) };
        void Cover(int bit, int width, Sym? value, TypeRef? type)
        {
            var rest = new List<(int, int)>();
            foreach (var (from, to) in open)
            {
                var (low, high) = (Math.Max(from, bit), Math.Min(to, bit + width));
                if (low >= high) { rest.Add((from, to)); continue; }
                found.Add(new(low, high - low, value, type, low - bit));
                if (from < low) rest.Add((from, low));
                if (high < to) rest.Add((high, to));
            }
            open = rest;
        }
        void Unknown() => Cover(0, bytes * 8, null, null);
        // 已提升的单元随调用给出内容；一个结构体可能分在几个单元里。
        if (memory.Find(slot.Space, slot.Offset, 1) is { Promoted: true })
        {
            foreach (var cell in memory.Cells.Where(c => c.Promoted && c.Space == slot.Space && c.Start < slot.Offset + bytes && slot.Offset < c.End))
                if (call.ArgumentIndex(cell.Storage) is >= 0 and var at && values.Arguments(call)[at] is var held)
                    Cover((int)(cell.Start - slot.Offset) * 8, held.Width, held, TypeOf(held));
            Unknown();
            return found;
        }
        int? Bit(Sym address) => Decompose(address) is (LocalSym root, var offset, null, _) && root.Space == slot.Space ? (int)(root.Offset + offset - slot.Offset) * 8 : null;
        // 槽的后一部分可能单独成了一个已提升的单元，写入它就是给这个单元的新版本赋值。这次调用没有带上它时，赋值可能已经当成死代码删去。
        Cell? Part(Define define) => memory.Of(define.Target.Storage) is { Promoted: true } part && part.Space == slot.Space ? part : null;
        void Assign(Define define, Sym? value)
        {
            if (Part(define) is { } part) Cover((int)(part.Start - slot.Offset) * 8, define.Target.Width, value, value is null ? null : TypeOf(value));
        }
        // 一条语句写入的部分。exact 为 false 时只记下可能写过，不认内容。
        void Visit(Stmt statement, bool exact)
        {
            switch (statement)
            {
                case Store store when values.Operands(store) is [var target, var stored, ..]:
                    if (Bit(target) is { } bit) Cover(bit, stored.Width, exact ? stored : null, exact ? TypeOf(stored) : null);
                    // 同一帧内下标未知的写入、来历不明的地址都可能落在槽里；写到对象里的不会。
                    else if (SymTable.Resolve(Decompose(target).Root) is var root
                        && (root is LocalSym same ? same.Space == slot.Space : TypeOf(root) is not { } owner || !ManagedTypes.IsReferenceType(owner))) Unknown();
                    break;
                case Define define:
                    Assign(define, exact ? values.Of(define.Target) : null);
                    break;
                case OrderedAccess:
                    Unknown();
                    break;
                case Call other:
                    // 地址流到寄存器实参以外的地方之后，任何调用都可能经它写入。
                    if (Leaked(other, slot, bytes)) { Unknown(); break; }
                    // 结果缓冲区的内容就是返回值；按 ref T 交给已知的方法之后，那里仍是一个 T。其余拿到槽的地址或它前面地址的调用都可能写入。
                    var arguments = values.Arguments(other);
                    var known = new List<Sym>();
                    if (Callee(other) is { } callee && (shapes(other).Signature ?? Abi.Machine(callee, out _)) is { } signature)
                        foreach (var place in signature.Indirections)
                            if (PointerStorage(place) is { } register && values.CapturedInput(other, register, arguments) is { } pointer && Bit(pointer) is { } start)
                            {
                                var type = place.Transfer == Transfer.ResultBuffer ? callee.Concrete(callee.Method.ReturnType) : ArgumentType(other, callee, place.Index);
                                if (type is ByRefRef { Element: var element }) type = element;
                                if (place.Size <= 0 || !WritesOnly(callee, place)) continue;
                                Cover(start, place.Size * 8, null, exact ? type : null);
                                known.Add(SymTable.Resolve(pointer));
                            }
                    if (arguments.Any(a => Bit(a) < bytes * 8 && !known.Contains(SymTable.Resolve(a)))) Unknown();
                    break;
            }
        }
        var removed = values.Function.Dead.Where(d => Part(d.Define) is not null).ToArray();
        // 所在的块已经并入别处时，不知道它排在哪里，那个单元的内容不明。
        foreach (var (from, define) in removed)
            if (!values.Function.Blocks.Contains(from)) Assign(define, null);
        var block = values.BlockOf(call);
        var index = block.Statements.IndexOf(call);
        var visited = new HashSet<Block>(ReferenceEqualityComparer.Instance);
        while (visited.Add(block))
        {
            // 删去的赋值只记着机器地址。拆分、复制过的块内地址不单调，插不回原来的位置，它写过的单元内容不明。
            var here = removed.Where(d => d.Block == block).Select(d => d.Define).ToArray();
            if (here.Length > 0 && block.Statements.Zip(block.Statements.Skip(1)).Any(p => p.First.Address > p.Second.Address))
            {
                foreach (var define in here) Assign(define, null);
                here = [];
            }
            var dead = new Stack<Define>(here.Where(d => index == block.Statements.Count || d.Address < block.Statements[index].Address).OrderBy(d => d.Address));
            for (var i = index - 1; i >= 0 && open.Count > 0; i--)
            {
                while (dead.TryPeek(out var later) && later.Address >= block.Statements[i].Address)
                    // 与另一条可能写槽的语句同一地址时，先后不明。
                    Assign(dead.Pop(), later.Address == block.Statements[i].Address && block.Statements[i] is Store or Call or OrderedAccess ? null : values.OfRemoved(later.Target));
                Visit(block.Statements[i], exact: true);
            }
            while (dead.TryPop(out var first)) Assign(first, values.OfRemoved(first.Target));
            if (open.Count == 0 || block.Predecessors.Count == 0 && block == values.Function.EntryBlock) return found;
            if (block.IsLandingPad || block.Predecessors is not [var previous]) break;
            block = previous;
            index = block.Statements.Count;
        }
        // 合流处往前的每条路径上都可能写过。异常路径不知道是从哪条语句离开的，不细分。
        var pending = new Stack<Block>([block]);
        var earlier = new HashSet<Block>(ReferenceEqualityComparer.Instance);
        while (pending.TryPop(out var at) && open.Count > 0)
        {
            if (at.IsLandingPad) Unknown();
            foreach (var previous in at.Predecessors.Where(earlier.Add))
            {
                foreach (var statement in previous.Statements) Visit(statement, exact: false);
                foreach (var (from, define) in removed)
                    if (from == previous) Assign(define, null);
                pending.Push(previous);
            }
        }
        return found;
    }

    /// <summary>
    /// 被调方经这个形参至多写一个该类型的值。ref byte 之类的标量再带一个个数时，它是一段内存的起点；形参是方法自己的 T 时同样可能是一段。
    /// 返回引用、指针或装着引用的结构体的方法把地址交了回去，之后还会从那里写。
    /// </summary>
    private bool WritesOnly(MethodRef callee, MachineValue place)
    {
        if (place.Transfer == Transfer.ResultBuffer) return true;
        if (HandsBack(callee.Concrete(callee.Method.ReturnType))) return false;
        if (place.Index < 0 || place.Transfer != Transfer.Reference) return true;
        var declared = callee.Method.Parameters[place.Index].Type is ByRefRef { Element: var element } ? element : callee.Method.Parameters[place.Index].Type;
        return declared is not GenericParameterRef && types.Kind(declared) == TypeKind.Struct
            || !callee.Method.Parameters.Where((_, i) => i != place.Index).Any(p => types.Kind(callee.Concrete(p.Type)) is TypeKind.Int or TypeKind.Pointer);
    }

    private bool HandsBack(TypeRef returned) => returned is ByRefRef or PointerRef || ManagedTypes.IsNativePointer(returned)
        || returned is DefinitionRef structure && types.Kind(returned) == TypeKind.Struct && types.Projections(structure).Any(l => l.Type is PointerRef or ByRefRef || ManagedTypes.IsNativePointer(l.Type));

    /// <summary>
    /// 栈槽的地址流到寄存器实参以外的地方：存进内存（含经栈传出的实参）、随别的单元或拼接的值传走、在合流处与别的值并在一起、
    /// 交给来历不明的调用、由被调方交还。
    /// </summary>
    private List<(Block Block, int Index, LocalSpace Space, long Offset)>? leaks;
    private readonly Dictionary<Block, HashSet<Block>> reachable = new(ReferenceEqualityComparer.Instance);

    private bool Leaked(Call call, LocalSym slot, int bytes)
    {
        if (leaks is null)
        {
            leaks = [];
            foreach (var block in values.Function.Blocks)
                for (var i = 0; i < block.Statements.Count; i++)
                {
                    var (at, index) = (block, i);
                    // direct 为 false 时，值本身就是地址不算（寄存器实参另外按形参判断）。
                    void Note(Sym value, bool direct)
                    {
                        value = SymTable.Resolve(value);
                        if (direct && Decompose(value).Root is LocalSym local) leaks.Add((at, index, local.Space, local.Offset));
                        else if (value is ConcatSym concat) foreach (var part in concat.Parts) Note(part, true);
                    }
                    switch (block.Statements[i])
                    {
                        case Store store when values.Operands(store) is [_, var stored, ..]: Note(stored, true); break;
                        case OrderedAccess access: foreach (var operand in values.Operands(access).Skip(1)) Note(operand, true); break;
                        case Phi phi: foreach (var source in values.Of(phi.Target) is PhiSym merged ? merged.Sources : []) if (source is not null) Note(source, true); break;
                        case Call other:
                            // 只看入口登记的候选，不在这里核对目标：别的调用的核对还可能依赖正在核对的这一个。
                            var shape = shapes(other);
                            var kept = !shape.IsRuntime && (shape.Candidates.Count == 0 || shape.Candidates.Any(c => HandsBack(c.Concrete(c.Method.ReturnType))));
                            foreach (var argument in values.Arguments(other)) Note(argument, kept);
                            break;
                    }
                }
        }
        if (leaks.Count == 0) return false;
        var target = values.BlockOf(call);
        var position = -1;
        foreach (var leak in leaks)
        {
            if (leak.Space != slot.Space || leak.Offset >= slot.Offset + bytes) continue;
            if (ReferenceEquals(leak.Block, target))
            {
                if (position < 0) position = target.Statements.IndexOf(call);
                if (leak.Index < position) return true;
            }
            if (!reachable.TryGetValue(leak.Block, out var after))
            {
                reachable[leak.Block] = after = new(ReferenceEqualityComparer.Instance);
                var pending = new Stack<Block>([leak.Block]);
                while (pending.TryPop(out var from))
                    foreach (var next in from.Successors.Concat(from.Handler is { } handler ? [handler] : [])) if (after.Add(next)) pending.Push(next);
            }
            if (after.Contains(target)) return true;
        }
        return false;
    }

    /// <summary>
    /// 引用加偏移得到的地址指向的字段，宽度与 expected 相同；表示链上有同一定义的类型时给出那一层。
    /// 加偏移后的引用仍带着原来的引用类型，不能拿它当所指内容的类型。
    /// </summary>
    private TypeRef? PlaceOf(Sym address, TypeRef expected)
    {
        if (SymTable.Resolve(address) is not OpSym sum || types.StorageBits(expected) is not (> 0 and var bits) || Locate(sum, bits) is not { } place) return null;
        return expected is DefinitionRef { Definition: var definition } && Representation(place.Type).FirstOrDefault(l => l.Type is DefinitionRef d && d.Definition == definition) is { Type: { } same }
            ? same : place.Type;
    }

    private bool SameOrInside(TypeRef outer, TypeRef inner) =>
        TypeRefs.SameInstantiation(outer, inner) || Inside(outer, inner) is not null;

    private bool HasClassInitEvidence(Call call, MethodRef candidate, MachineSignature candSig, IReadOnlyList<Sym> inputs)
    {
        var owner = candidate.DeclaringType;
        if (candidate.Method.IsReferenceConstructor
            && ReceiverIdentity(call, candSig, inputs) is ResultSym { Site.Op.Kind: OpKind.NewObject } alloc
            && ClassOperand(alloc.Site) is { } allocType
            && TypeRefs.SameInstantiation(allocType, owner)
            && ClassInitialization.TriggersOnNewObject(allocType))
            return true;

        var block = values.BlockOf(call);
        return HasClassInitEvidence(owner, block, block.Statements.IndexOf(call));
    }

    /// <summary>入口已有保证，或初始化依据严格支配当前求值点（只认显式类初始化与会触发同类 .cctor 的语句，纯元数据引用不算）。</summary>
    internal bool HasClassInitEvidence(TypeRef owner, Block block, int index)
    {
        if (TypeRefs.SameInstantiation(owner, method.DeclaringType)
            && ClassInitialization.OwnerInitializedOnEntry(method.Method))
            return true;
        if (index < 0) return false;

        viewDominators ??= Dominators.Compute(values.Function);
        var blocks = values.Function.Blocks;
        for (var current = block; ;)
        {
            var limit = ReferenceEquals(current, block) ? index : current.Statements.Count;
            for (var i = limit - 1; i >= 0; i--)
                if (StatementInitializesClass(current.Statements[i], owner))
                    return true;
            if (IsDominatingClassInitGuardMerge(current, owner))
                return true;
            var parent = viewDominators.Idom[current.Index];
            if (parent < 0 || parent == current.Index) break;
            current = blocks[parent];
        }

        return false;
    }

    private bool StatementInitializesClass(Stmt stmt, TypeRef owner)
    {
        if (stmt is Call other)
        {
            if (other.Op is { Kind: OpKind.RunClassConstructor or OpKind.InitClass }
                && ClassOperand(other) is { } initType
                && TypeRefs.SameInstantiation(initType, owner))
                return true;
            if (other.Op is { Kind: OpKind.NewObject }
                && ClassOperand(other) is { } newType
                && TypeRefs.SameInstantiation(newType, owner)
                && ClassInitialization.TriggersOnNewObject(newType))
                return true;
            if (other.Op is { Kind: OpKind.Box }
                && ClassOperand(other) is { } boxType
                && TypeRefs.SameInstantiation(boxType, owner)
                && ClassInitialization.TriggersOnBox(boxType))
                return true;
            if (other.Op is null && other.Target is Const target
                && facts.Helpers.At(target.Value)?.Kind == HelperKind.ClassInit
                && values.Operands(other) is [_, var clsArg, ..]
                && MetadataOperand(clsArg) is { Kind: SymbolKind.Class, Value: TypeRef rawType }
                && TypeRefs.SameInstantiation(rawType, owner))
                return true;
            if (other.Resolved is { } resolved
                && ClassInitialization.TriggersOnCall(resolved, method, types.Model.MetadataVersion)
                && TypeRefs.SameInstantiation(resolved.DeclaringType, owner))
                return true;
        }

        if (!ClassInitialization.TriggersOnStaticField(owner))
            return false;

        if (stmt is Store store && values.Operands(store) is [var writeAddr, ..])
        {
            if (IsStaticFieldOf(writeAddr, store.Value.Width, owner))
                return true;
        }

        if (stmt is OrderedAccess { Stored: null, Width: var readWidth } && values.Operands(stmt) is [var readAddr, ..])
        {
            if (IsStaticFieldOf(readAddr, readWidth, owner))
                return true;
        }

        foreach (var op in values.Operands(stmt))
        {
            if (ContainsDominatingStaticRead(op, stmt, owner))
                return true;
        }

        return false;
    }

    private bool IsStaticFieldOf(Sym address, int width, TypeRef owner) =>
        Locate(address, width) is { Kind: LocationKind.Static or LocationKind.ThreadStatic, Owner: { } fieldOwner }
        && TypeRefs.SameInstantiation(fieldOwner, owner);

    private bool ContainsDominatingStaticRead(Sym sym, Stmt site, TypeRef owner, int depth = 0)
    {
        if (depth > 4) return false;
        sym = SymTable.Resolve(sym);
        switch (sym)
        {
            case ReadSym read:
                return ReferenceEquals(read.Site, site) && IsStaticFieldOf(read.Address, read.Width, owner);
            case SliceSym slice:
                return ContainsDominatingStaticRead(slice.Base, site, owner, depth + 1);
            case ConcatSym concat:
                return concat.Parts.Any(p => ContainsDominatingStaticRead(p, site, owner, depth + 1));
            case OpSym op:
                return op.Args.Any(a => ContainsDominatingStaticRead(a, site, owner, depth + 1));
            default:
                return false;
        }
    }

    private bool IsDominatingClassInitGuardMerge(Block merge, TypeRef owner)
    {
        if (merge.Predecessors.Count != 2) return false;
        var p0 = merge.Predecessors[0];
        var p1 = merge.Predecessors[1];
        return MatchesGuardDiamond(p0, p1, merge, owner) || MatchesGuardDiamond(p1, p0, merge, owner);
    }

    private bool MatchesGuardDiamond(Block guard, Block slow, Block merge, TypeRef owner)
    {
        if (slow.Predecessors.Count != 1 || !ReferenceEquals(slow.Predecessors[0], guard)) return false;
        if (slow.NormalSuccessors.Count() != 1 || !ReferenceEquals(slow.NormalSuccessors.First(), merge)) return false;
        if (guard.NormalSuccessors.Count() != 2) return false;
        if (guard.Statements.LastOrDefault() is not Branch branch) return false;

        var takenBlock = guard.NormalSuccessors.FirstOrDefault(b => b.Start == branch.Target);
        var fallBlock = guard.NormalSuccessors.FirstOrDefault(b => b.Start == branch.Fallthrough);
        if (takenBlock is null || fallBlock is null) return false;
        bool skipWhenTrue;
        if (ReferenceEquals(takenBlock, merge) && ReferenceEquals(fallBlock, slow)) skipWhenTrue = true;
        else if (ReferenceEquals(fallBlock, merge) && ReferenceEquals(takenBlock, slow)) skipWhenTrue = false;
        else return false;

        if (values.Operands(branch) is not [var cond]) return false;
        if (!ChecksCctorFinished(cond, skipWhenTrue, owner)) return false;

        foreach (var s in slow.Statements)
        {
            if (s is Call c)
            {
                if (c.Op is { Kind: OpKind.RunClassConstructor or OpKind.InitClass }
                    && ClassOperand(c) is { } initType
                    && TypeRefs.SameInstantiation(initType, owner))
                    return true;
                if (c.Op is null && c.Target is Const target
                    && facts.Helpers.At(target.Value)?.Kind == HelperKind.ClassInit
                    && values.Operands(c) is [_, var clsArg, ..]
                    && MetadataOperand(clsArg) is { Kind: SymbolKind.Class, Value: TypeRef rawType }
                    && TypeRefs.SameInstantiation(rawType, owner))
                    return true;
            }
        }
        return false;
    }

    private bool ChecksCctorFinished(Sym condition, bool skipWhenTrue, TypeRef owner)
    {
        condition = SymTable.Resolve(condition);
        if (condition is not OpSym { Op.Kind: OperatorKind.Compare, Args: [var left, var right] } cmp)
            return false;
        Sym? tested = null;
        if (SymTable.Resolve(right) is ConstSym { Value: 0 }) tested = left;
        else if (SymTable.Resolve(left) is ConstSym { Value: 0 }) tested = right;
        if (tested is null) return false;

        var wantedCond = skipWhenTrue ? Cond.Ne : Cond.Eq;
        if (cmp.Op.Cond != wantedCond) return false;

        tested = SymTable.Resolve(tested);
        if (tested is SliceSym slice) tested = SymTable.Resolve(slice.Base);
        if (tested is not ReadSym read) return false;
        var addr = SymTable.Resolve(read.Address);
        if (addr is not OpSym { Op: { Kind: OperatorKind.Binary, Binary: BinOp.Add }, Args: [var cls, var off] })
            return false;
        if (SymTable.Resolve(off) is not ConstSym offset || offset.Value != (ulong)RuntimeLayout.ClassCctorFinishedOrNoCctor)
            return false;
        return MetadataOperand(cls) is { Kind: SymbolKind.Class, Value: TypeRef clsType }
            && TypeRefs.SameInstantiation(clsType, owner);
    }

    /// <summary>
    /// 返回值的一处用途：结果寄存器 Register 的第 Bit 位起的 Width 位按 Type 使用，类型不明时为 null。
    /// Buffered 时说的是返回的指针所指的内存，Bit 从指针处算起。
    /// </summary>
    private sealed record ResultUse(Storage Register, int Bit, int Width, TypeRef? Type, bool Buffered = false);

    /// <summary>
    /// 懒计算函数内被真实观察到的 SSA 变量集合（排除未收窄调用对全量实参寄存器的保守捕获）以及变量到使用语句的映射。
    /// </summary>
    private void EnsureCallUseIndex()
    {
        if (observedVars is not null && varUsers is not null) return;
        observedVars = [];
        varUsers = [];
        var defByVar = new Dictionary<Variable, Stmt>();
        var roots = new Queue<Variable>();

        void AddUser(Variable v, Stmt stmt)
        {
            if (!varUsers.TryGetValue(v, out var list)) varUsers[v] = list = [];
            list.Add(stmt);
        }

        void MarkObserved(IEnumerable<Expr> exprs)
        {
            foreach (var expr in exprs)
                foreach (var use in ExprMap.Walk(expr).OfType<Use>())
                    if (observedVars.Add(use.Variable)) roots.Enqueue(use.Variable);
        }

        foreach (var block in values.Function.Blocks)
        {
            foreach (var stmt in block.Statements)
            {
                switch (stmt)
                {
                    case Define d:
                        defByVar[d.Target] = d;
                        foreach (var use in ExprMap.Walk(d.Value).OfType<Use>()) AddUser(use.Variable, d);
                        break;
                    case Phi p:
                        defByVar[p.Target] = p;
                        foreach (var src in p.Sources)
                            if (src is not null) AddUser(src, p);
                        break;
                    case Call c:
                        foreach (var use in ExprMap.Walk(c.Target).OfType<Use>()) AddUser(use.Variable, c);
                        MarkObserved([c.Target]);
                        if (c.DelegateReceiver is { } dr)
                        {
                            foreach (var use in ExprMap.Walk(dr).OfType<Use>()) AddUser(use.Variable, c);
                            MarkObserved([dr]);
                        }
                        if (c.StackPointer is { } sp)
                            foreach (var use in ExprMap.Walk(sp).OfType<Use>()) AddUser(use.Variable, c);

                        var cShape = shapes(c);
                        var isNarrowed = c.Op is not null || c.Resolved is not null || cShape.Signature is not null;
                        foreach (var arg in c.Arguments)
                            foreach (var use in ExprMap.Walk(arg).OfType<Use>()) AddUser(use.Variable, c);
                        if (isNarrowed)
                        {
                            if (cShape.Signature is { } sig)
                                MarkObserved(CallShapes.ObservedInputs(c, sig, (reg, _) => cShape.Unused.Contains(reg)));
                            else
                                MarkObserved(c.Arguments);
                        }
                        break;
                    default:
                        foreach (var op in ExprMap.Operands(stmt))
                        {
                            foreach (var use in ExprMap.Walk(op).OfType<Use>()) AddUser(use.Variable, stmt);
                            MarkObserved([op]);
                        }
                        break;
                }
            }
        }

        while (roots.TryDequeue(out var v))
        {
            if (!defByVar.TryGetValue(v, out var defStmt)) continue;
            if (defStmt is Define d) MarkObserved([d.Value]);
            else if (defStmt is Phi p)
            {
                foreach (var src in p.Sources)
                    if (src is not null && observedVars.Add(src)) roots.Enqueue(src);
            }
        }
    }

    private List<ResultUse> CollectObservedReturnTypes(Call call, out HashSet<Storage> liveRegs, out bool dereferenced)
    {
        liveRegs = [];
        dereferenced = false;
        var expectedTypes = new List<ResultUse>();
        if (call.Kind is CallKind.Tail or CallKind.TailIndirect || call.Defines.Length == 0) return expectedTypes;

        for (var r = 0; r < call.Defines.Length && r < call.Results.Length; r++)
        {
            if (call.Defines[r] is not { } defVar) continue;
            if (!observedVars!.Contains(defVar)) continue;
            // 内存提升把调用写出的单元（this、out 实参、结果缓冲区）也放进 Results：有人用它们，不说明调用必须有返回寄存器。
            // 结果缓冲区提升之后，单元的内容就是返回值，它的用途与经返回的指针读出来时一样作数。
            if (call.Results[r].Bank == Bank.Local)
            {
                var ignored = false;
                if (values.Of(defVar) is OutSym { Argument: MachineSignature.ReturnIndex } content) CollectReturnTypeUses(call, defVar, content, new(call.Results[r], 0, 0, null, Buffered: true), expectedTypes, ref ignored, []);
                continue;
            }
            liveRegs.Add(call.Results[r]);
            var sym = values.Of(defVar);
            CollectReturnTypeUses(call, defVar, sym, new(call.Results[r], 0, 0, null), expectedTypes, ref dereferenced, []);
        }

        return expectedTypes;
    }

    /// <summary>origin 是 currentSym 在返回值里的位置，用途按它换算；经返回的指针读出的值继续追踪它的用途。</summary>
    private void CollectReturnTypeUses(
        Call originCall,
        Variable v,
        Sym currentSym,
        ResultUse origin,
        List<ResultUse> uses,
        ref bool dereferenced,
        HashSet<Variable> visitedVars)
    {
        if (!visitedVars.Add(v)) return;
        if (!varUsers!.TryGetValue(v, out var users)) return;

        // value 是 currentSym 或它的一段时的低位。
        int? Low(Sym value) => ReferenceEquals(value, currentSym) ? 0
            : value is SliceSym slice && ReferenceEquals(SymTable.Resolve(slice.Base), currentSym) ? slice.Low : null;
        void Typed(Sym value, TypeRef type)
        {
            if (Low(value) is { } low) uses.Add(origin with { Bit = origin.Bit + low, Width = value.Width, Type = type });
        }
        // 经返回的指针访问内存；缓冲区内再经读出的指针访问的是别的内存。
        bool Accessed(Sym address, int width)
        {
            if (OffsetFrom(address, currentSym) is not { } offset) return IsDirectOrBaseOf(address, currentSym);
            if (!origin.Buffered) uses.Add(origin with { Bit = (int)offset * 8, Width = width, Type = null, Buffered = true });
            return true;
        }

        foreach (var stmt in users)
        {
            switch (stmt)
            {
                case Define d when d.Value is Use { Variable: var src } && src == v:
                    CollectReturnTypeUses(originCall, d.Target, currentSym, origin, uses, ref dereferenced, visitedVars);
                    break;
                case Phi phi when phi.Sources.Contains(v):
                    CollectReturnTypeUses(originCall, phi.Target, SymTable.Resolve(values.Of(phi.Target)), origin, uses, ref dereferenced, visitedVars);
                    break;
                case Return ret when !ManagedTypes.IsVoid(ReturnType) && ret.Pieces.Length > 0:
                    var retOps = values.Operands(ret);
                    var retContent = SymTable.Resolve(values.ReturnContent(ret, retOps,
                        types.ValueWidth(ReturnType) is > 0 and var w ? w : currentSym.Width));
                    Typed(retContent, ReturnType);
                    break;
                case Store store:
                    var storeOps = values.Operands(store);
                    if (storeOps.Count >= 2)
                    {
                        if (Accessed(SymTable.Resolve(storeOps[0]), store.Value.Width) && !origin.Buffered) dereferenced = true;
                        // 几个字段共用这些字节时，写进去的是哪一个的类型说不准。
                        if (Low(SymTable.Resolve(storeOps[1])) is not null && Locate(storeOps[0], store.Value.Width) is { } place && place.Path.All(Separate)
                            && (types.Kind(place.Type) != TypeKind.Struct || NonOverlappingLayout(place.Type))) Typed(SymTable.Resolve(storeOps[1]), place.Type);
                    }
                    break;
                case Call other when !ReferenceEquals(other, originCall):
                    var otherShape = shapes(other);
                    if (otherShape.Signature is { } otherSig && TryKnownCallee(other, otherShape) is { } otherCallee)
                    {
                        foreach (var (index, piece, cap) in CapturedValueArguments(other, otherSig))
                        {
                            var argSym = SymTable.Resolve(values.Syms.Slice(cap, 0, piece.Width));
                            if (Low(argSym) is not null) Typed(argSym, ArgumentType(other, otherCallee, index));
                        }
                        // 按引用或副本传入时，被调方收到的是单元里的内容，按所指的类型使用，与存进那个类型的位置一样。
                        foreach (var passed in otherSig.Arguments.Where(p => p.Transfer is Transfer.Reference or Transfer.Copy))
                            if (values.CellContent(other, passed, values.Arguments(other), write: false) is { } content)
                                Typed(SymTable.Resolve(content), ArgumentType(other, otherCallee, passed.Index) is var type && type is ByRefRef { Element: var element } ? element : type);
                    }
                    else if (other.Op is { } op && otherShape.IsRuntime)
                    {
                        if (op.Kind is OpKind.NullCheck or OpKind.IsInst or OpKind.IsInstArrayElement or OpKind.Unbox or OpKind.Throw or OpKind.ThrowManaged or OpKind.InterfaceInvokeData)
                        {
                            var ops = values.Operands(other);
                            // 这些操作要求对象引用：返回的指针指向缓冲区时不成立，按引用类型的用途记录。
                            if (ops.Count > 1 && ReferenceEquals(SymTable.Resolve(ops[1]), currentSym))
                            {
                                if (origin.Buffered) Typed(currentSym, types.Object);
                                else { dereferenced = true; uses.Add(origin with { Width = 64, Type = types.Object }); }
                            }
                        }
                    }
                    break;
                default:
                    foreach (var read in values.ReadsAt(stmt))
                        if (Accessed(SymTable.Resolve(read.Address), read.Width) && !origin.Buffered)
                        {
                            dereferenced = true;
                            if (stmt is Define { Value: Load } loaded && OffsetFrom(SymTable.Resolve(read.Address), currentSym) is { } at && ReferenceEquals(SymTable.Resolve(values.Of(loaded.Target)), read))
                                CollectReturnTypeUses(originCall, loaded.Target, read, origin with { Bit = (int)at * 8, Buffered = true }, uses, ref dereferenced, visitedVars);
                        }
                    break;
            }
        }
    }

    /// <summary>address 相对指针 pointer 的常量偏移；不是同一个根或含下标时为 null。</summary>
    private long? OffsetFrom(Sym address, Sym pointer)
    {
        if (ReferenceEquals(address, pointer)) return 0;
        if (pointer is LocalSym from) return address is LocalSym to && to.Space == from.Space && to.Offset >= from.Offset ? to.Offset - from.Offset : null;
        var (root, offset, index, _) = Decompose(address);
        return index is null && offset >= 0 && ReferenceEquals(SymTable.Resolve(root), pointer) ? offset : null;
    }

    private IEnumerable<(int Index, AbiPiece Piece, Sym Value)> CapturedValueArguments(Call call, MachineSignature signature)
    {
        var args = values.Arguments(call);
        foreach (var param in signature.Arguments)
        {
            if (param.Transfer != Transfer.Value || param.Pieces is not [var piece]) continue;
            if (values.CapturedInput(call, piece.Register, args) is { } value)
                yield return (param.Index, piece, value);
        }
    }

    private bool IsPendingConsumer(Call origin, Call consumer) =>
        !ReferenceEquals(consumer, origin)
        && consumer is { Op: null, Resolved: null, Kind: CallKind.Direct or CallKind.Tail, Target: Const }
        && shapes(consumer).IsFolded
        && Binding(consumer).SurvivingCandidates is { Count: > 1 };

    /// <summary>调用的各返回寄存器被读到第几位；没有人读的不在结果里。pendingOnly 时只算最终流进别的未定折叠调用的，那里按寄存器全宽读。</summary>
    private Dictionary<Storage, int> CollectReturnReadWidths(Call call, bool pendingOnly)
    {
        var widths = new Dictionary<Storage, int>();
        if (call.Kind is CallKind.Tail or CallKind.TailIndirect) return widths;
        var bits = pendingOnly ? ObservedBits.Of(values.Function, s => s is Call consumer && IsPendingConsumer(call, consumer) ? consumer.Arguments.Select(a => (a, a.Width)) : []) : Demanded();
        for (var r = 0; r < call.Defines.Length && r < call.Results.Length; r++)
            if (call.Defines[r] is { } result && call.Results[r].Bank != Bank.Local && bits.Mask(result) is var mask && mask != 0)
                widths[call.Results[r]] = Math.Max(widths.GetValueOrDefault(call.Results[r]), 128 - (int)UInt128.LeadingZeroCount(mask));
        return widths;
    }

    private ObservedBits? demanded;
    /// <summary>目标还没有定下、说不出按多宽读实参的调用；定下之后补上。</summary>
    private readonly List<Call> undemanded = [];

    /// <summary>各变量被读到第几位：调用按形参的声明宽度读，返回按返回类型读。随目标陆续定下，只会越读越宽。</summary>
    private ObservedBits Demanded()
    {
        if (demanded is null) return demanded = ObservedBits.Of(values.Function, Reads);
        var open = undemanded.ToArray();
        undemanded.Clear();
        foreach (var call in open)
            if (ArgumentReads(call) is { } reads) demanded.Observe(reads);
            else undemanded.Add(call);
        return demanded;
    }

    private IEnumerable<(Expr Operand, int Bits)>? Reads(Stmt statement)
    {
        switch (statement)
        {
            case Return { Pieces.Length: > 0 } ret when !ManagedTypes.IsVoid(ReturnType): return ret.Pieces.Select(p => (p.Value, ScalarIntegerBits(ReturnType) ?? p.Value.Width));
            case Call call:
                List<(Expr, int)> read = [(call.Target, call.Target.Width)];
                if (call.DelegateReceiver is { } receiver) read.Add((receiver, receiver.Width));
                if (ArgumentReads(call) is { } arguments) read.AddRange(arguments);
                else undemanded.Add(call);
                return read;
            default: return null;
        }
    }

    /// <summary>调用读取各实参的宽度；目标未知时为 null。</summary>
    private List<(Expr Operand, int Bits)>? ArgumentReads(Call call)
    {
        var shape = shapes(call);
        if (shape.Signature is { } signature && TryKnownCallee(call, shape) is { } callee)
            return [.. CapturedValueArguments(call, signature).Select(a => (Position: call.ArgumentIndex(a.Piece.Register), Bits: ScalarIntegerBits(ArgumentType(call, callee, a.Index)) ?? a.Piece.Width))
                .Where(a => a.Position >= 0 && a.Position < call.Arguments.Length).Select(a => (call.Arguments[a.Position], a.Bits))];
        return call.Op is not null && shape.IsRuntime ? [.. call.Arguments.Select(a => (a, a.Width))] : null;
    }

    private MethodRef? TryKnownCallee(Call other, CallShape otherShape)
    {
        if (other.Resolved is { } resolved) return resolved;
        if (callees.TryGetValue(other, out var cached) && cached.Method is not null) return cached.Method;
        if (otherShape.Candidates is [var single] && single.TypeArguments.Count == 0 && single.MethodArguments.Count == 0)
            return single;
        return null;
    }

    private bool IsDirectOrBaseOf(Sym address, Sym candidateRoot)
    {
        if (ReferenceEquals(address, candidateRoot)) return true;
        var (root, _, _, _) = Decompose(address);
        return ReferenceEquals(SymTable.Resolve(root), candidateRoot);
    }
}
