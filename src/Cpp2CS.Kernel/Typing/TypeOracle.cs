using Cpp2CS.Facts;
using Cpp2CS.Ir;
using Cpp2CS.Recovery.Calls;
using Cpp2CS.Recovery.Memory;
using Cpp2CS.Recovery.Values;

namespace Cpp2CS.Recovery.Typing;

public enum LocationKind : byte { Instance, Reference, Static, ThreadStatic, Element, Length, StringLength, StringChar, Local, Argument, MultiElement, Dimension, LowerBound }

/// <summary>
/// 一次读写指向的 IL 位置。Base：实例字段的对象、经引用访问的指针、数组或字符串，可寻址局部为单元起点的局部地址；
/// Index：元素下标（为 null 时下标为常量 ConstantIndex）；多维数组的元素由 Indices 给出各维下标，维长与下界的维号为 ConstantIndex；
/// Owner：静态字段所属类型；Path：从根位置进入值类型的字段链；Type：被访问值的类型。
/// </summary>
/// <summary>访问的一段：字段 Leaf 的 [FieldBit, FieldBit+Width) 位位于访问的第 Bit 位起。</summary>
public sealed record AccessPart(Location Leaf, int Bit, int FieldBit, int Width);

public sealed record Location(LocationKind Kind, Sym? Base, Sym? Index, long ConstantIndex, TypeRef? Owner, IReadOnlyList<FieldRef> Path, TypeRef Type)
{
    public Sym? ByteOffset { get; init; }
    /// <summary>无类型指针上的元素：字节偏移是 Index 乘以 sizeof(Type)（Kind 为 Reference）；访问元素的字段时按 sizeof(Element)，Path 从元素进入字段。</summary>
    public bool Strided { get; init; }
    /// <summary>Strided 访问元素中的字段时元素的类型（Type 是字段的类型）。</summary>
    public TypeRef? Element { get; init; }
    /// <summary>实例位置的根按这个类型看待（类型判断成立之后的对象，写出为 castclass）。</summary>
    public TypeRef? View { get; init; }
    /// <summary>多维数组元素各维的 int32 下标（Kind 为 MultiElement）。</summary>
    public IReadOnlyList<Sym>? Indices { get; init; }
    /// <summary>根是只包住一个数组引用的结构体值：按这个数组类型看待根（经表示链进入字段）。</summary>
    public TypeRef? Through { get; init; }
}

/// <summary>
/// 原子的类型与地址的位置。类型自下而上由定义给出：参数按签名，调用结果按被调用者，读取按位置，φ 取来源的汇合；
/// 常量和拼接没有自然类型，由使用处的期望类型决定。地址分解为根、常量偏移与比例下标，再按运行时布局解释为字段、元素或长度。
/// </summary>
public sealed partial class TypeOracle : Runtime.IRuntimeTyping
{
    private readonly ManagedTypes types;
    private readonly ProgramFacts facts;
    private readonly MethodRef method;
    private readonly Func<Call, CallShape> shapes;
    private readonly Dictionary<Sym, TypeRef?> memo = [];
    private readonly HashSet<Sym> active = [];
    private readonly Dictionary<Call, CallBinding> callees = new(ReferenceEqualityComparer.Instance);
    private readonly ValueModel values;
    private readonly MemoryLayout memory;
    private Dictionary<Cell, TypeRef?>? cellTypes;

    internal CallingConvention Convention => facts.Abi.Convention;
    internal IManagedAbi Abi => facts.Abi;
    internal RuntimeStructLayout RuntimeLayout => facts.RuntimeLayout;
    internal int TypeRevision => solution.Revision;

    public TypeOracle(ManagedTypes types, ProgramFacts facts, MethodRef method, Func<Call, CallShape> shapes, ValueModel values, MemoryLayout? memory = null)
    {
        this.types = types;
        this.facts = facts;
        this.method = method;
        this.shapes = shapes;
        this.values = values;
        this.memory = memory ?? new([]);
    }

    /// <summary>
    /// 地址逃逸的单元作为可寻址的 IL 局部时的类型：取自把单元起点作为 ref、副本实参或结果缓冲区的调用签名，
    /// 或以单元为装箱来源的类型；各处一致且大小覆盖单元时成立。类型比单元大时，多出来的范围里不能有别的单元：
    /// 那里的读写归别的局部，写成一个局部会丢掉对后半段的写入。
    /// </summary>
    public TypeRef? CellType(Cell cell)
    {
        // 不透明局部的类型由分配点给出；不透明返回值存放在调用者的缓冲区。
        if (cell.Space.Element is { } element) return element;
        if (cell.Space == LocalSpace.Result && SharedTypes.IsVariableSized(ReturnType)) return ReturnType;
        // 实参副本就是形参的值：单元覆盖整个对象时，类型由签名给出，不靠用法推断。
        if (cell.Space.Kind == LocalKind.Argument && cell.Start == 0 && Parameter(cell.Space.Argument) is { } parameter
            && types.Kind(parameter) == TypeKind.Struct && types.Size(parameter) == cell.Size) return parameter;
        if (cellTypes is null)
        {
            cellTypes = [];
            var evidence = new Dictionary<Cell, HashSet<TypeRef>>();
            var pointerCells = new HashSet<Cell>();
            void Note(Sym pointer, TypeRef? type)
            {
                if (type is null) return;
                var pending = new Stack<Sym>();
                var seen = new HashSet<Sym>();
                pending.Push(pointer);
                while (pending.Count > 0)
                {
                    var value = SymTable.Resolve(pending.Pop());
                    if (!seen.Add(value)) continue;
                    if (value is PhiSym phi)
                        foreach (var source in phi.Sources.OfType<Sym>()) pending.Push(source);
                    else if (value is OpSym { Op.Kind: OperatorKind.Select } select)
                        foreach (var source in select.Args.Skip(1)) pending.Push(source);
                    else if (value is LocalSym local && memory.Find(local.Space, local.Offset, 1) is { Promoted: false } target && target.Start == local.Offset)
                    {
                        if (!evidence.TryGetValue(target, out var set)) evidence[target] = set = [];
                        set.Add(type);
                    }
                }
            }
            foreach (var call in values.Function.Blocks.SelectMany(b => b.Statements).OfType<Call>())
            {
                var operands = values.Operands(call);
                if (call.Op is { Kind: OpKind.Box, Operand: TypeRef boxed } && operands.Count > 2) Note(operands[2], boxed);
                // 按次序选定的折叠调用，签名取自选定的候选。
                if ((shapes(call).Signature ?? (tieBreaks.TryGetValue(call, out var decided) && decided.Method is { } picked ? Abi.Machine(picked, out _) : null)) is not { } signature
                    || Callee(call) is not { } callee) continue;
                foreach (var value in signature.Indirections)
                {
                    var position = call.ArgumentIndex(value.Pieces[0].Register);
                    if (position < 0) continue;
                    var type = value.Index == MachineSignature.ReturnIndex ? callee.Concrete(callee.Method.ReturnType)
                        : value.Index < 0 ? callee.DeclaringType : callee.Concrete(callee.Method.Parameters[value.Index].Type);
                    Note(operands[1 + position], type is ByRefRef byRef ? byRef.Element : type);
                }
                foreach (var value in signature.Arguments.Where(a => a.Type is PointerRef))
                {
                    var position = call.ArgumentIndex(value.Pieces[0].Register);
                    if (position >= 0 && SymTable.Resolve(operands[1 + position]) is LocalSym local
                        && memory.Find(local.Space, local.Offset, 1) is { Promoted: false } target && target.Start == local.Offset)
                        pointerCells.Add(target);
                }
            }
            foreach (var (noted, set) in evidence)
                cellTypes[noted] = set.Count == 1 && set.First() is var t && (ManagedTypes.IsReferenceType(t) ? 8 : types.Size(t)) is var size && size >= noted.Size
                    && !memory.Cells.Any(c => c != noted && c.Space == noted.Space && c.Start < noted.Start + size && noted.Start < c.End) ? t : null;
            bool ScalarBits(Sym value) => value is ConstSym || TypeOf(value) is { } type
                && types.Kind(type) is TypeKind.Int or TypeKind.Bool or TypeKind.Float or TypeKind.Double
                || value is SliceSym slice && ScalarBits(slice.Base)
                || value is ConcatSym concat && concat.Parts.All(ScalarBits);
            var dominators = Cpp2CS.Machine.Ssa.Dominators.Compute(values.Function);
            // 原生指针传递的标量栈槽保留共同存储；完整初始化后的部分访问按位处理。
            foreach (var target in pointerCells.Where(c => !evidence.ContainsKey(c) && c.Size is 1 or 2 or 4 or 8))
            {
                bool InCell(Sym address) => Decompose(address) is (LocalSym l, var offset, null, _)
                    && l.Space == target.Space && l.Offset + offset >= target.Start && l.Offset + offset < target.End;
                bool FullCell(Sym address, int width) => Decompose(address) is (LocalSym l, var offset, null, _)
                    && l.Space == target.Space && l.Offset + offset == target.Start && width == target.Size * 8;
                bool WithinCell(Sym address, int width) => Decompose(address) is (LocalSym l, var offset, null, _)
                    && l.Space == target.Space && width > 0 && width % 8 == 0
                    && l.Offset + offset >= target.Start && l.Offset + offset + width / 8 <= target.End;
                var stores = values.Function.Blocks.SelectMany(b => b.Statements).OfType<Store>()
                    .Where(s => InCell(values.Operands(s)[0])).ToArray();
                if (stores.Length == 0 || stores.Any(s => !WithinCell(values.Operands(s)[0], s.Value.Width) || !ScalarBits(values.Operands(s)[1]))) continue;
                var complete = stores.Where(s => FullCell(values.Operands(s)[0], s.Value.Width)).ToArray();
                bool Initialized(Stmt at) => complete.Any(s => values.BlockOf(s) is var block && values.BlockOf(at) is var use
                    && (block == use ? block.Statements.IndexOf(s) < block.Statements.IndexOf(at) : dominators.Dominates(block.Index, use.Index)));
                if (stores.Any(s => !complete.Contains(s) && !Initialized(s))) continue;
                if (values.Function.Blocks.SelectMany(b => b.Statements).SelectMany(values.ReadsAt).Any(r => InCell(r.Address)
                    && (!WithinCell(r.Address, r.Width) || !FullCell(r.Address, r.Width) && !Initialized(r.Site)))) continue;
                cellTypes[target] = types.Integer(target.Size * 8, false);
            }
            // 收集证据时单元类型还不可用，这期间依赖单元类型得到的结果（按接收者选出的调用目标、经单元读取的类型）不能留用。
            memo.Clear();
            callees.Clear();
            parts.Clear();
            storeGroups.Clear();
        }
        return cellTypes.GetValueOrDefault(cell);
    }

    public ManagedTypes Types => types;
    public RuntimeStructLayout Layout => facts.RuntimeLayout;

    /// <summary>从接收者运行时类的虚表读取的方法；绑定仍需虚分派，不能当作静态类型上的直接方法。</summary>
    public MethodRef? VirtualMethod(Sym pointer, Sym receiver)
    {
        if (SymTable.Resolve(pointer) is not ReadSym { Width: 64 } read
            || Decompose(read.Address) is not (ReadSym { Width: 64 } klass, var offset, null, _)
            || offset < Layout.ClassVtable
            || (offset - Layout.ClassVtable) % Layout.VirtualInvokeDataSize is not (0 or 8)
            || Decompose(klass.Address) is not (var instance, 0, null, _)
            || TypeOf(receiver) is not { } owner || !ManagedTypes.IsReferenceType(owner)) return null;
        var slot = (int)((offset - Layout.ClassVtable) / Layout.VirtualInvokeDataSize);
        if (ReferenceEquals(SymTable.Resolve(instance), SymTable.Resolve(receiver)))
            return DispatchResolution.VirtualSlot(owner, slot, types, Substitute);
        // clang 可能把虚表读取留在接收者的同一类型值上：密封类型的运行时类唯一，虚表槽位也就唯一，
        // 接收者与读取虚表的对象静态类型相同时，槽位方法相同（例如返回接收者的调用后紧跟虚调用）。
        if (owner is DefinitionRef { Definition.IsValueType: false } receiverType
            && (receiverType.Definition.Attributes & System.Reflection.TypeAttributes.Sealed) != 0
            && TypeOf(instance) is DefinitionRef sourceType && sourceType.Equals(receiverType))
            return DispatchResolution.VirtualSlot(receiverType, slot, types, Substitute);
        return null;
    }

    public TypeRef? LocationType(Call call, int argument, int width) => argument < call.OriginalArgumentCount
        ? Locate(values.Operands(call)[argument + 1], width)?.Type : null;

    public FieldRef? FieldOperand(Call call, int argument) => argument < call.OriginalArgumentCount
        && SymTable.Resolve(values.Operands(call)[argument + 1]) is EntitySym { Symbol: { Kind: SymbolKind.Field, Value: FieldRef field } } ? field : null;

    public TypeRef Substitute(TypeRef type) => type.Substitute(method.TypeArguments, method.MethodArguments);

    public TypeRef? Parameter(int index) => index < 0
        ? (method.Method.Owner.IsValueType ? new ByRefRef(method.DeclaringType) : method.DeclaringType)
        : Substitute(method.Method.Parameters[index].Type);

    public TypeRef ReturnType => Substitute(method.Method.ReturnType);

    // ---- 调用目标 ----

    /// <summary>
    /// 调用的托管目标。共享代码的地址对应多个实例：调用传入的 MethodInfo 实参指名确切的实例时取它；
    /// 实例方法的接收者类型确定声明类型的类型实参时按接收者代入；相同代码折叠的候选按接收者与实参类型选择，
    /// 无法区分时取第一个（折叠的候选机器码相同）。
    /// </summary>
    public MethodRef? Callee(Call call) => Binding(call).Method;

    internal CallBinding Binding(Call call)
    {
        if (callees.TryGetValue(call, out var known) || tieBreaks.TryGetValue(call, out known)) return known;
        callees[call] = new(null, "调用目标依赖正在求解的类型");
        return callees[call] = ResolveCall(call);
    }

    private CallBinding ResolveCall(Call call)
    {
        var shape = shapes(call);
        if (call.Resolved is null && shape.IsFolded)
            return ResolveFoldedCall(call, shape, values.Arguments(call));
        var candidates = shape.Candidates;
        if (candidates.Count == 0) return new(null, shape.TargetProblem ?? "未取得托管调用目标");
        var operands = values.Operands(call);
        Sym? Register(Storage storage) => call.ArgumentIndex(storage) is var k and >= 0 && k + 1 < operands.Count ? operands[1 + k] : null;
        Sym? StackInfo() => call.Memory.FirstOrDefault(m => !m.Write && m.Value == MachineSignature.MethodInfoIndex) is { } access
            && call.ArgumentIndex(access.Cell) is var cell and >= 0 && cell + 1 < operands.Count
            ? values.Syms.Slice(operands[1 + cell], access.CellBit, access.Width) : null;
        if (shape.Signature?.MethodInfo is { } info && (info.Register.Bank == Bank.Stack ? StackInfo() : Register(info.Register)) is { } infoSym
            && SymTable.Resolve(infoSym) is EntitySym { Symbol: { Kind: SymbolKind.Method, Value: MethodRef exact } }
            && candidates.Any(c => c.Method == exact.Method))
            return new(InContext(exact), "隐藏 MethodInfo 指名入口候选");
        // 约束调用的 RGCTX 项指名接收者的确切类型，折叠的候选里取声明在该类型上的方法。
        if (shape.Signature?.MethodInfo is { Register.Bank: not Bank.Stack } constrainedInfo && Register(constrainedInfo.Register) is { } constrainedSym
            && SymTable.Resolve(constrainedSym) is EntitySym { Symbol: { Kind: SymbolKind.Constrained, Value: ValueTuple<TypeRef, MethodRef> { Item1: DefinitionRef constrained } } }
            && candidates.FirstOrDefault(c => c.Method.Owner == constrained.Definition) is { } implementation)
            return new(InContext(implementation with { TypeArguments = constrained.Arguments }), "约束 RGCTX 指名入口候选");
        var receiver = shape.Signature?.This is { } self && self.Pieces[0].Register.Bank == Bank.Gpr ? Register(self.Pieces[0].Register) : null;
        if (call is { Op.Kind: OpKind.CallDelegate, DelegateReceiver: not null } && 1 + call.Arguments.Length < operands.Count)
            receiver = operands[1 + call.Arguments.Length];
        var receiverType = receiver is not null ? TypeOf(receiver) : null;
        if (receiverType is ByRefRef byRef) receiverType = byRef.Element;
        var arguments = shape.Signature?.Arguments.Select(a => a.Transfer == Transfer.Value && a.Pieces.Length == 1 && a.Pieces[0].Register.Bank != Bank.Stack
            ? Register(a.Pieces[0].Register) : null).ToArray() ?? [];
        var chosen = candidates.Count == 1 ? candidates[0]
            : candidates.Where(c => Compatible(c, receiverType, arguments)).OrderBy(c => Distance(receiverType, c.DeclaringType)).FirstOrDefault() ?? candidates[0];
        if (receiverType is DefinitionRef owner && !chosen.Method.IsStatic) chosen = Specialize(chosen, owner);
        // 同一泛型类型上的静态方法：共享实例的类型实参换成当前方法体的类型实参。
        if (chosen.Method.IsStatic && chosen.Method.Owner.GenericParameters.Count > 0
            && chosen.Method.Owner == method.Method.Owner && method.TypeArguments.Count == chosen.Method.Owner.GenericParameters.Count)
            chosen = chosen with { TypeArguments = method.TypeArguments };
        chosen = chosen.OnReceiverInstance(receiverType);
        return new(BindPlaceholders(chosen, arguments), "调用现场与入口候选一致");
    }

    /// <summary>调用的接收者寄存器确实被被调方读取；寄存器被证明未用时实参由调用点合成，不构成对该值的访问。</summary>
    public bool ReceiverUsed(Call call)
    {
        var shape = shapes(call);
        if (shape.Signature?.This is not { } self || self.Pieces.Length == 0) return false;
        return !self.Pieces.All(p => shape.Unused.Contains(p.Register));
    }

    /// <summary>
    /// 完全共享入口的候选以占位类型作类型实参。不读 MethodInfo 的被调方（如不用 RGCTX 的构造函数）调用点上没有实例实体，
    /// 占位按实参的静态类型代入：原生代码相同，而 IL 要写确切的实例。没有实参能确定的占位保持原样。
    /// </summary>
    private MethodRef BindPlaceholders(MethodRef candidate, IReadOnlyList<Sym?> arguments)
    {
        if (!candidate.TypeArguments.Any(SharedTypes.IsFullyShared)) return candidate;
        var bound = candidate.TypeArguments.ToArray();
        void Unify(TypeRef formal, TypeRef actual)
        {
            switch (formal, actual)
            {
                case (GenericParameterRef { IsMethod: false } parameter, _) when parameter.Position < bound.Length && SharedTypes.IsFullyShared(bound[parameter.Position]):
                    bound[parameter.Position] = actual;
                    break;
                case (ArrayRef a, ArrayRef b): Unify(a.Element, b.Element); break;
                case (ByRefRef a, ByRefRef b): Unify(a.Element, b.Element); break;
                case (PointerRef a, PointerRef b): Unify(a.Element, b.Element); break;
                case (DefinitionRef a, DefinitionRef b) when a.Definition == b.Definition && a.Arguments.Count == b.Arguments.Count:
                    foreach (var (x, y) in a.Arguments.Zip(b.Arguments)) Unify(x, y);
                    break;
            }
        }
        var offset = candidate.Method.IsStatic ? 0 : 1;
        for (var i = 0; i < candidate.Method.Parameters.Count && i + offset < arguments.Count; i++)
            if (arguments[i + offset] is { } argument && TypeOf(argument) is { } actual) Unify(candidate.Method.Parameters[i].Type, actual);
        return candidate with { TypeArguments = bound };
    }

    /// <summary>方法自身的 RGCTX 项写的是元数据里的类型参数，代入当前入口的实参后才带上原生布局见证。</summary>
    private MethodRef InContext(MethodRef callee) => callee with
    {
        TypeArguments = callee.TypeArguments.Select(Substitute).ToArray(),
        MethodArguments = callee.MethodArguments.Select(Substitute).ToArray(),
    };

    /// <summary>接收者类型沿基类链到声明类型的距离；不在链上时为最大。</summary>
    private static int Distance(TypeRef? receiver, TypeRef owner)
    {
        var distance = 0;
        for (TypeRef? current = receiver; current is DefinitionRef d; current = d.Definition.BaseType?.Substitute(d.Arguments, []), distance++)
            if (d.Definition == (owner as DefinitionRef)?.Definition) return distance;
        return int.MaxValue;
    }

    /// <summary>接收者的基类链上找到方法的声明类型时，以其类型实参代入。</summary>
    private static MethodRef Specialize(MethodRef candidate, DefinitionRef receiver)
    {
        if (candidate.Method.Owner.GenericParameters.Count == 0) return candidate;
        for (TypeRef? current = receiver; current is DefinitionRef d; current = d.Definition.BaseType?.Substitute(d.Arguments, []))
            if (d.Definition == candidate.Method.Owner) return candidate with { TypeArguments = d.Arguments };
        return candidate;
    }

    private bool Compatible(MethodRef candidate, TypeRef? receiver, IReadOnlyList<Sym?> arguments)
    {
        var offset = candidate.Method.IsStatic ? 0 : 1;
        if (!candidate.Method.IsStatic && receiver is not null && ManagedTypes.IsReferenceType(receiver)
            && !types.IsAssignable(receiver, candidate.DeclaringType)) return false;
        for (var i = 0; i < candidate.Method.Parameters.Count && i + offset < arguments.Count; i++)
            if (arguments[i + offset] is { } argument && TypeOf(argument) is { } actual && ManagedTypes.IsReferenceType(actual)
                && candidate.Method.Parameters[i].Type.Substitute(candidate.TypeArguments, candidate.MethodArguments) is var expected
                && ManagedTypes.IsReferenceType(expected) && !types.IsAssignable(actual, expected)) return false;
        return true;
    }


    // ---- 原子的类型 ----

    public TypeRef? TypeOf(Sym sym)
    {
        sym = SymTable.Resolve(sym);
        if (memo.TryGetValue(sym, out var known)) return known;
        if (!active.Add(sym)) return null;
        var type = Natural(sym);
        active.Remove(sym);
        if (sym is not PhiSym || type is not null) memo[sym] = type;
        return type;
    }

    private TypeRef? Natural(Sym sym)
    {
        switch (sym)
        {
            case ArgSym arg:
                return Parameter(arg.Index);
            case LocalSym local when memory.Find(local.Space, local.Offset, 1) is { Promoted: false } cell
                && cell.Start == local.Offset && CellType(cell) is { } cellType:
                return new ByRefRef(cellType);
            case EntitySym { Symbol: { Kind: SymbolKind.String } }:
                return types.String;
            case EntitySym { Symbol: { Kind: SymbolKind.Type } }:
                return types.RuntimeTypeHandle;
            case EntitySym { Symbol: { Kind: SymbolKind.Field } }:
                return types.RuntimeFieldHandle;
            case ResultSym result when result.Index == 0:
                return ResultType(result.Site);
            case OutSym output when !shapes(output.Site).IsRuntime && Callee(output.Site) is { } callee:
                return output.Argument == MachineSignature.ReturnIndex ? callee.Concrete(callee.Method.ReturnType)
                    : output.Argument == -1 && callee.Method.Owner.IsValueType ? callee.DeclaringType
                    : (output.Argument < 0 ? null : callee.Concrete(callee.Method.Parameters[output.Argument].Type)) is ByRefRef byRef ? byRef.Element : null;
            case ReadSym read when Decompose(read.Address) is (ResultSym { Site.Op.Kind: OpKind.BeginCatch }, 0, null, _):
                return types.Corlib("System.Exception");
            case ReadSym read:
                return Locate(read.Address, read.Width)?.Type ?? (NarrowRead(read) is not null ? types.Integer(read.Width, true) : null);
            case ConcatSym concat when CompositeRead(concat) is { } whole:
                return TypeOf(whole);
            case PhiSym phi:
                return solution.Types.TryGetValue(phi, out var solved) ? solved : Lower(phi);
            case OpSym op:
                return OperatorType(op) ?? (op.Width is 8 or 16 or 32 or 64 && op.Op.Kind is OperatorKind.Select or OperatorKind.Binary or OperatorKind.Unary
                    ? types.Integer(op.Width, true) : null);
            case SliceSym { Base: ReadSym read } slice when Part(read, slice.Low, slice.Width) is { } part:
                return part.Type;
            case SliceSym slice when TypeOf(slice.Base) is { } baseType:
                return types.Kind(baseType) == TypeKind.Struct && FieldAt(baseType, slice.Low / 8 + Layout.ObjectHeaderSize, slice.Width, false, false) is var (_, fieldType) ? fieldType
                    : slice.Width == 1 ? types.Boolean : slice.Width is 8 or 16 or 32 or 64 ? types.Integer(slice.Width, false) : null;
        }
        return null;
    }

    // ---- φ 的类型约束 ----

    private Dictionary<PhiSym, HashSet<TypeRef>> uses = [];
    private readonly TypeSolution solution = new();

    /// <summary>φ 在使用处被要求的类型，由独立用途分析记录。</summary>
    public void Use(PhiSym phi, TypeRef type)
    {
        if (!uses.TryGetValue(phi, out var set)) uses[phi] = set = [];
        set.Add(type);
    }

    /// <summary>
    /// 以记录的使用求解 φ 的类型：下界是来源定义类型的汇合；下界满足全部使用时取下界；
    /// 否则取能容纳全部定义、又满足全部使用的最具体的使用类型；没有定义时取满足全部使用的最具体者；
    /// 都不成立时保留下界，由使用处转换或报洞。求解后清除依赖类型的缓存，使用记录重新开始。
    /// </summary>
    internal TypeSolveState Solve()
    {
        ClearCaches();
        var next = new Dictionary<PhiSym, TypeRef?>();
        foreach (var phi in uses.Keys.Concat(solution.Types.Keys).Distinct().ToArray())
            next[phi] = Resolve(phi, Lower(phi), uses.GetValueOrDefault(phi) ?? [], phi.Width);
        var state = solution.Accept(next);
        uses = [];
        ClearCaches();
        return state;
    }

    private void ClearCaches()
    {
        memo.Clear();
        callees.Clear();
        parts.Clear();
        storeGroups.Clear();
        cursors.Clear();
        offsetCursors.Clear();
        cellTypes = null;
        coverings.Clear();
        slotContents.Clear();
        observedVars = null;
        varUsers = null;
    }

    /// <summary>φ 的下界：来源定义类型的汇合；没有引用、托管指针或指针类型时，来源可能都是位置的地址。</summary>
    private TypeRef? Lower(PhiSym phi)
    {
        var joined = Joined(phi);
        return joined is null || types.Kind(joined) == TypeKind.Int ? AddressMerge(phi) ?? joined : joined;
    }

    /// <summary>来源（除自身、常量与未定义外）定义类型的汇合；来源之间没有公共类型时为 null。</summary>
    private TypeRef? Joined(PhiSym phi)
    {
        TypeRef? joined = null;
        var steps = new List<Sym>();
        foreach (var source in phi.Sources)
        {
            if (source is null || SymTable.Resolve(source) is var s && (ReferenceEquals(s, phi) || s is ConstSym or UndefSym)) continue;
            if (s is PhiSym && active.Contains(s)) continue;
            if (s is OpSym { Op: { Kind: OperatorKind.Binary, Binary: BinOp.Add or BinOp.Sub } } step && ReferenceEquals(SymTable.Resolve(step.Args[0]), phi) && SymTable.Resolve(step.Args[1]) is ConstSym)
            {
                steps.Add(source);
                continue;
            }
            var t = TypeOf(source);
            if (t is null) continue;
            joined = joined is null ? t : Join(joined, t);
            if (joined is null) return null;
        }
        // 循环里的 p = p + k：指针递增之后还是指针。这时求它的类型会因 φ 还在求解而按整数算，所以不看；整数计数器照常由它给出类型。
        if (joined is PointerRef) return joined;
        foreach (var source in steps)
        {
            var t = TypeOf(source);
            if (t is null) continue;
            joined = joined is null ? t : Join(joined, t);
            if (joined is null) return null;
        }
        return joined;
    }

    private TypeRef? Resolve(PhiSym phi, TypeRef? lower, IReadOnlyCollection<TypeRef> used, int width)
    {
        if (used.Count == 0) return lower;
        if (lower is not null && used.All(u => Fits(lower, u))) return lower;
        bool DefinitionsFit(TypeRef candidate) =>
            lower is null || Fits(lower, candidate)
            || (lower is not null && ManagedTypes.IsReferenceType(lower) && ManagedTypes.IsReferenceType(candidate)
                && SourceTypesFit(phi, candidate));
        var candidates = used.Where(u => DefinitionsFit(u) && used.All(v => Fits(u, v))).ToArray();
        return candidates.FirstOrDefault(c => candidates.All(d => Fits(c, d))) ?? lower;
    }

    /// <summary>
    /// 各来源类型的实际取值能否直接用作 candidate：联合下界沿基类链落到 object 时，公共接口仍由来源类型给出；
    /// 装箱结果是引用，按装箱类型能否赋给引用类型判断；null/未定义不约束。
    /// </summary>
    private bool SourceTypesFit(PhiSym phi, TypeRef candidate)
    {
        var typed = 0;
        foreach (var source in phi.Sources)
        {
            if (source is null) continue;
            var sym = SymTable.Resolve(source);
            if (ReferenceEquals(sym, phi) || sym is ConstSym or UndefSym || sym is PhiSym nested && active.Contains(nested)) continue;
            if (sym is ResultSym { Index: 0 } result && result.Site.Op?.Kind == OpKind.Box && ClassOperand(result.Site) is { } boxed)
            {
                if (!boxed.Equals(candidate) && !types.IsBoxAssignable(boxed, candidate)) return false;
                typed++;
                continue;
            }
            if (TypeOf(sym) is not { } actual) continue;
            if (!Fits(actual, candidate)) return false;
            typed++;
        }
        return typed > 0;
    }

    /// <summary>a 的值可直接用作 b：相同、可赋值，或同宽的整数类（IL 栈上 bool、整数、枚举与 char 同为整数）。</summary>
    private bool Fits(TypeRef a, TypeRef b) => a.Equals(b) || types.IsAssignable(a, b)
        || types.Kind(a) is TypeKind.Int or TypeKind.Bool && types.Kind(b) is TypeKind.Int or TypeKind.Bool && types.Bits(a) == types.Bits(b);

    /// <summary>定义与使用都不约束的值按 IL 栈语义解释为同宽整数，1 位为 bool。只在取值的类型时作缺省，不参与汇合。</summary>
    public TypeRef? Unconstrained(int width) => width == 1 ? types.Boolean : width is 8 or 16 or 32 or 64 ? types.Integer(width, true) : null;

    /// <summary>非标准位宽的模整数运算用能容纳该位片的 IL 整数承载，结果须按原位宽掩码。</summary>
    public TypeRef? ModularArithmetic(OpSym value) => value.Width is > 1 and < 64 and not (8 or 16 or 32)
        && (value.Op.Kind == OperatorKind.Binary && value.Op.Binary is BinOp.Add or BinOp.Sub or BinOp.Mul or BinOp.And or BinOp.Or or BinOp.Xor
            || value.Op.Kind == OperatorKind.Unary && value.Op.Unary is UnOp.Not or UnOp.Neg)
        ? value.Width <= 32 ? types.Int32 : types.Int64 : null;

    private TypeRef? ResultType(Call call)
    {
        if (call.Op is { } op && shapes(call).IsRuntime)
            return Runtime.RuntimeOps.Of(op.Kind)?.ResultType?.Invoke(call, this);
        return Callee(call) is { } callee && callee.Concrete(callee.Method.ReturnType) is var ret && !ManagedTypes.IsVoid(ret) ? ret : null;
    }

    /// <summary>运行时操作的类操作数：L2 写入的 Operand，否则为实参符号值中的类实体。</summary>
    public TypeRef? ClassOperand(Call call) => call.Op?.Operand as TypeRef
        ?? values.Operands(call).Skip(1).Take(call.Arguments.Length).Select(SymTable.Resolve).OfType<EntitySym>()
            .FirstOrDefault(e => e.Symbol.Kind == SymbolKind.Class)?.Symbol.Value as TypeRef;

    public DefinitionRef? ExceptionType(string fullName) =>
        (types.CorlibDefinition(fullName) ?? facts.Model.Types.FirstOrDefault(t => t.FullName == fullName && t.GenericParameters.Count == 0)) is { } definition
            ? new DefinitionRef(definition, []) : null;

    private TypeRef? OperatorType(OpSym op)
    {
        switch (op.Op.Kind)
        {
            case OperatorKind.Compare or OperatorKind.And or OperatorKind.Or or OperatorKind.Not:
                return types.Boolean;
            case OperatorKind.Select when PinnedArray(op) is var (_, pinned):
                return new PointerRef(pinned.Element);
            case OperatorKind.Select:
                return Defined(op.Args[1]) is { } a ? (Defined(op.Args[2]) is { } b ? Join(a, b) : a) : Defined(op.Args[2]);
            case OperatorKind.Binary when op.Op.Binary is BinOp.FAdd or BinOp.FSub or BinOp.FMul or BinOp.FDiv or BinOp.FMin or BinOp.FMax or BinOp.FMinNumber or BinOp.FMaxNumber:
                return op.Width == 32 ? types.Single : types.Double;
            case OperatorKind.Unary when op.Op.Unary >= UnOp.FNeg:
                return op.Width == 32 ? types.Single : types.Double;
            case OperatorKind.Binary or OperatorKind.Unary:
                {
                    if (op.Width == 1 && op.Op.Kind == OperatorKind.Binary && op.Op.Binary is BinOp.And or BinOp.Or or BinOp.Xor) return types.Boolean;
                    // 补码的加减乘与按位运算不决定有无符号：操作数有同宽整数类型时沿用，否则不给定义类型，由使用处决定。
                    // 只有带符号或无符号语义的运算给出类型。
                    var operand = TypeOf(op.Args[0]);
                    if (operand is not null && types.Kind(operand) is TypeKind.Int && types.Bits(operand) == op.Width) return operand;
                    // 指针与托管引用加减字节偏移仍保持指针或托管引用类型。
                    if (op.Op is { Kind: OperatorKind.Binary, Binary: BinOp.Add or BinOp.Sub })
                    {
                        var other = TypeOf(op.Args[1]);
                        if (operand is PointerRef or ByRefRef && other is not (ByRefRef or PointerRef)) return operand;
                        if (op.Op.Binary == BinOp.Add && other is PointerRef or ByRefRef && operand is not (ByRefRef or PointerRef)) return other;
                    }
                    if (op.Width is not (8 or 16 or 32 or 64) || op.Op.Kind != OperatorKind.Binary) return null;
                    return op.Op.Binary switch
                    {
                        BinOp.SDiv or BinOp.SRem or BinOp.AShr => types.Integer(op.Width, true),
                        BinOp.UDiv or BinOp.URem or BinOp.LShr => types.Integer(op.Width, false),
                        _ => null,
                    };
                }
            case OperatorKind.Convert:
                return op.Op.Conversion switch
                {
                    ConvKind.SIntToFloat or ConvKind.UIntToFloat or ConvKind.FloatToFloat => op.Width == 32 ? types.Single : types.Double,
                    ConvKind.FloatToSInt or ConvKind.SignExtend when op.Width is 8 or 16 or 32 or 64 => types.Integer(op.Width, true),
                    ConvKind.FloatToUInt when op.Width is 8 or 16 or 32 or 64 => types.Integer(op.Width, false),
                    _ => null,
                };
        }
        return null;
    }

    /// <summary>
    /// 选择的一路给出的定义类型：常量与未定义值不约束（同 φ 的下界）；运算只取由语义给出的类型，不取同宽整数的缺省。
    /// </summary>
    public TypeRef? Defined(Sym arm) => SymTable.Resolve(arm) switch
    {
        ConstSym or UndefSym => null,
        OpSym op => OperatorType(op),
        var other => TypeOf(other),
    };

    /// <summary>两个定义类型的汇合：相同取自身；引用类型沿基类链取最近公共超类；同宽整数取前者。</summary>
    public TypeRef? Join(TypeRef a, TypeRef b)
    {
        if (a.Equals(b)) return a;
        // 表示链上的两层是同一段位，合流处保留外层类型。
        if (Inside(a, b) is not null) return a;
        if (Inside(b, a) is not null) return b;
        if (types.IsAssignable(a, b)) return b;
        if (types.IsAssignable(b, a)) return a;
        if (ManagedTypes.IsReferenceType(a) && ManagedTypes.IsReferenceType(b))
        {
            for (TypeRef? current = a; current is DefinitionRef d; current = d.Definition.BaseType?.Substitute(d.Arguments, []))
                if (types.IsAssignable(b, current)) return current;
            return types.Object;
        }
        if (types.Kind(a) is TypeKind.Int or TypeKind.Bool && types.Kind(b) is TypeKind.Int or TypeKind.Bool && types.Bits(a) == types.Bits(b))
            // 布尔与同宽的整数：合并后的值可以是 0 和 1 以外的数，按整数看待。
            return types.Kind(a) == TypeKind.Bool ? b : a;
        return null;
    }

    // ---- 表示 ----

    private readonly Dictionary<TypeRef, IReadOnlyList<(IReadOnlyList<FieldRef> Path, TypeRef Type)>> representations = [];

    /// <summary>
    /// 类型的表示链：值类型恰由一个与自身同宽的实例字段组成（无填充、无其他字段）时，它与该字段的机器位型相同，
    /// 同一段位可在任一层读写。链从类型自身开始，逐层进入唯一字段，Path 为相对类型自身的字段链；引用类型字段按指针宽度计。
    /// </summary>
    public IReadOnlyList<(IReadOnlyList<FieldRef> Path, TypeRef Type)> Representation(TypeRef type)
    {
        if (representations.TryGetValue(type, out var known)) return known;
        var chain = new List<(IReadOnlyList<FieldRef> Path, TypeRef Type)> { ([], type) };
        var current = type;
        while (chain.Count < 16 && current is DefinitionRef definition && types.Kind(definition) == TypeKind.Struct
            && types.Layouts.Of(definition) is { Fields: [var slot] } && slot.Offset == Layout.ObjectHeaderSize
            && types.Size(definition) == (ManagedTypes.IsReferenceType(slot.Type) ? 8 : types.Size(slot.Type)))
        {
            chain.Add(([.. chain[^1].Path, new FieldRef(slot.Field, definition)], slot.Type));
            current = slot.Type;
        }
        return representations[type] = chain;
    }

    /// <summary>inner 是 outer 表示链上更内的一层时，从 outer 到它的字段链。</summary>
    public (IReadOnlyList<FieldRef> Path, TypeRef Type)? Inside(TypeRef outer, TypeRef inner)
    {
        var chain = Representation(outer);
        for (var i = 1; i < chain.Count; i++)
            if (chain[i].Type.Equals(inner)) return chain[i];
        // 显式重叠布局可以同时提供整值字段和字节字段；整值字段仍覆盖同一段位。
        if (outer is DefinitionRef definition
            && (definition.Definition.Attributes & System.Reflection.TypeAttributes.LayoutMask) == System.Reflection.TypeAttributes.ExplicitLayout
            && types.Layouts.Of(definition) is { } layout)
            foreach (var field in layout.Fields)
                if (field.Offset == Layout.ObjectHeaderSize && field.Type.Equals(inner)
                    && StorageBits(inner) == types.Size(outer) * 8)
                    return ([new FieldRef(field.Field, definition)], inner);
        return null;
    }

    /// <summary>无填充、逐字段同宽的两个值类型可通过对应字段复制，不把不同类型直接当作同一个 IL 值。</summary>
    public IReadOnlyList<(IReadOnlyList<FieldRef> Source, TypeRef SourceType, IReadOnlyList<FieldRef> Target, TypeRef TargetType)>?
        FieldCopy(DefinitionRef source, DefinitionRef target)
    {
        if (types.Kind(source) != TypeKind.Struct || types.Kind(target) != TypeKind.Struct || types.Size(source) != types.Size(target)) return null;
        var from = types.Leaves(source).OrderBy(l => l.Offset).ToArray();
        var to = types.Leaves(target).OrderBy(l => l.Offset).ToArray();
        if (from.Length == 0 || from.Length != to.Length) return null;
        var copied = new List<(IReadOnlyList<FieldRef>, TypeRef, IReadOnlyList<FieldRef>, TypeRef)>();
        var at = 0;
        foreach (var (a, b) in from.Zip(to))
        {
            var width = StorageBits(a.Type);
            if (a.Offset * 8 != at || b.Offset != a.Offset || width != StorageBits(b.Type) || width <= 0) return null;
            if (!a.Type.Equals(b.Type) && !(types.Kind(a.Type) is TypeKind.Int or TypeKind.Bool or TypeKind.Float or TypeKind.Double
                && types.Kind(b.Type) is TypeKind.Int or TypeKind.Bool or TypeKind.Float or TypeKind.Double)) return null;
            copied.Add((a.Path, a.Type, b.Path, b.Type));
            at += width;
        }
        return at == types.Size(target) * 8 ? copied : null;
    }

    /// <summary>按数组访问的值的数组类型：数组本身，或只包住一个数组引用的结构体值（它的位就是这个引用）。</summary>
    private ArrayRef? ArrayView(Sym value) => TypeOf(value) switch
    {
        ArrayRef array => array,
        DefinitionRef wrapper when types.Kind(wrapper) == TypeKind.Struct && Representation(wrapper) is [_, _, ..] && Innermost(wrapper).Type is ArrayRef inner => inner,
        _ => null,
    };

    /// <summary>表示链的最内层：值类型最终包住的标量或非单字段类型。</summary>
    public (IReadOnlyList<FieldRef> Path, TypeRef Type) Innermost(TypeRef type) => Representation(type)[^1];

    // ---- 位置 ----

    /// <summary>地址的根、常量偏移与比例下标。</summary>
    public (Sym Root, long Offset, Sym? Index, int Scale) Decompose(Sym address)
    {
        var terms = AddressTerms(address);
        if (terms.Root is PhiSym phi && terms.Index is null && Cursor(phi) is { } cursor)
            return (cursor.Array!, terms.Offset + cursor.Offset, cursor.Index, cursor.Size);
        if (RebasedCursor(address) is { } rebased)
            return (rebased.Array!, rebased.Offset, rebased.Index, rebased.Size);
        // GetAt/SetAt 的数组头偏移可能已在循环外加到基址，循环内只递推相对数据区的字节数。
        if (terms.Index is PhiSym bytes && terms.Scale == 1 && ArrayView(terms.Root) is { } array
            && OffsetCursor(bytes, ElementSize(array.Element), array.IsVector && terms.Offset >= Layout.ArrayData ? 0 : Layout.ArrayData) is { } walked)
            return (terms.Root, terms.Offset + walked.Offset, walked.Index, walked.Size);
        return terms;
    }

    private (Sym Root, long Offset, Sym? Index, int Scale) AddressTerms(Sym address)
    {
        address = SymTable.Resolve(address);
        if (address is LocalSym local) return (local, 0, null, 0);
        var terms = new List<Sym>();
        Flatten(address, terms);
        // 低位是非零常量的拼接（比例下标与元素内偏移按位或成）：拆成常量偏移和低位为零的比例下标，两者不重叠，和与或相同。
        for (var i = terms.Count - 1; i >= 0; i--)
            if (terms[i] is ConcatSym { Parts: [ConstSym { Value: not 0 } inside, _, ..] } packed && inside.Width < 8)
            {
                terms[i] = values.Syms.Concat(values.Syms.Const(0, inside.Width), values.Syms.Slice(packed, inside.Width, packed.Width - inside.Width));
                terms.Add(values.Syms.Const(inside.Value, 64));
            }
        long offset = 0;
        Sym? root = null, index = null;
        var scale = 0;
        var variable = terms.Where(t => t is not ConstSym).ToArray();
        foreach (var term in terms)
        {
            if (term is ConstSym c) { offset += c.Signed; continue; }
            if (Scaled(term) is var (scaled, factor) && factor > 1)
            {
                if (index is null) { (index, scale) = (scaled, factor); continue; }
                // 同一下标的两个倍数分开相加（x*8 + x*4）：系数相加。
                if (SameIndex(index, scaled)) { (index, scale) = (Restored(values.Syms, index), scale + factor); continue; }
                if (root is not null)
                {
                    (index, scale) = Combine(index, scale, scaled, factor);
                    continue;
                }
            }
            if (variable.Length == 1) { root = term; continue; }
            if (root is null && IsAddressRoot(term)) { root = term; continue; }
            if (index is null) { (index, scale) = (term, 1); continue; }
            if (root is not null)
            {
                (index, scale) = Combine(index, scale, term, 1);
                continue;
            }
            root ??= term;
        }
        if (root is LocalSym { Space.Kind: LocalKind.Frame } frame && index is null
            && values.Environment.Frame(values.Syms, frame.Offset + offset) is LocalSym { Space.Kind: not LocalKind.Frame } mapped)
            return (mapped, 0, null, 0);
        return (root ?? address, offset, index, scale);

        (Sym Index, int Scale) Combine(Sym left, int leftScale, Sym right, int rightScale)
        {
            var scale = Gcd(leftScale, rightScale);
            Sym Scaled(Sym value, int factor)
            {
                // 补不回来的按符号扩展：移出的高位在界内时都与符号位相同。
                var extended = values.Syms.Convert(ConvKind.SignExtend, Restored(values.Syms, value), 64);
                return factor == 1 ? extended : values.Syms.Binary(BinOp.Mul, extended, values.Syms.Const((ulong)factor, 64), 64);
            }
            return (values.Syms.Binary(BinOp.Add, Scaled(left, leftScale / scale), Scaled(right, rightScale / scale), 64), scale);
        }

        static int Gcd(int a, int b)
        {
            while (b != 0) (a, b) = (b, a % b);
            return Math.Abs(a);
        }
    }

    private void Flatten(Sym sym, List<Sym> terms)
    {
        sym = SymTable.Resolve(sym);
        if (sym is OpSym { Op.Kind: OperatorKind.Binary } add && add.Op.Binary == BinOp.Add)
        {
            Flatten(add.Args[0], terms);
            Flatten(add.Args[1], terms);
        }
        else if (sym is OpSym { Width: 64, Op.Kind: OperatorKind.Binary, Args: [var inner, ConstSym { Value: > 1 and <= 4096 } factor] } mul
            && mul.Op.Binary == BinOp.Mul
            && SymTable.Resolve(inner) is OpSym { Width: 64, Op.Kind: OperatorKind.Binary, Args: [var left, ConstSym c] } innerAdd
            && innerAdd.Op.Binary == BinOp.Add)
        {
            Flatten(values.Syms.Binary(BinOp.Mul, left, factor, 64), terms);
            terms.Add(values.Syms.Const(unchecked(c.Value * factor.Value), 64));
        }
        else terms.Add(sym);
    }

    /// <summary>
    /// 左移或乘常量的下标：低位补零的拼接、或乘以常量。被移位的部分本身是同一下标几个倍数之和时（x + (x &lt;&lt; 1)，
    /// 编译器把乘 3、5、9 写成移位加），或本身又乘了常量时（(x * 8) &lt;&lt; 2），系数相乘，元素大小不是 2 的幂的数组也能按下标访问。
    /// </summary>
    private (Sym Index, int Factor)? Scaled(Sym term)
    {
        (Sym Index, int Factor)? simple = SymTable.Resolve(term) switch
        {
            ConcatSym { Parts: [ConstSym { Value: 0 } zero, ..] } concat when zero.Width < 8
                => (values.Syms.Slice(concat, zero.Width, concat.Width - zero.Width), 1 << zero.Width),
            OpSym { Op.Kind: OperatorKind.Binary, Args: [var x, ConstSym { Value: > 1 and <= 4096 } factor] } mul when mul.Op.Binary == BinOp.Mul => (x, (int)factor.Value),
            OpSym { Op: { Kind: OperatorKind.Convert, Conversion: ConvKind.SignExtend }, Args: [var x] } extend when SymTable.Resolve(x) is PhiSym phi => ShiftedPhi(phi, extend.Width),
            _ => null,
        };
        if (simple is var (inner, outer) && (Multiple(inner) ?? Scaled(inner)) is var (index, times) && outer * times <= 4096) return (index, outer * times);
        return simple;
    }

    /// <summary>
    /// 符号扩展的 φ 低位恒为零（强度削减的游标每次加 k &lt;&lt; 32，用时算术右移）：扩展值等于去掉低位零后的标准宽度整数
    /// 先扩展再左移，即按这个整数下标乘 2 的幂。
    /// </summary>
    private (Sym Index, int Factor)? ShiftedPhi(PhiSym phi, int width)
    {
        var zeros = LowZeros(phi);
        foreach (var rest in new[] { 32, 16, 8 })
            if (phi.Width - rest is var shift and >= 1 and <= 12 && shift <= zeros)
                return (values.Syms.Convert(ConvKind.SignExtend, values.Syms.Slice(phi, shift, rest), width), 1 << shift);
        return null;
    }

    /// <summary>
    /// φ 在每条入边上低位恒为零的位数：初值与环上的增量都只由低位为零的常量、拼接和加减组成。
    /// 各值按最小值合并，环上再次到达的 φ 按归纳假设不限制，结果是整个环共同的下界。
    /// </summary>
    private static int LowZeros(PhiSym start)
    {
        var active = new HashSet<PhiSym>();
        int Zeros(Sym? sym)
        {
            if (sym is null) return 0;
            switch (SymTable.Resolve(sym))
            {
                case ConstSym { Value: 0 } zero: return zero.Width;
                case ConstSym c: return Math.Min(c.Width, System.Numerics.BitOperations.TrailingZeroCount(c.Value));
                case ConcatSym { Parts: [ConstSym { Value: 0 } low, ..] }: return low.Width;
                case OpSym { Op.Kind: OperatorKind.Binary, Args: [var left, var right] } sum when sum.Op.Binary is BinOp.Add or BinOp.Sub:
                    return Math.Min(Zeros(left), Zeros(right));
                case PhiSym phi:
                    if (!active.Add(phi)) return int.MaxValue;
                    return active.Count > 32 ? 0 : phi.Sources.Select(Zeros).DefaultIfEmpty(0).Min();
                default: return 0;
            }
        }
        return Math.Min(start.Width, Zeros(start));
    }

    /// <summary>同一下标几个倍数之和：x + x*k 或 x*j + x*k（含移位写法），返回下标和系数之和。</summary>
    private (Sym Index, int Factor)? Multiple(Sym sum, int depth = 0)
    {
        if (SymTable.Resolve(sum) is not OpSym { Op.Kind: OperatorKind.Binary, Args: [var left, var right] } add || add.Op.Binary != BinOp.Add) return null;
        // 两项本身也可以是同一下标几个倍数之和：x*7 编成 (x + x*2) + x*4。
        (Sym Index, int Factor) Term(Sym term) => Scaled(term) ?? (depth < 3 ? Multiple(term, depth + 1) : null) ?? (term, 1);
        var (leftIndex, leftFactor) = Term(left);
        var (rightIndex, rightFactor) = Term(right);
        return SameIndex(leftIndex, rightIndex) && leftFactor + rightFactor is var total and > 1 and <= 4096 ? (Restored(values.Syms, leftIndex), total) : null;
    }

    /// <summary>两个下标是同一个值的低位截断（移位前先截到不同宽度），按模运算相同。</summary>
    private static bool SameIndex(Sym left, Sym right)
    {
        static Sym Untruncated(Sym sym) => SymTable.Resolve(sym) is SliceSym { Low: 0 } slice ? Untruncated(slice.Base) : SymTable.Resolve(sym);
        return Untruncated(left).Equals(Untruncated(right));
    }

    private bool IsAddressRoot(Sym term) => term is EntitySym or LocalSym || TypeOf(term) is { } t && (ManagedTypes.IsReferenceType(t) || t is ByRefRef or PointerRef || Referent(t) is not null);

    /// <summary>System.ByReference&lt;T&gt; 只放着一个 ref T（字段声明成 IntPtr）：所指的类型；其他类型为 null。</summary>
    public static TypeRef? Referent(TypeRef? type) => type is DefinitionRef { Definition: { Namespace: "System" } wrapper, Arguments: [var element] }
        && wrapper.Name is "ByReference" or "ByReference`1" ? element : null;

    /// <summary>
    /// 从 ByReference&lt;T&gt; 里的引用起、按 T 的大小步进的访问：Span 的索引器内联之后的形态。偏移可以含整数个元素和元素内的字段；
    /// 步长不是 T 的整倍数、或访问跨出一个字段时不是这样的位置。
    /// </summary>
    private Location? ReferentElement(Sym root, TypeRef element, long offset, Sym? index, int scale, int width)
    {
        var size = ElementSize(element);
        if (size <= 0) return null;
        if (index is not null) (index, scale) = Rescaled(index, scale, size);
        if (index is not null && scale != size) return null;
        var inside = (int)((offset % size + size) % size);
        var constant = (offset - inside) / size;
        IReadOnlyList<FieldRef> path = [];
        var type = element;
        if (inside != 0 || width != (types.Kind(element) == TypeKind.Struct ? size * 8 : StorageBits(element)))
        {
            if (types.Kind(element) != TypeKind.Struct || FieldAt(element, inside + Layout.ObjectHeaderSize, width, false, false) is not var (inner, innerType)) return null;
            (path, type) = (inner, innerType);
        }
        var syms = values.Syms;
        // 比例下标可能只保留低位，丢掉的高位乘比例后都溢出：零扩展保留模 2^64 的地址。
        var position = index is null ? constant == 0 ? null : syms.Const(unchecked((ulong)constant), 64)
            : constant == 0 ? syms.ZeroExtend(index, 64) : syms.Binary(BinOp.Add, syms.ZeroExtend(index, 64), syms.Const(unchecked((ulong)constant), 64), 64);
        return new Location(LocationKind.Reference, root, position, 0, null, path, type)
        { Through = new ByRefRef(element), Strided = position is not null, Element = position is not null && path.Count > 0 ? element : null };
    }

    public Location? Locate(Sym address, int width)
    {
        if (pointerElements.TryGetValue((SymTable.Resolve(address), width), out var viewed)) return viewed;
        var (root, offset, index, scale) = Decompose(address);
        // 不透明值没有固定位宽，只按位置访问。
        if (width < 0 && root is LocalSym opaque && index is null)
        {
            if (opaque.Offset == 0 && offset == 0)
            {
                if (opaque.Space.Kind == LocalKind.Argument && Parameter(opaque.Space.Argument) is { } parameter && SharedTypes.IsVariableSized(parameter))
                    return new(LocationKind.Argument, values.Syms.Arg(opaque.Space.Argument, 64), null, 0, null, [], parameter);
                if (memory.Find(opaque.Space, 0, 1) is { Promoted: false } home && CellType(home) is { } homeType)
                    return new(LocationKind.Local, values.Syms.Local(home.Space, home.Start), null, 0, null, [], homeType);
            }
            if (opaque.Space.Kind == LocalKind.Dynamic
                && memory.Find(opaque.Space, opaque.Offset + offset, 1) is { Promoted: false } dyn
                && dyn.Start == opaque.Offset + offset && CellType(dyn) is { } dynType)
                return new(LocationKind.Local, values.Syms.Local(dyn.Space, dyn.Start), null, 0, null, [], dynType);
        }
        if (root is LocalSym local && index is null && memory.Find(local.Space, local.Offset + offset, width / 8) is { Promoted: false } cell && CellType(cell) is { } cellType)
        {
            var at = (int)(local.Offset + offset - cell.Start);
            var cellRoot = values.Syms.Local(cell.Space, cell.Start);
            if (at == 0 && types.StorageBits(cellType) == width) return new(LocationKind.Local, cellRoot, null, 0, null, [], cellType);
            return types.Kind(cellType) == TypeKind.Struct && FieldAt(cellType, at + Layout.ObjectHeaderSize, width, false, false) is var (cellPath, fieldType)
                ? new(LocationKind.Local, cellRoot, null, 0, null, cellPath, fieldType) : null;
        }
        if (root is EntitySym { Symbol: { Kind: SymbolKind.StaticFields or SymbolKind.ThreadStaticFields, Value: TypeRef owner } entity } && index is null)
        {
            var thread = entity.Kind == SymbolKind.ThreadStaticFields;
            return FieldAt(owner, (int)offset, width, true, thread) is var (path, type)
                ? new Location(thread ? LocationKind.ThreadStatic : LocationKind.Static, null, null, 0, owner, path, type) : null;
        }
        if (index is null && BoundsOf(root) is var (multiArray, rank) && offset >= 0 && offset / Layout.ArrayBoundSize < rank)
        {
            var dimension = offset / Layout.ArrayBoundSize;
            var boundOffset = offset % Layout.ArrayBoundSize;
            if (boundOffset == Layout.ArrayBoundLength && width is 32 or 64)
                return new(LocationKind.Dimension, multiArray, null, dimension, null, [], types.Int32);
            if (boundOffset == Layout.ArrayBoundLowerBound && width == 32)
                return new(LocationKind.LowerBound, multiArray, null, dimension, null, [], types.Int32);
            return null;
        }
        var rootType = TypeOf(root);
        if (Referent(rootType) is { } referent) return ReferentElement(root, referent, offset, index, scale, width);
        // 只包住一个数组引用的结构体值：它的位就是这个引用，内联的取值化简后直接按数组访问。
        TypeRef? through = null;
        if (rootType is not ArrayRef && ArrayView(root) is { } wrappedArray) rootType = through = wrappedArray;
        Location? Through(Location? located) => located is null || through is null ? located : located with { Through = through };
        switch (rootType)
        {
            case ArrayRef array:
                {
                    if (index is null && offset == Layout.ArrayMaxLength && width is 32 or 64) return Through(new(LocationKind.Length, root, null, 0, null, [], types.Int32));
                    if (!array.IsVector) return Through(MultiElement(root, array, offset, index, scale, width));
                    // 可变大小的元素：codegen 按数组类的 element_size 计算下标，只按位置访问。
                    if (width < 0 && SharedTypes.IsVariableSized(array.Element) && offset == Layout.ArrayData && scale == 1
                        && RuntimeScaledIndex(root, index) is { } scaledIndex)
                        return Through(new(LocationKind.Element, root, scaledIndex, 0, null, [], array.Element));
                    var size = ElementSize(array.Element);
                    if (size > 0 && index is not null) (index, scale) = Rescaled(index, scale, size);
                    if (size <= 0 || index is null && offset < Layout.ArrayData || index is not null && scale != size) return null;
                    var within = offset - Layout.ArrayData;
                    var inside = (int)((within % size + size) % size);
                    var constant = (within - inside) / size;
                    if (index is not null && constant != 0)
                    {
                        // 比例下标可能已包含数组头或若干元素的常量偏移。
                        while (index is SliceSym { Low: 0, Width: >= 32 } slice) index = SymTable.Resolve(slice.Base);
                        if (index is PhiSym { Projection: { Low: 0 } projection, Width: >= 32 }) index = projection.Whole;
                        index = values.Syms.Convert(ConvKind.SignExtend, index, 64);
                        index = values.Syms.Binary(BinOp.Add, index, values.Syms.Const(unchecked((ulong)constant), 64), 64);
                        constant = 0;
                    }
                    // 自动向量化的宽读取跨越多个元素，不是一次元素访问。
                    if (inside == 0 && types.Kind(array.Element) != TypeKind.Struct && width > StorageBits(array.Element)) return null;
                    if (inside == 0 && (types.Kind(array.Element) != TypeKind.Struct || width == size * 8))
                        return Through(new(LocationKind.Element, root, index, constant, null, [], array.Element));
                    return FieldAt(array.Element, inside + Layout.ObjectHeaderSize, width, false, false) is var (path, fieldType)
                        ? Through(new(LocationKind.Element, root, index, constant, null, path, fieldType)) : null;
                }
            case DefinitionRef { Definition.FullName: "System.String" }:
                if (index is null && offset == Layout.StringLength) return new(LocationKind.StringLength, root, null, 0, null, [], types.Int32);
                if (offset >= Layout.StringChars && (index is null || scale == 2 && offset == Layout.StringChars))
                    return new(LocationKind.StringChar, root, index, (offset - Layout.StringChars) / 2, null, [], types.Char);
                return null;
            case DefinitionRef reference when ManagedTypes.IsReferenceType(reference) && index is null:
                return FieldAt(reference, (int)offset, width, false, false) is var (fields, fieldType2) ? new(LocationKind.Instance, root, null, 0, null, fields, fieldType2) : null;
            // 只有一个引用字段的结构体值：它的位就是这个引用，内联的取值方法化简后直接从它解引用。
            case DefinitionRef wrapper when index is null && types.Kind(wrapper) == TypeKind.Struct && types.Size(wrapper) == 8
                && FieldAt(wrapper, Layout.ObjectHeaderSize, 64, false, false) is var (only, onlyType) && ManagedTypes.IsReferenceType(onlyType)
                && onlyType is DefinitionRef { Definition.FullName: not "System.String" } wrapped
                && FieldAt(wrapped, (int)offset, width, false, false) is var (wrappedPath, wrappedType):
                return new(LocationKind.Instance, root, null, 0, null, [.. only, .. wrappedPath], wrappedType);
            // 约束到基类的类型参数：实例字段按基类的布局。
            case GenericParameterRef { ReferenceBase: { } constraint } when index is null:
                return FieldAt(Substitute(constraint), (int)offset, width, false, false) is var (bounded, boundedType) ? new(LocationKind.Instance, root, null, 0, null, bounded, boundedType) : null;
            case PointerRef pointer when index is not null || offset != 0:
                {
                    var size = ElementSize(pointer.Element);
                    if (size > 0 && offset % size == 0 && width == StorageBits(pointer.Element)
                        && (index is null || scale >= size && scale % size == 0))
                    {
                        // 比例下标可能只保留低位；先零扩展再乘原比例，保留模 2^64 的字节地址。
                        // 截掉的高位乘比例后都会溢出时，直接用未截断的值。
                        var displacement = values.Syms.Const(unchecked((ulong)offset), 64);
                        if (index is not null)
                        {
                            var bits = SymTable.Resolve(index) is SliceSym { Low: 0, Base.Width: 64 } kept
                                && System.Numerics.BitOperations.TrailingZeroCount((uint)scale) >= 64 - kept.Width ? kept.Base : index;
                            displacement = values.Syms.Binary(BinOp.Add,
                                values.Syms.Binary(BinOp.Mul, values.Syms.ZeroExtend(bits, 64), values.Syms.Const((ulong)scale, 64), 64), displacement, 64);
                        }
                        return new Location(LocationKind.Reference, root, null, 0, null, [], pointer.Element) { ByteOffset = displacement };
                    }
                    return index is null && types.Kind(pointer.Element) == TypeKind.Struct
                        && FieldAt(pointer.Element, (int)offset + Layout.ObjectHeaderSize, width, false, false) is var (pointerFields, pointerFieldType)
                        ? new(LocationKind.Reference, root, null, 0, null, pointerFields, pointerFieldType) : null;
                }
            case ByRefRef or PointerRef when index is null:
                {
                    var element = rootType is ByRefRef r ? r.Element : ((PointerRef)rootType).Element;
                    // 合流的托管指针只按被指类型的宽度访问，其他宽度不是这个位置。
                    if (root is PhiSym && offset == 0 && types.Kind(element) != TypeKind.Struct && width > 1 && width != StorageBits(element)) return null;
                    // 只有一个引用字段的结构体：机器读取得到的引用就是这个字段，它随后被当作对象指针使用。
                    if (offset == 0 && width == 64 && types.Kind(element) == TypeKind.Struct && types.Size(element) == 8
                        && FieldAt(element, Layout.ObjectHeaderSize, 64, false, false) is var (only, onlyType) && ManagedTypes.IsReferenceType(onlyType))
                        return new(LocationKind.Reference, root, null, 0, null, only, onlyType);
                    if (offset == 0 && (types.Kind(element) != TypeKind.Struct || types.Size(element) * 8 == width)) return new(LocationKind.Reference, root, null, 0, null, [], element);
                    return types.Kind(element) == TypeKind.Struct && FieldAt(element, (int)offset + Layout.ObjectHeaderSize, width, false, false) is var (inner, innerType)
                        ? new(LocationKind.Reference, root, null, 0, null, inner, innerType) : null;
                }
        }
        return null;
    }

    private readonly Dictionary<(Sym Address, int Width), Location> pointerElements = [];

    /// <summary>
    /// 无类型指针上按值类型 T 的大小步进、整段读写 T 的访问：*(T*)((byte*)p + i * sizeof(T))，即 UnsafeUtility.ReadArrayElement/WriteArrayElement
    /// 内联后的形态。指针本身不带元素类型，由读写的值按 T 使用确定：步长和访问宽度都等于 T 的大小。成立后同一地址与宽度的访问都按这个元素定位。
    /// T 是结构体或标量；单字节的访问已按 void 的字节定位，不经这里。
    /// </summary>
    public Location? PointerElement(Sym address, TypeRef element)
    {
        var size = ElementSize(element);
        if (size <= 0 || ManagedTypes.IsReferenceType(element) || ManagedTypes.IsVoid(element)
            || types.Kind(element) is not (TypeKind.Struct or TypeKind.Int or TypeKind.Bool or TypeKind.Float or TypeKind.Double)) return null;
        var (root, offset, index, scale) = Decompose(address);
        // 缓冲区上单独递推的字节偏移（ptr + φ，φ 从 0 起按元素大小步进）按元素下标解释。
        if (index is PhiSym bytes && scale == 1 && OffsetCursor(bytes, size, 0) is { } walked)
            (offset, index, scale) = (offset + walked.Offset, walked.Index, walked.Size);
        if (TypeOf(root) is not PointerRef { Element: var pointee } || !ManagedTypes.IsVoid(pointee) || index is null || offset != 0) return null;
        (index, scale) = Rescaled(index, scale, size);
        if (scale != size) return null;
        var location = new Location(LocationKind.Reference, root, index, 0, null, [], element) { Strided = true };
        pointerElements[(SymTable.Resolve(address), size * 8)] = location;
        return location;
    }

    /// <summary>
    /// 按约定元素类型（<see cref="BufferElement"/>）为结构体 T 的缓冲区上，按 T 的大小步进、只读写 T 的一个字段的访问：
    /// clang 把元素的整体读写拆成各字段的读写，位置是第 i 个元素的这个字段。成立后同一地址与宽度的访问都按它定位。
    /// </summary>
    public Location? PointerElementField(Sym address, TypeRef element, int width)
    {
        var size = ElementSize(element);
        if (size <= 0 || types.Kind(element) != TypeKind.Struct || width >= size * 8) return null;
        var (root, offset, index, scale) = Decompose(address);
        if (TypeOf(root) is not PointerRef { Element: var pointee } || !ManagedTypes.IsVoid(pointee) || index is null || offset < 0 || offset >= size) return null;
        (index, scale) = Rescaled(index, scale, size);
        if (scale != size || FieldAt(element, (int)offset + Layout.ObjectHeaderSize, width, false, false) is not var (path, type)) return null;
        var location = new Location(LocationKind.Reference, root, index, 0, null, path, type) { Strided = true, Element = element };
        pointerElements[(SymTable.Resolve(address), width)] = location;
        return location;
    }

    /// <summary>
    /// 无类型指针按库的约定确定的元素类型：Unity.Collections.NativeArray&lt;T&gt; 的 m_Buffer 只经 UnsafeUtility.ReadArrayElement/WriteArrayElement&lt;T&gt;
    /// 按 T 步进访问。指针是这个字段的读取或结构体值里这个字段的片时为 T。
    /// </summary>
    public TypeRef? BufferElement(Sym address)
    {
        var (field, holder) = SymTable.Resolve(Decompose(address).Root) switch
        {
            ReadSym read when Locate(read.Address, read.Width) is { Path: [.., var last] } => (last, last.DeclaringType),
            SliceSym { Low: var low, Width: var width } slice when TypeOf(slice.Base) is DefinitionRef owner && types.Kind(owner) == TypeKind.Struct
                && types.Project(owner, low, width) is { Path: [var only] } => (only, owner),
            _ => ((FieldRef?)null, (TypeRef?)null),
        };
        return field is { Field.Name: "m_Buffer" } && holder is DefinitionRef { Definition.FullName: "Unity.Collections.NativeArray", Arguments: [var element] }
            && element is not GenericParameterRef ? element : null;
    }

    /// <summary>步进访问的比例恰等于元素大小（不经比例换算）。</summary>
    public bool ExactStride(Sym address, TypeRef element) => Decompose(address) is (_, 0, not null, var scale) && scale == ElementSize(element);

    /// <summary>比例是元素大小的整数倍：下标是 index 乘以倍数（如 float 数组按 i * 8 + k 访问）。其他情况不变。</summary>
    /// <summary>多维数组的 bounds 指针（Il2CppArray.bounds 的读取）所属的数组与维数。</summary>
    private (Sym Array, int Rank)? BoundsOf(Sym root) =>
        SymTable.Resolve(root) is ReadSym { Width: 64 } read && Decompose(read.Address) is (var array, var boundsOffset, null, _)
            && boundsOffset == Layout.ArrayBounds
            && TypeOf(array) is ArrayRef { IsVector: false } type ? (SymTable.Resolve(array), type.Rank) : null;

    /// <summary>
    /// 多维数组的元素：元素按行优先存放，codegen 的 GetAt/SetAt 不减下界，线性下标为 ((i0·n1 + i1)·n2 + i2)…，
    /// 每层的乘数是同一数组下一维长度的读取。逐层拆出各维下标，都要是 int32（或其扩展）。
    /// </summary>
    private Location? MultiElement(Sym root, ArrayRef array, long offset, Sym? index, int scale, int width)
    {
        if (index is null) return null;
        Sym linear;
        IReadOnlyList<FieldRef> path = [];
        var type = array.Element;
        if (width < 0 && SharedTypes.IsVariableSized(array.Element) && offset == Layout.ArrayData && scale == 1
            && (RuntimeScaledIndex(root, index) ?? RuntimeScaledIndex(root, Commuted(index))) is { } scaled)
            linear = scaled;
        else
        {
            var size = ElementSize(array.Element);
            if (size <= 0) return null;
            (index, scale) = Rescaled(index, scale, size);
            if (scale != size || offset < Layout.ArrayData) return null;
            var within = offset - Layout.ArrayData;
            var inside = (int)(within % size);
            linear = within / size == 0 ? index : values.Syms.Binary(BinOp.Add, index, values.Syms.Const(unchecked((ulong)(within / size)), index.Width), index.Width);
            if (inside != 0 || types.Kind(array.Element) == TypeKind.Struct && width != size * 8)
            {
                if (FieldAt(array.Element, inside + Layout.ObjectHeaderSize, width, false, false) is not var (fields, fieldType)) return null;
                (path, type) = (fields, fieldType);
            }
            else if (width > StorageBits(array.Element)) return null;
        }
        var indices = new Sym[array.Rank];
        for (var dimension = array.Rank - 1; dimension >= 0; dimension--)
        {
            Sym at;
            if (dimension == 0) at = linear;
            else if (OuterIndex(root, linear, dimension) is var (inner, outer)) (at, linear) = (inner, outer);
            else return null;
            if (Index32(at) is not { } narrow) return null;
            indices[dimension] = narrow;
        }
        return new Location(LocationKind.MultiElement, root, null, 0, null, path, type) { Indices = indices };
    }

    /// <summary>乘积交换两个因子（运行时元素大小可能在任一侧）。</summary>
    private Sym Commuted(Sym product) => SymTable.Resolve(product) is OpSym { Op.Kind: OperatorKind.Binary, Args: [var left, var right] } mul && mul.Op.Binary == BinOp.Mul
        ? values.Syms.Binary(BinOp.Mul, right, left, mul.Width) : product;

    /// <summary>linear = i + n·rest，n 是数组第 dimension 维长度的读取：给出 (i, rest)；没有其他加数时 i 为 0。</summary>
    private (Sym Inner, Sym Outer)? OuterIndex(Sym array, Sym linear, int dimension)
    {
        var terms = new List<Sym>();
        Flatten(linear, terms);
        for (var t = 0; t < terms.Count; t++)
        {
            if (terms[t] is not OpSym { Op.Kind: OperatorKind.Binary, Args: [var left, var right] } product || product.Op.Binary != BinOp.Mul) continue;
            foreach (var (length, rest) in new[] { (left, right), (right, left) })
            {
                if (DimensionRead(length) is not { } read || Locate(read.Address, read.Width) is not { Kind: LocationKind.Dimension } bound
                    || !ReferenceEquals(SymTable.Resolve(bound.Base!), SymTable.Resolve(array)) || bound.ConstantIndex != dimension) continue;
                var others = terms.Where((_, k) => k != t).ToArray();
                var inner = others.Length == 0 ? values.Syms.Const(0, 32)
                    : others.Aggregate((sum, term) => values.Syms.Binary(BinOp.Add, sum, term, sum.Width));
                return (inner, rest);
            }
        }
        return null;
    }

    /// <summary>维长的读取：整个读取、32 位读取的零扩展，或比例下标里只保留低位的读取。</summary>
    private static ReadSym? DimensionRead(Sym length) => SymTable.Resolve(length) switch
    {
        ReadSym read => read,
        ConcatSym { Parts: [ReadSym low, ConstSym { Value: 0 }] } => low,
        SliceSym { Low: 0, Base: ReadSym kept } => kept,
        _ => null,
    };

    /// <summary>
    /// int32 的下标：32 位的值，它的符号扩展或零扩展（只保留低位时看被截取的值），或可表示为 int32 的常量。
    /// 零扩展与符号扩展只在负下标上不同，负下标两种寻址都越界。
    /// </summary>
    private Sym? Index32(Sym index)
    {
        var value = SymTable.Resolve(index);
        if (value is SliceSym { Low: 0, Width: > 32 } kept) value = SymTable.Resolve(kept.Base);
        // φ 的低位投影（值模型为切片建的 φ）：看整个 φ。
        if (value is PhiSym { Projection: (var projected, 0), Width: > 32 }) value = SymTable.Resolve(projected);
        return value switch
        {
            { Width: 32 } narrow => narrow,
            OpSym { Op: { Kind: OperatorKind.Convert } op, Args: [{ Width: 32 } narrow] } when op.Conversion == ConvKind.SignExtend => narrow,
            ConcatSym { Parts: [{ Width: 32 } low, ConstSym { Value: 0 }] } => low,
            ConstSym c when c.Signed is >= int.MinValue and <= int.MaxValue => values.Syms.Const(unchecked((ulong)(uint)(int)c.Signed), 32),
            PhiSym { Width: 64 } counter when WidenedCounter(counter) => values.Syms.Slice(counter, 0, 32),
            _ => null,
        };
    }

    /// <summary>
    /// clang 把 int 循环变量加宽成 64 位（indvars）：φ 的初值是非负的 int 常量，回边上是 φ + 1，且回边只在 φ + 1 小于某个 int 的符号扩展时走。
    /// 这样的 φ 恒在 [0, int.MaxValue] 内，低 32 位就是原来的 int。
    /// </summary>
    private bool WidenedCounter(PhiSym phi)
    {
        var stepped = false;
        for (var edge = 0; edge < phi.Sources.Length; edge++)
        {
            if (phi.Sources[edge] is not { } source) return false;
            var value = SymTable.Resolve(source);
            if (value is ConstSym { Signed: >= 0 and <= int.MaxValue }) continue;
            if (value is not OpSym { Op.Kind: OperatorKind.Binary, Args: [var self, ConstSym { Value: 1 }] } next || next.Op.Binary != BinOp.Add
                || !ReferenceEquals(SymTable.Resolve(self), phi)) return false;
            var latch = phi.Block.Predecessors[edge];
            if (latch.Statements.LastOrDefault() is not Branch branch || branch.Target != phi.Block.Start || branch.Fallthrough == phi.Block.Start
                || SymTable.Resolve(values.Operands(branch)[0]) is not OpSym { Op.Kind: OperatorKind.Compare, Args: [var left, var right] } test
                || test.Op.Cond != Cond.Slt || !ReferenceEquals(SymTable.Resolve(left), value)
                || SymTable.Resolve(right) is not OpSym { Op: { Kind: OperatorKind.Convert, Conversion: ConvKind.SignExtend }, Args: [{ Width: 32 }] }) return false;
            stepped = true;
        }
        return stepped;
    }

    private (Sym Index, int Scale) Rescaled(Sym index, int scale, int size) =>
        scale > size && scale % size == 0
            ? (values.Syms.Binary(BinOp.Mul, index, values.Syms.Const((ulong)(scale / size), index.Width), index.Width), size)
            : (index, scale);

    /// <summary>下标乘以数组对象类的 element_size（[[array] + 0x104]）时的下标。</summary>
    private Sym? RuntimeScaledIndex(Sym array, Sym? scaled)
    {
        if (SymTable.Resolve(scaled ?? array) is not OpSym { Op.Kind: OperatorKind.Binary, Args: [var size, var index] } mul || mul.Op.Binary != BinOp.Mul) return null;
        var bits = SymTable.Resolve(size) is ConcatSym { Parts: [var low, ConstSym { Value: 0 }] } ? low : size;
        return SymTable.Resolve(bits) is ReadSym { Width: 32 } read && Decompose(read.Address) is (var klass, var elementSizeOffset, null, _)
            && elementSizeOffset == Layout.ClassElementSize
            && SymTable.Resolve(klass) is ReadSym { Width: 64 } header && ReferenceEquals(SymTable.Resolve(header.Address), SymTable.Resolve(array)) ? index : null;
    }

    private readonly Dictionary<ReadSym, IReadOnlyList<AccessPart>?> parts = [];

    /// <summary>较窄的机器读取完全位于一个整数字段内；按小端位偏移读取后截断。</summary>
    public AccessPart? NarrowRead(ReadSym read) => read.Width is 8 or 16 or 32
        && Split(read.Address, read.Width) is [{ Bit: 0 } part] && part.Width == read.Width
        && types.Kind(part.Leaf.Type) == TypeKind.Int && read.Width < StorageBits(part.Leaf.Type) ? part : null;

    /// <summary>不能整体定位的读取（相邻字段合并的读取）按布局拆成的整字段段；含部分段时不拆。</summary>
    public IReadOnlyList<AccessPart>? Parts(ReadSym read)
    {
        if (!parts.TryGetValue(read, out var known))
            parts[read] = known = Locate(read.Address, read.Width) is null && Split(read.Address, read.Width) is { } split
                && split.All(p => p.FieldBit == 0 && p.Width == (ManagedTypes.IsReferenceType(p.Leaf.Type) ? 64 : types.Size(p.Leaf.Type) * 8)) ? split : null;
        return known;
    }

    /// <summary>读取中恰为一个字段的一段。</summary>
    public Location? Part(ReadSym read, int bit, int width) => Parts(read)?.FirstOrDefault(p => p.Bit == bit && p.Width == width)?.Leaf;

    /// <summary>
    /// 跨越多个标量字段的访问按布局拆成的段：每段是一个标量字段 Leaf 的 [FieldBit, FieldBit+Width) 位，位于访问的第 Bit 位起。
    /// 段覆盖整个字段时 FieldBit 为 0 且 Width 为字段宽度；访问只覆盖字段一部分时为部分段。
    /// 不属于任何字段的字节是填充；不能定位又不是填充时拆分不成立，返回 null。
    /// </summary>
    public IReadOnlyList<AccessPart>? Split(Sym address, int width)
    {
        var bytes = width / 8;
        var parts = new List<AccessPart>();
        Sym At(long offset) => offset == 0 ? address : values.Syms.Binary(BinOp.Add, address, values.Syms.Const(unchecked((ulong)offset), 64), 64);
        int Bits(Location location) => ManagedTypes.IsReferenceType(location.Type) ? 64 : types.Size(location.Type) * 8;
        for (var at = 0; at < bytes;)
        {
            var piece = At(at);
            AccessPart? part = null;
            // 从此处开始的字段：整个落在访问内为整段，超出访问末尾为部分段。
            foreach (var w in new[] { 64, 32, 16, 8 })
                if (Locate(piece, w) is { } location && types.Kind(location.Type) != TypeKind.Struct && Bits(location) == w)
                {
                    part = new(location, at * 8, 0, Math.Min(w, (bytes - at) * 8));
                    break;
                }
            // 此处落在字段中间：从字段内的位置起的部分段。
            for (var k = 1; part is null && k < 8; k++)
                foreach (var w in new[] { 64, 32, 16 })
                    if (k < w / 8 && Locate(At(at - k), w) is { } containing && types.Kind(containing.Type) != TypeKind.Struct && Bits(containing) == w)
                    {
                        part = new(containing, at * 8, k * 8, Math.Min(w - k * 8, (bytes - at) * 8));
                        break;
                    }
            if (part is null)
            {
                // 只有布局中不属于任何字段的字节才是填充。
                if (!Padding(piece)) return null;
                at++;
                continue;
            }
            parts.Add(part);
            at += part.Width / 8;
        }
        return parts.Count > 0 ? parts : null;
    }

    /// <summary>地址处的字节在其容器类型的布局中不属于任何字段。容器不能确定时为 false。</summary>
    public bool Padding(Sym address)
    {
        var (root, offset, index, scale) = Decompose(address);
        (TypeRef Owner, long Offset, bool Statics, bool Thread)? container = null;
        if (root is LocalSym local && index is null && memory.Find(local.Space, local.Offset + offset, 1) is { Promoted: false } cell
            && CellType(cell) is { } cellType && types.Kind(cellType) == TypeKind.Struct)
            container = (cellType, local.Offset + offset - cell.Start + Layout.ObjectHeaderSize, false, false);
        else if (root is EntitySym { Symbol: { Kind: SymbolKind.StaticFields or SymbolKind.ThreadStaticFields, Value: TypeRef owner } entity } && index is null)
            container = (owner, offset, true, entity.Kind == SymbolKind.ThreadStaticFields);
        else switch (TypeOf(root))
        {
            case ArrayRef array when types.Kind(array.Element) == TypeKind.Struct && ElementSize(array.Element) is var size and > 0 && offset >= Layout.ArrayData
                && (index is null || scale % size == 0):
                container = (array.Element, (offset - Layout.ArrayData) % size + Layout.ObjectHeaderSize, false, false);
                break;
            case DefinitionRef reference when ManagedTypes.IsReferenceType(reference) && index is null:
                container = (reference, offset, false, false);
                break;
            case ByRefRef { Element: var element } when types.Kind(element) == TypeKind.Struct && index is null:
                container = (element, offset + Layout.ObjectHeaderSize, false, false);
                break;
            case var held when Referent(held) is { } referent && types.Kind(referent) == TypeKind.Struct && ElementSize(referent) is var size and > 0:
                container = (referent, (offset % size + size) % size + Layout.ObjectHeaderSize, false, false);
                break;
        }
        return container is var (o, at, statics, thread) && !Covered(o, at, statics, thread);
    }

    /// <summary>布局中有字段覆盖该字节（对象头视为覆盖；值类型字段内部按其自身布局继续判断）。</summary>
    private bool Covered(TypeRef owner, long offset, bool statics, bool thread)
    {
        if (!statics && offset < Layout.ObjectHeaderSize) return true;
        for (TypeRef? current = owner; current is DefinitionRef d; current = statics ? null : d.Definition.BaseType?.Substitute(d.Arguments, []))
        {
            if (types.Layouts.Of(d) is not { } layout) return true;
            foreach (var slot in thread ? layout.ThreadStatics : statics ? layout.Statics : layout.Fields)
            {
                var size = ManagedTypes.IsReferenceType(slot.Type) ? 8 : types.Size(slot.Type);
                if (size <= 0) return true;
                if (offset < slot.Offset || offset >= slot.Offset + size) continue;
                return types.Kind(slot.Type) != TypeKind.Struct || Covered(slot.Type, offset - slot.Offset + Layout.ObjectHeaderSize, false, false);
            }
        }
        return false;
    }

    private int ElementSize(TypeRef element) => ManagedTypes.IsReferenceType(element) ? 8 : types.Size(element);

    /// <summary>
    /// 类型中 offset 处宽 width 位的字段链。offset 含对象头（值类型同样按装箱布局）；实例字段沿基类链查找。
    /// 访问恰好覆盖一个字段（bool 的最低位也等于自身，枚举按基础类型）时得到该字段；落在值类型字段内部时进入该字段继续查找。
    /// </summary>
    public (IReadOnlyList<FieldRef> Path, TypeRef Type)? FieldAt(TypeRef owner, int offset, int width, bool statics, bool threadStatics)
    {
        if (!statics && owner is DefinitionRef structure && types.Kind(structure) == TypeKind.Struct)
            return types.Project(structure, (offset - Layout.ObjectHeaderSize) * 8, width) is { } projection
                ? (projection.Path, projection.Type) : null;
        for (TypeRef? current = owner; current is DefinitionRef d; current = statics ? null : d.Definition.BaseType?.Substitute(d.Arguments, []))
        {
            if (types.Layouts.Of(d) is not { } layout) return null;
            var slots = threadStatics ? layout.ThreadStatics : statics ? layout.Statics : layout.Fields;
            foreach (var slot in slots)
            {
                var size = ManagedTypes.IsReferenceType(slot.Type) ? 8 : types.Size(slot.Type);
                if (size <= 0 || offset < slot.Offset || offset + (width + 7) / 8 > slot.Offset + size) continue;
                var field = new FieldRef(slot.Field, d);
                if (offset == slot.Offset && (width == size * 8 || width == 1 && types.Kind(slot.Type) == TypeKind.Bool)) return ([field], slot.Type);
                if (types.Kind(slot.Type) == TypeKind.Struct
                    && FieldAt(slot.Type, offset - slot.Offset + Layout.ObjectHeaderSize, width, false, false) is var (inner, innerType))
                    return ([field, .. inner], innerType);
                return null;
            }
        }
        return null;
    }
}
