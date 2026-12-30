using System.Numerics;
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
    /// <summary>引用或指针之后的第 Index 个元素（Kind 为 Reference）：字节偏移是 Index 乘以 sizeof(Element)，Path 从元素进入字段。</summary>
    public bool Strided { get; init; }
    /// <summary>Strided 的元素类型是声明里写明的，每个元素这么多字节；为 null 时元素类型由泛型参数或使用处给出，写成 sizeof。</summary>
    public int? ElementBytes { get; init; }
    /// <summary>
    /// Strided 时元素的类型，整个元素也写明：整个元素的写入会拆成逐个字段（只换 Path 与 Type），步长仍是元素的大小。
    /// </summary>
    public TypeRef? Element { get; init; }
    /// <summary>实例位置的根按这个类型看待（类型判断成立之后的对象，写出为 castclass）。</summary>
    public TypeRef? View { get; init; }
    /// <summary>多维数组元素各维的 int32 下标（Kind 为 MultiElement）。</summary>
    public IReadOnlyList<Sym>? Indices { get; init; }
    /// <summary>根是只包住一个数组引用的结构体值：按这个数组类型看待根（经表示链进入字段）。</summary>
    public TypeRef? Through { get; init; }
    /// <summary>引用或指针所指的标量按别的宽度访问：Type 是与访问同宽的整数，不是所指的类型。它说明不了那里的字段布局。</summary>
    public bool Reinterpreted { get; init; }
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
    /// <summary>正在求类型的值与它们的层次，最外层是 0。</summary>
    private readonly Dictionary<Sym, int> active = [];
    /// <summary>
    /// 求不出类型的 φ，以及没有解的移动的指针（<see cref="Walked"/>）。求的过程中碰到外层还在求的值时，那个值先当作未知，得出的结果到它求完时才说得准：
    /// 记下碰到的最外和最里的层次，最里的一层求完时再定去留。没有这份记录，一串求不出的 φ 每问一次都要从头再算，层层相乘。
    /// </summary>
    private readonly Dictionary<object, (int Outermost, int Innermost)> undetermined = [];
    private readonly List<List<object>> expiring = [];
    private (int Outermost, int Innermost) relied = Independent;
    private static readonly (int Outermost, int Innermost) Independent = (int.MaxValue, -1);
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
            // 折叠的入口本来就要靠单元的类型才选得出方法：有确切调用说得清时，不拿它反过来作证。
            var firm = new HashSet<Cell>();
            var certain = true;
            var pointerCells = new HashSet<Cell>();
            var partial = new HashSet<Cell>();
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
                        if (!certain && firm.Contains(target)) continue;
                        if (certain ? firm.Add(target) : !evidence.ContainsKey(target)) evidence[target] = [];
                        evidence[target].Add(type);
                    }
                }
            }
            foreach (var call in values.Function.Blocks.SelectMany(b => b.Statements).OfType<Call>())
            {
                var operands = values.Operands(call);
                certain = !shapes(call).IsFolded;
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
                foreach (var value in signature.Arguments.Where(a => a.Transfer is Transfer.Value or Transfer.Copy))
                    Held(call, value.Index < 0 ? callee.DeclaringType : callee.Concrete(callee.Method.Parameters[value.Index].Type), value);
                foreach (var value in signature.Arguments.Where(a => a.Type is PointerRef))
                {
                    var position = call.ArgumentIndex(value.Pieces[0].Register);
                    if (position >= 0 && SymTable.Resolve(operands[1 + position]) is LocalSym local
                        && memory.Find(local.Space, local.Offset, 1) is { Promoted: false } target && target.Start == local.Offset)
                    {
                        pointerCells.Add(target);
                        // 指针的元素比这个单元大：单元只是它的开头一段。
                        if (((PointerRef)value.Type).Element is DefinitionRef { Definition.IsValueType: true } pointee && types.Size(pointee) > target.Size) partial.Add(target);
                    }
                }
            }
            // 引用装在结构体里传出去（Span<T> 是一个 ref T 加上元素个数）：只有一个元素时，所指的单元就是那个 T。
            void Held(Call call, TypeRef type, MachineValue value)
            {
                if (type is not DefinitionRef structure || types.Kind(type) != TypeKind.Struct
                    || (value.Transfer == Transfer.Copy ? values.CellContent(call, value, values.Arguments(call), write: false) : values.ArgumentContent(call, value, values.Arguments(call))) is not { } content) return;
                foreach (var (path, _, offset) in types.Leaves(structure))
                {
                    if (Referent(path[^1].DeclaringType) is not { } referent || offset * 8 + 64 > content.Width
                        || SymTable.Resolve(values.Syms.Slice(content, offset * 8, 64)) is not LocalSym local || memory.Find(local.Space, local.Offset, 1) is not { Promoted: false } target || target.Start != local.Offset) continue;
                    Note(local, referent);
                    if (LibraryContracts.Counter(path) is { } counter && types.Leaves(structure).FirstOrDefault(l => l.Path.SequenceEqual(counter)) is { Path: not null } count
                        && SymTable.Resolve(values.Syms.Slice(content, count.Offset * 8, 32)) is ConstSym { Value: 1 }) continue;
                    // 不止一个元素，或说不清有几个：单元可能只是一块缓冲区的开头。
                    pointerCells.Add(target);
                    partial.Add(target);
                }
            }
            foreach (var (noted, set) in evidence)
                cellTypes[noted] = (!pointerCells.Contains(noted) || Whole(noted)) && set.Count == 1 && set.First() is var t && (ManagedTypes.IsReferenceType(t) ? 8 : types.Size(t)) is var size && size >= noted.Size
                    && !memory.Cells.Any(c => c != noted && c.Space == noted.Space && c.Start < noted.Start + size && noted.Start < c.End) ? t : null;
            bool ScalarBits(Sym value) => value is ConstSym || TypeOf(value) is { } type
                && types.Kind(type) is TypeKind.Int or TypeKind.Bool or TypeKind.Float or TypeKind.Double
                || value is SliceSym slice && ScalarBits(slice.Base)
                || value is ConcatSym concat && concat.Parts.All(ScalarBits);
            var dominators = Cpp2CS.Machine.Ssa.Dominators.Compute(values.Function);
            // 指针不带大小：被调方访问多宽，这边看不见，指针的元素多大也说明不了（int* 可以指着两个 int）。紧挨着还有别的单元时，它可能是
            // 同一块缓冲区里的下一个元素，分开成两个局部就丢了写入；中间隔着对齐留出的空隙也一样。只有后面是寄存器保存区，或者什么也没有时才说得清。
            bool Whole(Cell target) => !partial.Contains(target)
                && !memory.Cells.Any(c => c.Space == target.Space && c.Start >= target.End && c.Start <= ((target.End + 7) & ~7L) && !c.Saves);
            // 原生指针传递的标量栈槽保留共同存储；完整初始化后的部分访问按位处理。
            foreach (var target in pointerCells.Where(c => !evidence.ContainsKey(c) && c.Size is 1 or 2 or 4 or 8 && Whole(c)))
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
            ForgetTypes();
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

    private static Dictionary<string, int> Unreachable(CallShape shape) => shape.Unreachable > 0 ? new() { [CallShapes.OutOfReach] = shape.Unreachable } : [];

    private CallBinding ResolveCall(Call call)
    {
        var shape = shapes(call);
        if (call.Resolved is null && shape.IsFolded)
            return ResolveFoldedCall(call, shape, values.Arguments(call));
        var candidates = shape.Candidates;
        if (candidates.Count == 0) return new(null, shape.TargetProblem ?? "未取得托管调用目标") { Rejections = Unreachable(shape) };
        var operands = values.Operands(call);
        Sym? Register(Storage storage) => call.ArgumentIndex(storage) is var k and >= 0 && k + 1 < operands.Count ? operands[1 + k] : null;
        if (shape.Signature?.MethodInfo is { } info && Register(info.Register) is { } infoSym
            && SymTable.Resolve(infoSym) is EntitySym { Symbol: { Kind: SymbolKind.Method, Value: MethodRef exact } }
            && candidates.Any(c => c.Method == exact.Method))
            return new(exact, "隐藏 MethodInfo 指名入口候选");
        // 约束调用的 RGCTX 项指名接收者的确切类型，折叠的候选里取声明在该类型上的方法。
        if (shape.Signature?.MethodInfo is { } constrainedInfo && Register(constrainedInfo.Register) is { } constrainedSym
            && SymTable.Resolve(constrainedSym) is EntitySym { Symbol: { Kind: SymbolKind.Constrained, Value: ValueTuple<TypeRef, MethodRef> { Item1: DefinitionRef constrained } } }
            && candidates.FirstOrDefault(c => c.Method.Owner == constrained.Definition) is { } implementation)
            return new(implementation with { TypeArguments = constrained.Arguments }, "约束 RGCTX 指名入口候选");
        var receiver = shape.Signature?.This is { } self ? Register(self.Pieces[0].Register) : null;
        if (call is { Op.Kind: OpKind.CallDelegate, DelegateReceiver: not null } && 1 + call.Arguments.Length < operands.Count)
            receiver = operands[1 + call.Arguments.Length];
        var receiverType = receiver is not null ? TypeOf(receiver) : null;
        if (receiverType is ByRefRef byRef) receiverType = byRef.Element;
        var arguments = shape.Signature?.Arguments.Select(a => a.Transfer == Transfer.Value && a.Pieces.Length == 1
            ? Register(a.Pieces[0].Register) : null).ToArray() ?? [];
        var chosen = candidates.Count == 1 ? candidates[0]
            : candidates.Where(c => Compatible(c, receiverType, arguments)).OrderBy(c => Distance(receiverType, c.DeclaringType)).FirstOrDefault() ?? candidates[0];
        if (receiverType is DefinitionRef owner && !chosen.Method.IsStatic) chosen = Specialize(chosen, owner);
        // 同一泛型类型上的静态方法：共享实例的类型实参换成当前方法体的类型实参。
        if (chosen.Method.IsStatic && chosen.Method.Owner.GenericParameters.Count > 0
            && chosen.Method.Owner == method.Method.Owner && method.TypeArguments.Count == chosen.Method.Owner.GenericParameters.Count)
            chosen = chosen with { TypeArguments = method.TypeArguments };
        chosen = chosen.OnReceiverInstance(receiverType);
        // 直接调用内部调用的实现体，是所在类型的方法展开之后留下的：展开时静态构造已经不触发了，写成对它的调用却会触发。
        if (call.Resolved is null && call.Target is Const { Value: var body } && facts.InternalCallImplementationsAt(body).Contains(chosen.Method)
            && !facts.EntriesAt(body).Any(e => e.Method?.Method == chosen.Method)
            && shape.Signature is { } direct && ClassInitialization.TriggersOnCall(chosen, method, types.Model.MetadataVersion) && !HasClassInitEvidence(call, chosen, direct, values.Arguments(call)))
            return new(null, "内部调用所在类型的静态构造没有触发过");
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
        if (Active(sym)) return null;
        if (undetermined.TryGetValue(sym, out var needs))
        {
            Rely(needs);
            return null;
        }
        var (outside, level) = (relied, Level);
        relied = Independent;
        active.Add(sym, level);
        var type = Natural(sym);
        active.Remove(sym);
        needs = Leave(level, type is null);
        if (sym is not PhiSym || type is not null) memo[sym] = type;
        else Retain(sym, needs);
        relied = outside;
        Rely(needs);
        return type;
    }

    /// <summary>正在求的值与正在找的游标合在一起的层数。</summary>
    private int Level => active.Count + searching.Count;

    /// <summary>
    /// 一层结束，给出这一层的结果对外层的依赖；碰到自己不算依赖外层。碰到的最里一层就是自己时，外面那几层里哪个最靠里没有记，按紧挨着的一层算，只会早失效。
    /// 依赖这一层的“求不出”是把它当作未知得出的：这一层果然也求不出，它们就改为依赖这一层所依赖的，都不依赖外层时就是最终结果；这一层有了结果，它们失效。
    /// </summary>
    private (int Outermost, int Innermost) Leave(int level, bool unknown)
    {
        var needs = relied.Outermost >= level ? Independent : relied with { Innermost = Math.Min(relied.Innermost, level - 1) };
        if (level >= expiring.Count || expiring[level] is not { Count: > 0 } held) return needs;
        expiring[level] = [];
        foreach (var key in held)
        {
            undetermined.Remove(key, out var own);
            if (unknown) Retain(key, own.Outermost >= level ? needs : (Math.Min(own.Outermost, needs.Outermost), level - 1));
        }
        return needs;
    }

    private void Retain(object key, (int Outermost, int Innermost) needs)
    {
        if (needs == Independent)
        {
            if (key is Sym sym) memo[sym] = null;
            else walks[((PhiSym, int, long, bool))key] = null;
            return;
        }
        undetermined[key] = needs;
        while (expiring.Count <= needs.Innermost) expiring.Add([]);
        expiring[needs.Innermost].Add(key);
    }

    /// <summary>值的类型正在外层求；用到它的结果都依赖那一层。</summary>
    private bool Active(Sym sym)
    {
        if (!active.TryGetValue(sym, out var depth)) return false;
        Rely((depth, depth));
        return true;
    }

    private void Rely((int Outermost, int Innermost) needs) =>
        relied = (Math.Min(relied.Outermost, needs.Outermost), Math.Max(relied.Innermost, needs.Innermost));

    private void ForgetTypes()
    {
        memo.Clear();
        walks.Clear();
        undetermined.Clear();
        foreach (var level in expiring) level.Clear();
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
                return (Locate(read.Address, read.Width) is { } place ? Carried(place.Path, place.Type) : null) ?? (NarrowRead(read) is not null ? types.Integer(read.Width, true) : null);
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
                return types.Kind(baseType) == TypeKind.Struct && FieldAt(baseType, slice.Low / 8 + Layout.ObjectHeaderSize, slice.Width, false, false) is var (fields, fieldType) ? Carried(fields, fieldType)
                    : slice.Width == 1 ? types.Boolean : slice.Width is 8 or 16 or 32 or 64 ? types.Integer(slice.Width, false) : null;
        }
        return null;
    }

    /// <summary>位置里的值的类型：ByReference&lt;T&gt; 里的字段声明成 IntPtr，放的是引用。</summary>
    private static TypeRef Carried(IReadOnlyList<FieldRef> path, TypeRef type) => path.Count > 0 && Referent(path[^1].DeclaringType) is { } referent ? new ByRefRef(referent) : type;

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
        ForgetTypes();
        callees.Clear();
        parts.Clear();
        storeGroups.Clear();
        cellTypes = null;
        coverings.Clear();
        slotContents.Clear();
        observedVars = null;
        demanded = null;
        undemanded.Clear();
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
            if (s is PhiSym && Active(s)) continue;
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
    /// 装箱结果是引用，按装箱类型能否赋给引用类型判断；null/未定义不约束。来源又是 φ 时，它的类型同样可能是汇合时丢掉了公共接口的下界，看它自己的来源。
    /// </summary>
    private bool SourceTypesFit(PhiSym phi, TypeRef candidate)
    {
        var (typed, seen, pending) = (0, new HashSet<Sym> { phi }, new Stack<PhiSym>([phi]));
        while (pending.TryPop(out var at))
            foreach (var source in at.Sources)
            {
                if (source is null) continue;
                var sym = SymTable.Resolve(source);
                if (sym is ConstSym or UndefSym || sym is PhiSym && seen.Contains(sym) || sym is PhiSym nested && Active(nested)) continue;
                if (sym is ResultSym { Index: 0 } result && result.Site.Op?.Kind == OpKind.Box && ClassOperand(result.Site) is { } boxed)
                {
                    if (!boxed.Equals(candidate) && !types.IsBoxAssignable(boxed, candidate)) return false;
                    typed++;
                    continue;
                }
                if (TypeOf(sym) is not { } actual) continue;
                if (Fits(actual, candidate)) typed++;
                else if (sym is PhiSym merged && ManagedTypes.IsReferenceType(actual) && seen.Add(merged)) pending.Push(merged);
                else return false;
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
                {
                    var joined = Defined(op.Args[1]) is { } a ? (Defined(op.Args[2]) is { } b ? Join(a, b) : a) : Defined(op.Args[2]);
                    // 按条件选出来的两个位置：和 φ 一样，结果是引用，读写都只有一次。
                    return joined is null && MergedAddresses && op.Width == 64 && !SymTable.IsZero(op.Args[1]) && !SymTable.IsZero(op.Args[2]) ? CommonAddress([op.Args[1], op.Args[2]]) : joined;
                }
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
                        // 两个地址相减是字节数，不是地址。
                        if ((operand ?? other) is PointerRef or ByRefRef && op.Width == 64 && Linear(op).Terms.Where(t => IsAddressRoot(t.Atom)).ToArray() is [_, _, ..] roots && roots.Sum(t => t.Factor) == 0) return null;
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
        // 引用和装着它的 ByReference<T> 是同一个值，合流处按引用看。
        if (a is ByRefRef { Element: var held } && held.Equals(Referent(b))) return a;
        if (b is ByRefRef { Element: var other } && other.Equals(Referent(a))) return b;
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
        return terms.Index is not null && RegionOf(terms.Root) is { Repeats: true } region
            && Stepped(terms, region.Start, ElementSize(region.Element), region.Kind == LocationKind.Reference) is { } stepped ? stepped : terms;
    }

    private readonly Dictionary<Sym, LinearForm> linear = [];

    /// <summary>同一个地址会问很多次，线性式留着用。合流的值后来化简成别的值时，原来的那一项不再是原子，重新算。</summary>
    private LinearForm Linear(Sym value)
    {
        value = SymTable.Resolve(value);
        if (linear.TryGetValue(value, out var known) && known.Terms.All(t => ReferenceEquals(SymTable.Resolve(t.Atom), t.Atom))) return known;
        var form = LinearForm.Of(values.Syms, value);
        // 字符串首字符的偏移，源码是取运行时常量（fixed 语句），没有内联时是一次调用。几个函数共用这份代码也一样，返回的都是这个数。
        foreach (var (atom, factor) in form.Terms)
            if (value.Width == 64 && ArrayIndex(values.Syms, atom) is ResultSym { Index: 0, Site: var call } && shapes(call).Candidates.Any(LibraryContracts.StringDataOffset))
                return linear[value] = Linear(values.Syms.Binary(BinOp.Add, value, values.Syms.Binary(BinOp.Mul,
                    values.Syms.Binary(BinOp.Sub, values.Syms.Const((ulong)Layout.StringChars, 64), atom, 64), values.Syms.Const(unchecked((ulong)factor), 64), 64), 64));
        return linear[value] = form;
    }

    /// <summary>
    /// 从线性式里选出基址：类型说明它是地址的项，必须恰好一个、系数为 1；有几个时不挑，写成从零起的偏移，
    /// 谁也定不了位。没有这样的项时，系数为 1 的项当作基址，由使用者决定认不认。
    /// 其余各项合成一个下标，比例是系数的最大公约数。一个系数为 1 的项也没有时，基址是地址本身，表示没有基址。
    /// </summary>
    private (Sym Root, long Offset, Sym? Index, int Scale) AddressTerms(Sym address)
    {
        address = SymTable.Resolve(address);
        if (address is LocalSym local) return (local, 0, null, 0);
        // 移动的指针换成它的基址加下标。几个数组共用一个指针时，别的数组写成两个基址之差加这个指针，换过之后原来的基址就消掉了。
        // 本身就是引用或指针、又没有别的基址时照旧当基址用；几条路径合到一起的数组元素的地址也是。
        var given = Linear(address);
        var unfolded = Unfolded(address, (moving, walk) => (walk.Exact || !(unchecked((long)given.Constant) + walk.Lowest < RegionOf(walk.Base!)!.Value.Start - walk.Size))
            && (walk.Moving && !walk.Exact || !IsAddressRoot(moving) || given.Terms.Count(t => IsAddressRoot(t.Atom)) > 1));
        var form = unfolded is null ? given : Linear(unfolded);
        var offset = unchecked((long)form.Constant);
        var bases = form.Terms.Where(t => IsAddressRoot(t.Atom)).ToArray();
        // 指针减去它自己的基址只剩下距离，不是地址。
        if (bases.Length > 1 || bases is [(_, not 1)] || unfolded is not null && bases.Length == 0) return (values.Syms.Zero(64), 0, address, 1);
        var single = form.Terms.Where(t => t.Factor == 1).Select(t => t.Atom).ToArray();
        var root = bases is [var (only, _)] ? only : single.Length > 1 ? single[1] : single.FirstOrDefault();
        var rest = form.Terms.Where(t => t.Factor != 1 || !ReferenceEquals(t.Atom, root)).ToArray();
        if (root is LocalSym { Space.Kind: LocalKind.Frame } frame && rest.Length == 0
            && values.Environment.Frame(values.Syms, frame.Offset + offset) is LocalSym { Space.Kind: not LocalKind.Frame } mapped)
            return (mapped, 0, null, 0);
        if (rest.Length == 0) return (root ?? address, offset, null, 0);
        var scale = rest.Aggregate(0UL, (g, t) => (ulong)BigInteger.GreatestCommonDivisor(g, BigInteger.Abs(t.Factor)));
        if (scale > int.MaxValue) return (values.Syms.Zero(64), 0, address, 1);
        if (rest is [(var alone, > 0)]) return (root ?? address, offset, unfolded is not null && ArrayIndex(values.Syms, alone) is PhiSym { Width: 32 } counter ? counter : alone, (int)scale);
        Sym? index = null;
        foreach (var (atom, factor) in rest.OrderByDescending(t => t.Factor > 0))
        {
            var times = (ulong)(BigInteger.Abs(factor) / scale);
            var part = times == 1 ? atom : values.Syms.Binary(BinOp.Mul, atom, values.Syms.Const(times, 64), 64);
            index = index is null ? factor > 0 ? part : values.Syms.Unary(UnOp.Neg, part, 64) : values.Syms.Binary(factor > 0 ? BinOp.Add : BinOp.Sub, index, part, 64);
        }
        return (root ?? address, offset, index, (int)scale);
    }

    private bool IsAddressRoot(Sym term) => term is EntitySym or LocalSym || TypeOf(term) is { } t && (ManagedTypes.IsReferenceType(t) || t is ByRefRef or PointerRef || Referent(t) is not null);

    /// <summary>
    /// 地址处正好 width 位的位置：访问的就是这个字段、元素或所指内容的全部，位置的类型也是这么宽。
    /// 只访问其中几个字节时不是这个位置（见 <see cref="Enclosing"/> 与 <see cref="Split"/>），当成它会多读几位，或者多写几位。
    /// 引用和指针所指的标量按别的宽度访问时，类型是同宽的整数。
    /// </summary>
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
                return new(LocationKind.Dimension, multiArray, null, dimension, null, [], types.Integer(width, true));
            if (boundOffset == Layout.ArrayBoundLowerBound && width == 32)
                return new(LocationKind.LowerBound, multiArray, null, dimension, null, [], types.Int32);
            return null;
        }
        return (RegionOf(root) is { } region ? Place(region, root, offset, index, scale, width) : null) ?? (index is null ? null : Either(root, offset, index, scale, width));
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
        if (Stepped((root, offset, index, scale), 0, size, true) is { } stepped) (_, offset, index, scale) = stepped;
        if (RegionOf(root) is not { Kind: LocationKind.Reference } region || !ManagedTypes.IsVoid(region.Element) || index is null || offset != 0
            || Place(region with { Element = element }, root, 0, index, scale, StorageBits(element)) is not { } location) return null;
        return pointerElements[(SymTable.Resolve(address), size * 8)] = location;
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
    /// 多维数组元素各维的下标：元素按行优先存放，codegen 的 GetAt/SetAt 不减下界，线性下标为 ((i0·n1 + i1)·n2 + i2)…，
    /// 每层的乘数是同一数组下一维长度的读取。逐层拆出各维下标，都要是 int32（或其扩展）。
    /// </summary>
    private Sym[]? MultiIndices(Sym root, int rank, Sym linear)
    {
        var indices = new Sym[rank];
        for (var dimension = rank - 1; dimension >= 0; dimension--)
        {
            Sym at;
            if (dimension == 0) at = linear;
            else if (OuterIndex(root, linear, dimension) is var (inner, outer)) (at, linear) = (inner, outer);
            else return null;
            if (Index32(at) is not { } narrow) return null;
            indices[dimension] = narrow;
        }
        return indices;
    }

    /// <summary>乘积交换两个因子（运行时元素大小可能在任一侧）。</summary>
    private Sym Commuted(Sym product) => SymTable.Resolve(product) is OpSym { Op.Kind: OperatorKind.Binary, Args: [var left, var right] } mul && mul.Op.Binary == BinOp.Mul
        ? values.Syms.Binary(BinOp.Mul, right, left, mul.Width) : product;

    /// <summary>linear = i + n·rest，n 是数组第 dimension 维长度的读取：给出 (i, rest)；没有其他加数时 i 为 0。</summary>
    private (Sym Inner, Sym Outer)? OuterIndex(Sym array, Sym linear, int dimension)
    {
        var form = Linear(linear);
        if (form.Terms.Any(t => t.Factor != 1)) return null;
        var terms = form.Terms.Select(t => t.Atom).Concat(form.Constant == 0 ? [] : [values.Syms.Const(form.Constant, linear.Width)]).ToArray();
        for (var t = 0; t < terms.Length; t++)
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
            ? (values.Syms.Binary(BinOp.Mul, values.Syms.Convert(ConvKind.SignExtend, index, 64), values.Syms.Const((ulong)(scale / size), 64), 64), size)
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

    /// <summary>
    /// 访问整个落在哪个标量里，从它的第几位开始；不要求是它的全部。落在同一个标量里的访问，效果、判空与越界检查都相同。
    /// </summary>
    public (Location Whole, int Bit)? Enclosing(Sym address, int width) => Locate(address, width) is { } exact ? (exact, 0)
        : width is 8 or 16 or 32 && Split(address, width) is [{ Bit: 0 } part] && part.Width == width ? (part.Leaf, part.FieldBit) : null;

    /// <summary>较窄的机器读取完全位于一个整数或指针之内；按小端位偏移读取后截断。</summary>
    public AccessPart? NarrowRead(ReadSym read) => read.Width is 8 or 16 or 32
        && Split(read.Address, read.Width) is [{ Bit: 0 } part] && part.Width == read.Width
        && types.Kind(part.Leaf.Type) is TypeKind.Int or TypeKind.Pointer && read.Width < StorageBits(part.Leaf.Type) ? part : null;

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
    /// 声明了大小的值类型（固定缓冲区）尾部没有字段对应，整个落在访问内时自成一段，Leaf 是这个值类型。
    /// 不属于任何字段的字节是填充；不能定位又不是填充时拆分不成立，返回 null。
    /// </summary>
    public IReadOnlyList<AccessPart>? Split(Sym address, int width)
    {
        var bytes = width / 8;
        var parts = new List<AccessPart>();
        Sym At(long offset) => offset == 0 ? address : values.Syms.Binary(BinOp.Add, address, values.Syms.Const(unchecked((ulong)offset), 64), 64);
        int Bits(Location location) => ManagedTypes.IsReferenceType(location.Type) ? 64 : types.Size(location.Type) * 8;
        // 只有一个标量的结构体按同样的宽度定位时停在结构体上：里面的那个标量就是这一段。
        Location Innermost(Location location) => location.Type is DefinitionRef structure && types.Kind(structure) == TypeKind.Struct
            && types.Projections(structure).ToArray() is [{ Bit: 0 } only] && only.Width == types.Size(structure) * 8
            ? location with { Path = [.. location.Path, .. only.Path], Type = only.Type } : location;
        for (var at = 0; at < bytes;)
        {
            var piece = At(at);
            AccessPart? part = null;
            if (DeclaredSize(piece) is { } declared && at + declared <= bytes && Locate(piece, declared * 8) is { Reinterpreted: false } buffer)
                part = new(buffer, at * 8, 0, declared * 8);
            // 从此处开始的字段：整个落在访问内为整段，超出访问末尾为部分段。
            foreach (var w in part is null ? new[] { 64, 32, 16, 8 } : [])
                if (Locate(piece, w) is { } found && (!found.Reinterpreted || Untyped(found)) && Innermost(found) is var location && types.Kind(location.Type) != TypeKind.Struct && Bits(location) == w)
                {
                    part = new(location, at * 8, 0, Math.Min(w, (bytes - at) * 8));
                    break;
                }
            // 此处落在字段中间：从字段内的位置起的部分段。
            for (var k = 1; part is null && k < 8; k++)
                foreach (var w in new[] { 64, 32, 16 })
                    if (k < w / 8 && Locate(At(at - k), w) is { Reinterpreted: false } containing && types.Kind(containing.Type) != TypeKind.Struct && Bits(containing) == w)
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
    public bool Padding(Sym address) => Container(address) is var (owner, offset, statics, thread) && !Covered(owner, offset, statics, thread);

    /// <summary>从地址处开始、尾部有内容却没有字段的值类型字段（<see cref="ManagedTypes.IsDeclaredTail"/>）的字节数；有几层时取最外层。</summary>
    private int? DeclaredSize(Sym address)
    {
        if (Container(address) is not var (owner, offset, statics, thread)) return null;
        for (TypeRef? current = owner; current is DefinitionRef d && types.Layouts.Of(d) is { } layout;)
        {
            var slots = thread ? layout.ThreadStatics : statics ? layout.Statics : layout.Fields;
            if (slots.FirstOrDefault(s => types.Kind(s.Type) == TypeKind.Struct && s.Offset <= offset && offset < s.Offset + types.Size(s.Type)) is { Type: DefinitionRef inner } slot)
            {
                if (slot.Offset == offset && types.IsDeclaredTail(inner, types.Size(inner) - 1)) return types.Size(inner);
                (current, offset, statics, thread) = (inner, offset - slot.Offset + Layout.ObjectHeaderSize, false, false);
            }
            else current = statics ? null : d.Definition.BaseType?.Substitute(d.Arguments, []);
        }
        return null;
    }

    /// <summary>地址所在的类型和其中的偏移（实例含对象头）。</summary>
    private (TypeRef Owner, long Offset, bool Statics, bool Thread)? Container(Sym address)
    {
        var (root, offset, index, scale) = Decompose(address);
        if (root is LocalSym local && index is null && memory.Find(local.Space, local.Offset + offset, 1) is { Promoted: false } cell
            && CellType(cell) is { } cellType && types.Kind(cellType) == TypeKind.Struct)
            return (cellType, local.Offset + offset - cell.Start + Layout.ObjectHeaderSize, false, false);
        if (root is EntitySym { Symbol: { Kind: SymbolKind.StaticFields or SymbolKind.ThreadStaticFields, Value: TypeRef owner } entity } && index is null)
            return (owner, offset, true, entity.Kind == SymbolKind.ThreadStaticFields);
        if (RegionOf(root) is { } region && (region.Kind == LocationKind.Instance || types.Kind(region.Element) == TypeKind.Struct)
            && Within(region, root, offset, index, scale, 0) is var (_, _, inside))
            return (region.Element, inside + Layout.ObjectHeaderSize, false, false);
        return null;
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
        return !statics && owner is DefinitionRef structure && types.Kind(owner) == TypeKind.Struct && types.IsDeclaredTail(structure, (int)(offset - Layout.ObjectHeaderSize));
    }

    /// <summary>width 位正好是这个类型的全部；bool 也可以只取最低位。不透明值没有固定位宽，只按位置访问（width 为负）。</summary>
    private bool Whole(TypeRef type, int width) => width == StorageBits(type) || width < 0 && types.Kind(type) != TypeKind.Struct || width == 1 && types.Kind(type) == TypeKind.Bool;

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
