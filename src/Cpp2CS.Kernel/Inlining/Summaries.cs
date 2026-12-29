using System.Collections.Immutable;
using System.Reflection;
using Cpp2CS.Ir;

namespace Cpp2CS.Recovery.Inlining;

/// <summary>已证明的值类型构造；实参的 IL 类型转换由下降完成。Constructor 也可以是返回这个值的静态工厂方法（<see cref="Factory"/>），写成一次调用。</summary>
internal sealed record ValueConstruction(MethodRef Constructor, IReadOnlyList<ManagedValue> Arguments, ManagedBody Body)
{
    public bool Factory => Constructor.Method.IsStatic;
    /// <summary>工厂方法的调用；result 是承接返回值的局部。</summary>
    public ManagedCall Call(ulong address, IReadOnlyList<ManagedValue> arguments, LocalValue result) =>
        new(address, new ManagedInvocation(Constructor, null, arguments, false), result) { Inlined = true, ProofBody = Body };
}

/// <summary>
/// 模板的语义摘要：模板从入口单独执行到底（形参为未知量）得到的各条路径：路径条件、事件、写入、返回值。
/// 访问器、值类型构造都按摘要判定，不看方法体的写法。
/// </summary>
internal sealed class TemplateSummaries(ManagedTypes types, InlineEvidence evidence)
{
    private sealed record PathSummary(ImmutableList<Term> Phi, SideState State, Stop End, List<EventInfo> Events);

    private sealed record Run(TermTable Terms, Interpreter Interpreter, Term[] Formals, List<PathSummary> Paths, Term? Constructed);

    /// <param name="templates">给出时，从内联代码证明出的调用与构造按模板展开，不算事件。</param>
    private Run? Execute(Program program, bool construct, Func<MethodRef, Program?>? templates = null)
    {
        var method = program.Method;
        var definition = method.Method;
        var terms = new TermTable(types);
        var solver = new Solver(terms, types);
        var interpreter = new Interpreter(types, solver, evidence) { StepBudget = 2000 };
        var formals = new Term[definition.Parameters.Count + 1];
        formals[0] = definition.IsStatic || construct ? terms.Zero64
            : interpreter.Atom(AtomKind.Formal, -1, definition.Owner.IsValueType ? new ByRefRef(method.DeclaringType) : method.DeclaringType);
        for (var i = 0; i < definition.Parameters.Count; i++)
            formals[i + 1] = interpreter.Atom(AtomKind.Formal, i, method.Concrete(definition.Parameters[i].Type));
        var side = new SideState { Frames = [] };
        var evt = new EventInfo(construct ? EventKind.Construct : EventKind.Call, method, definition.IsStatic || construct ? null : formals[0], formals.Skip(1).ToArray(), false);
        interpreter.Unfold(side, program, evt, null);
        var constructed = side.Frames[0].Constructed;
        var paths = new List<PathSummary>();
        var stack = new Stack<(SideState Side, ImmutableList<Term> Phi, List<EventInfo> Events)>();
        stack.Push((side, [], []));
        var serial = 0;
        while (stack.TryPop(out var current))
        {
            if (paths.Count + stack.Count > 32) return null;
            var (state, phi, events) = current;
            while (true)
            {
                var stop = interpreter.Advance(state, phi);
                if (stop.Kind == StopKind.Fork)
                {
                    foreach (var literal in stop.Alternatives!.Reverse())
                    {
                        if (solver.Decide(phi, literal) == false) continue;
                        var child = state.Clone();
                        child.Stop = null;
                        stack.Push((child, phi.Add(literal), [.. events]));
                    }
                    break;
                }
                if (stop is { Kind: StopKind.Event, Event: { Inlined: true, Virtual: false, Identity: MethodRef inlined } nested } && state.Frames.Count < Program.UnfoldDepth
                    && templates?.Invoke(inlined) is { Body.Regions.Count: 0 } template)
                {
                    if (nested.Kind == EventKind.Construct) interpreter.BeginConstruct(state, template, nested);
                    else interpreter.Unfold(state, template, nested, null);
                    continue;
                }
                if (stop.Kind == StopKind.Event)
                {
                    events.Add(stop.Event!);
                    interpreter.Complete(state, stop.Event!, interpreter.Result(stop.Event!, ++serial));
                    continue;
                }
                paths.Add(new PathSummary(phi, state, stop, events));
                break;
            }
        }
        return new Run(terms, interpreter, formals, paths, constructed);
    }

    // ---- 只读 ----

    private readonly Dictionary<MethodRef, bool> readOnly = [];

    /// <summary>方法只读：每条路径都没有事件，也没有对外可见的写入（结局是返回或抛出）。对它的调用不改变内存。</summary>
    public bool IsReadOnly(Program program)
    {
        if (readOnly.TryGetValue(program.Method, out var known)) return known;
        return readOnly[program.Method] = Quiet(program, false);
    }

    private readonly Dictionary<MethodRef, bool> onlyBuilds = [];

    /// <summary>
    /// 值类型的构造函数只写正在构造的值：没有事件，也没有别的对外可见的写入。按引用传给它的内容还是原来的。
    /// 类的构造函数这里没有给它对象，写第一个字段就按空引用抛出，后面写了什么看不到，不作判断。
    /// </summary>
    public bool OnlyBuilds(Program constructor)
    {
        if (onlyBuilds.TryGetValue(constructor.Method, out var known)) return known;
        return onlyBuilds[constructor.Method] = constructor.Method.Method.Owner.IsValueType && Quiet(constructor, true);
    }

    private bool Quiet(Program program, bool construct) => program.Body.Regions.Count == 0 && Execute(program, construct) is { } run
        && run.Paths.All(p => p.Events.Count == 0 && p.End.Kind is StopKind.Return or StopKind.Throw
            && p.State.Writes.All(w => TermTable.Immutable(w.Location) || run.Interpreter.Private(p.State, w.Location)));

    private readonly Dictionary<(MethodRef, int), bool> onlyContents = [];

    /// <summary>
    /// 方法只用引用形参 parameter（-1 为接收者）所指的内容：判断、返回值与抛出的对象里，这个地址只出现在按声明的类型读它的一个叶子的地方。
    /// 比较两个引用是不是同一处、把地址带出来、换一种更宽的类型读到后面去的都不算：内容相同的两处，结果也可以不同。
    /// </summary>
    public bool UsesOnlyContents(Program program, int parameter)
    {
        if (onlyContents.TryGetValue((program.Method, parameter), out var known)) return known;
        return onlyContents[(program.Method, parameter)] = Contents();

        bool Contents()
        {
            var type = parameter < 0 ? program.Method.DeclaringType : (program.Method.Concrete(program.Method.Method.Parameters[parameter].Type) as ByRefRef)?.Element;
            if (type is null || program.Body.Regions.Count > 0 || Execute(program, false) is not { } run) return false;
            var (formal, leaves) = (run.Formals[parameter + 1], run.Interpreter.Leaves(type).Select(l => (l.Path, l.Width)).ToHashSet());
            // 声明的叶子之一：地址就在它自己的位置上，没有别的用处。
            bool Declared(Term term) => term is { Kind: TermKind.Read, Args: [{ Root: RootKind.Reference } place] } && ReferenceEquals(place.Args[0], formal) && leaves.Contains((TermTable.PathOf(place), term.Width));
            bool Only(Term term) => Declared(term) || !ReferenceEquals(term, formal) && term.Args.All(Only);
            return run.Paths.All(p => p.Phi.Concat(new[] { p.End.Value, p.End.Thrown?.Exception }.OfType<Term>()).All(Only));
        }
    }

    /// <summary>方法返回时某个形参（-1 为接收者）所指对象的字段里是什么：一个常量，或正是返回值（Constant 为 null）。</summary>
    internal readonly record struct Post(int Parameter, FieldRef Field, TypeRef Type, int Width, ulong? Constant)
    {
        /// <summary>内容就是第几个形参。</summary>
        public int? Argument { get; init; }
    }

    private readonly Dictionary<MethodRef, Post[]> posts = [];

    /// <summary>
    /// 每条返回路径上都写过、内容又能这样说清的字段。原生代码里内联的方法体让后面的代码知道刚写了什么（MoveNext 置了标志，Current 就不再检查它），
    /// 折回成调用之后要由被调方法得知。
    /// </summary>
    public IReadOnlyList<Post> Posts(Program program, Func<MethodRef, Program?> templates)
    {
        if (posts.TryGetValue(program.Method, out var known)) return known;
        posts[program.Method] = [];
        if (program.Body.Regions.Count > 0 || Execute(program, false, templates) is not { } run) return [];
        var returning = run.Paths.Where(p => p.End.Kind == StopKind.Return).ToArray();
        if (returning.Length == 0) return [];
        var found = new List<Post>();
        foreach (var (location, _) in returning[0].State.Writes)
        {
            if (location.Root != RootKind.Field || TermTable.PathOf(location) is not { Count: 1 } path || Array.FindIndex(run.Formals, f => ReferenceEquals(f, location.Args[0])) is not (>= 0 and var parameter)) continue;
            var field = path.Fields[0];
            var type = field.DeclaringType is DefinitionRef owner ? field.Field.Type.Substitute(owner.Arguments, []) : field.Field.Type;
            // 从返回时的状态读：写过之后又有事件，或又写了可能是同一个对象的字段，读出来就不是写进去的值。
            var values = returning.Select(p => (Held: run.Interpreter.ReadValue(p.State, location, type, false), Returned: p.End.Value)).ToArray();
            if (values.All(v => v.Held is { IsConstant: true } held && held.Bits == values[0].Held!.Bits)) found.Add(new(parameter - 1, field, type, types.ValueWidth(type), values[0].Held!.Bits));
            else if (values.All(v => v.Held is not null && ReferenceEquals(v.Held, v.Returned))) found.Add(new(parameter - 1, field, type, types.ValueWidth(type), null));
            else if (Array.FindIndex(run.Formals, 1, f => values.All(v => ReferenceEquals(v.Held, f))) is >= 1 and var given) found.Add(new(parameter - 1, field, type, types.ValueWidth(type), null) { Argument = given - 1 });
        }
        return posts[program.Method] = [.. found];
    }

    private readonly Dictionary<MethodRef, bool> neverNull = [];

    /// <summary>方法返回对象引用，而且每条返回路径上都不是空：新建的对象，或这条路径上判过非空的值。</summary>
    public bool NeverNull(Program program, Func<MethodRef, Program?> templates)
    {
        if (neverNull.TryGetValue(program.Method, out var known)) return known;
        return neverNull[program.Method] = program.Body.Regions.Count == 0 && Execute(program, false, templates) is { } run
            && run.Paths.Where(p => p.End.Kind == StopKind.Return).ToArray() is { Length: > 0 } returning
            && returning.All(p => p.End.Value is { Width: 64 } value && run.Interpreter.Solver.Decide(p.Phi, run.Terms.Compare(Cond.Eq, value, run.Terms.Zero64)) == false);
    }

    // ---- 访问器 ----

    internal enum AccessorKind { None, Exact, Widened, BoolTest }

    private readonly Dictionary<(MethodRef, FieldRef, bool, bool, TypeRef?), AccessorKind> accessors = [];

    /// <summary>
    /// 方法是该字段的访问器：只有一条正常返回的路径，没有事件（静态字段所在类型的类初始化除外），
    /// getter 返回该字段（入口时的内容，结构体按全部叶子；也接受零扩展、符号扩展的整数读取和“字段是否非零”的布尔读取），
    /// setter 恰把第一个形参写入该字段；抛出只有接收者为空时的空引用异常（与字段访问本身相同）。
    /// </summary>
    public AccessorKind IsAccessor(Program program, FieldRef field, bool write, bool receiverParameter, TypeRef declared)
    {
        var key = (program.Method, field, write, receiverParameter, declared);
        if (accessors.TryGetValue(key, out var known)) return known;
        return accessors[key] = Accessor(program, field, write, receiverParameter, declared);
    }

    private AccessorKind Accessor(Program program, FieldRef field, bool write, bool receiverParameter, TypeRef declared)
    {
        if (program.Body.Regions.Count > 0 || Execute(program, false) is not { } run) return AccessorKind.None;
        var terms = run.Terms;
        var interpreter = run.Interpreter;
        var isStatic = field.Field.IsStatic;
        var definition = program.Method.Method;
        Term? receiver = isStatic ? null : receiverParameter ? run.Formals[1] : run.Formals[0];
        var path = terms.Path([field]);
        Term location;
        if (isStatic) location = terms.StaticRoot(path);
        else if (!receiverParameter && definition.Owner.IsValueType) location = terms.ReferenceRoot(receiver!, path);
        else location = terms.FieldRoot(receiver!, path);
        var fieldType = field.DeclaringType is DefinitionRef owner ? field.Field.Type.Substitute(owner.Arguments, []) : field.Field.Type;
        var empty = new SideState { Frames = [] };
        var returning = run.Paths.Where(p => p.End.Kind == StopKind.Return).ToArray();
        if (returning.Length != 1) return AccessorKind.None;
        foreach (var p in run.Paths.Where(p => p.End.Kind != StopKind.Return))
        {
            if (p.End.Kind != StopKind.Throw || p.End.Thrown!.ExceptionType != "System.NullReferenceException" || receiver is null) return AccessorKind.None;
            if (run.Interpreter.Solver.Decide(p.Phi, terms.Compare(Cond.Eq, receiver, terms.Zero64)) != true) return AccessorKind.None;
        }
        var only = returning[0];
        var owners = isStatic ? field.DeclaringType as DefinitionRef : null;
        if (only.Events.Any(e => !(e.Kind == EventKind.ClassInit && e.Identity is DefinitionRef ci && owners is not null && TypeRefs.SameInstantiation(ci, owners)))) return AccessorKind.None;
        var writes = only.State.Writes.Where(w => !TermTable.Immutable(w.Location) && !interpreter.Private(only.State, w.Location)).ToArray();
        if (!write)
        {
            if (writes.Length > 0 || only.End.Value is not { } value) return AccessorKind.None;
            if (interpreter.ReadValue(empty, location, fieldType, false) is not { } expected) return AccessorKind.None;
            if (ReferenceEquals(expected, value)) return AccessorKind.Exact;
            if (types.WideningInteger(fieldType, declared) && value.IsOp(OpCode.Convert) && value.Args.Length == 1
                && ReferenceEquals(value.Args[0], expected) && value.Width == types.ValueWidth(declared)
                && value.Conv == (ManagedTypes.IsSigned(fieldType) ? ConvKind.SignExtend : ConvKind.ZeroExtend))
                return AccessorKind.Widened;
            var tested = value.IsOp(OpCode.Convert) && value.Conv == ConvKind.ZeroExtend && value.Args.Length == 1
                && value.Width == types.ValueWidth(types.Boolean) ? value.Args[0] : value;
            if (types.Kind(fieldType) == TypeKind.Int && declared.Equals(types.Boolean)
                && tested.IsOp(OpCode.Compare) && tested.Cond == Cond.Ne && tested.Args.Length == 2
                && ReferenceEquals(tested.Args[0], expected) && tested.Args[1].IsConstant && tested.Args[1].Bits == 0)
                return AccessorKind.BoolTest;
            return AccessorKind.None;
        }
        if (only.End.Value is not null || run.Formals.Length < 2) return AccessorKind.None;
        var target = new SideState { Frames = [] };
        interpreter.Write(target, location, run.Formals[1], fieldType);
        return writes.Length == target.Writes.Count
            && target.Writes.All(t => writes.Any(w => ReferenceEquals(w.Location, t.Location) && ReferenceEquals(w.Value, t.Value))) ? AccessorKind.Exact : AccessorKind.None;
    }

    // ---- 值类型构造 ----

    /// <summary>值类型构造的摘要：新值各叶子的内容（常量、形参或其叶子、经 ref 形参的读取）。</summary>
    private sealed record ValueConstructor(MethodRef Method, ManagedBody Body, Term[] Leaves, Leaf[] Shape, Interpreter Interpreter);

    private readonly Dictionary<(DefinitionRef, bool Factories), ValueConstructor[]> valueConstructors = [];

    private static int? FormalIndex(Term atom) => atom.IsAtom(AtomKind.Formal) ? atom.Key switch
    {
        int k when k >= 0 => k,
        TermTable.LeafKey { Root: int k } when k >= 0 => k,
        _ => null,
    } : null;

    /// <summary>
    /// 构造函数（factories 时为声明类型上返回本类型的静态方法）只写新值、没有事件也不抛出，且新值每片叶子都是常量、形参（的叶子）或经 ref 形参的读取。
    /// </summary>
    private ValueConstructor[] ValueConstructors(DefinitionRef structure, Func<MethodRef, Program?> templates, bool factories = false)
    {
        if (valueConstructors.TryGetValue((structure, factories), out var known)) return known;
        var found = new List<ValueConstructor>();
        foreach (var definition in structure.Definition.Methods.Where(m => m.GenericParameters.Count == 0
            && (factories ? m.IsStatic && m.Name != ".cctor" && m.ReturnType.Substitute(structure.Arguments, []).Equals(structure) : m.Name == ".ctor" && !m.IsStatic)))
        {
            var method = new MethodRef(definition, structure.Arguments, []);
            if (templates(method) is not { } program || program.Body.Regions.Count > 0 || Execute(program, !factories, factories ? templates : null) is not { } run) continue;
            if (run.Paths is not [{ End.Kind: StopKind.Return, Events.Count: 0 } only]) continue;
            var interpreter = run.Interpreter;
            if (only.State.Writes.Any(w => !TermTable.Immutable(w.Location) && !interpreter.Private(only.State, w.Location))) continue;
            if ((factories ? only.End.Value : run.Constructed is { } cell ? interpreter.ReadValue(only.State, cell.Location, structure, true) : null) is not { } content) continue;
            var leaves = content.Kind == TermKind.Tuple ? content.Args : [content];
            bool Simple(Term leaf) => leaf.IsConstant || FormalIndex(leaf) is not null
                || leaf.Kind == TermKind.Read && leaf.Location.Root == RootKind.Reference && leaf.Location.Args[0].Key is int k && k >= 0
                    && leaf.Location.Args[0].IsAtom(AtomKind.Formal);
            if (!leaves.Where((_, i) => !run.Terms.IsView(structure, i)).All(Simple)) continue;
            found.Add(new ValueConstructor(method, program.Body, leaves.ToArray(), interpreter.Leaves(structure), interpreter));
        }
        return valueConstructors[(structure, factories)] = found.ToArray();
    }

    public bool CanConstructValue(DefinitionRef structure, Func<MethodRef, Program?> templates) => ValueConstructors(structure, templates).Length > 0;

    /// <summary>
    /// 给定的值对应的构造。调用方能调用的构造函数优先；对得上的构造函数都不可访问时，源码只能经可访问的静态工厂方法得到这个值；
    /// 两者都没有时仍给出不可访问的构造函数，由写出后的校验判定。
    /// </summary>
    public ValueConstruction? Prove(DefinitionRef structure, IReadOnlyList<(IReadOnlyList<FieldRef> Path, ManagedValue Value)> leaves, Func<MethodRef, Program?> templates)
    {
        bool Callable(ValueConstruction construction) => evidence.CallFailure(construction.Constructor, null, null) is null;
        ValueConstruction? hidden = null;
        foreach (var constructed in Matching(structure, leaves, ValueConstructors(structure, templates)))
            if (Callable(constructed)) return constructed;
            else hidden ??= constructed;
        return hidden is null ? null : Matching(structure, leaves, ValueConstructors(structure, templates, factories: true)).FirstOrDefault(Callable) ?? hidden;
    }

    /// <summary>
    /// 以构造函数的摘要证明给定的值：给定的（路径，值）展开到新值的每片叶子（结构体值按字段取下去，缺的叶子为零），
    /// 常量叶子相等；形参叶子绑定为对应的值，结构体形参的各叶子须取自同一个值；经 ref 形参读取的叶子须取自同一个位置，形参绑定为它的地址。
    /// 每个形参都要绑定，各处一致。
    /// </summary>
    private IEnumerable<ValueConstruction> Matching(DefinitionRef structure, IReadOnlyList<(IReadOnlyList<FieldRef> Path, ManagedValue Value)> leaves, ValueConstructor[] candidates)
    {
        // 各候选都是同一个类型的，叶子的划分相同。
        if (candidates.Length == 0 || leaves.Any(l => !candidates[0].Shape.Any(s => Prefix(l.Path, s.Path.Fields)))) yield break;
        foreach (var candidate in candidates)
        {
            var parameters = candidate.Method.Method.Parameters;
            var binding = new ManagedValue?[parameters.Count];
            var valid = true;
            for (var i = 0; i < candidate.Leaves.Length && valid; i++)
            {
                if (candidate.Interpreter.Terms.IsView(structure, i)) continue;
                var shape = candidate.Shape[i];
                if (Desired(leaves, shape) is not { } desired) { valid = false; break; }
                var leaf = candidate.Leaves[i];
                if (leaf.IsConstant) valid = desired is ConstantValue c && (c.Bits & Mask(leaf.Width)) == leaf.Bits;
                else if (leaf.IsAtom(AtomKind.Formal) && leaf.Key is int index)
                    valid = Bind(binding, index, desired);
                else if (leaf.IsAtom(AtomKind.Formal) && leaf.Key is TermTable.LeafKey { Root: int structIndex, Path: var pathId })
                {
                    var type = candidate.Method.Concrete(parameters[structIndex].Type);
                    var formalLeaf = candidate.Interpreter.Leaves(type).FirstOrDefault(l => l.Path.Id == pathId);
                    valid = formalLeaf is not null && Strip(desired, formalLeaf.Path.Fields) is { } root && root.Type.Equals(type) && Bind(binding, structIndex, root);
                }
                else if (leaf.Kind == TermKind.Read && leaf.Location.Args[0].Key is int byRef)
                {
                    var target = Strip(desired, TermTable.PathOf(leaf.Location).Fields);
                    valid = target is LocalValue or ArgumentValue or FieldValue or StaticFieldValue or ArrayElementValue or IndirectValue
                        && candidate.Method.Concrete(parameters[byRef].Type) is ByRefRef reference && reference.Element.Equals(target.Type)
                        && Bind(binding, byRef, new AddressValue(target));
                }
                else valid = false;
            }
            if (valid && binding.All(b => b is not null)) yield return new ValueConstruction(candidate.Method, binding!, candidate.Body);
        }
    }

    private static ulong Mask(int width) => width >= 64 ? ulong.MaxValue : (1UL << width) - 1;

    /// <summary>新值在叶子 shape 处的值：给定路径恰为该叶子时取给定值，为它的前缀时从给定的结构体值取下去；没有给定的叶子为零。</summary>
    private ManagedValue? Desired(IReadOnlyList<(IReadOnlyList<FieldRef> Path, ManagedValue Value)> leaves, Leaf shape)
    {
        var path = shape.Path.Fields;
        foreach (var (prefix, value) in leaves)
        {
            if (!Prefix(prefix, path)) continue;
            var current = value;
            for (var i = prefix.Count; i < path.Length; i++)
            {
                switch (current)
                {
                    case ComposedValue composed:
                        var rest = path.Skip(i).ToArray();
                        var part = composed.Leaves.FirstOrDefault(f => Prefix(f.Path, rest));
                        if (part.Value is null) return new ConstantValue(0, shape.Type, types.ValueWidth(shape.Type));
                        current = part.Value;
                        i += part.Path.Count - 1;
                        continue;
                    case ConstantValue { Bits: 0 }:
                        return new ConstantValue(0, shape.Type, types.ValueWidth(shape.Type));
                    case LocalValue or ArgumentValue or FieldValue or StaticFieldValue or ArrayElementValue or IndirectValue:
                        var field = path[i];
                        var type = field.DeclaringType is DefinitionRef owner ? field.Field.Type.Substitute(owner.Arguments, []) : field.Field.Type;
                        current = new FieldValue(current, field, type, types.ValueWidth(type));
                        continue;
                    default:
                        return null;
                }
            }
            return current;
        }
        return new ConstantValue(0, shape.Type, types.ValueWidth(shape.Type));
    }

    /// <summary>去掉值末尾的字段访问链 path，得到被访问的根；不是这条链时为 null。</summary>
    private static ManagedValue? Strip(ManagedValue value, IReadOnlyList<FieldRef> path)
    {
        for (var i = path.Count - 1; i >= 0; i--)
        {
            if (value is not FieldValue field || field.Field.Field != path[i].Field) return null;
            value = field.Receiver;
        }
        return value;
    }

    private static bool Bind(ManagedValue?[] binding, int index, ManagedValue value)
    {
        if (binding[index] is { } bound) return Cpp2CS.Managed.ManagedStructure.Value(bound, value);
        binding[index] = value;
        return true;
    }

    private static bool Prefix(IReadOnlyList<FieldRef> prefix, IReadOnlyList<FieldRef> path) =>
        prefix.Count <= path.Count && path.Take(prefix.Count).SequenceEqual(prefix);
}
