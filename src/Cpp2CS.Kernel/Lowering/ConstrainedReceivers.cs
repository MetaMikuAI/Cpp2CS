using Cpp2CS.Ir;
using Cpp2CS.Recovery.Effects;
using Cpp2CS.Recovery.Inlining;

namespace Cpp2CS.Recovery.Lowering;

/// <summary>
/// 类型形参上的虚调用：接收者是经引用读出的 T 时，写成对这个地址的受约束调用（ECMA-335 III.2.1）。
/// 泛型定义取自引用类型的实例，原生代码先读出对象引用、判空再分派；源码写的是 x.M()，编译器对类型形参固定生成 constrained. T callvirt。
/// 引用类型的实例上两者相同；值类型的实例上，读出再调用的是副本，方法对自身的改动会丢失。
/// 定义取自值类型的实例时，原生代码直接调用那个实参自己的方法，同样写成受约束调用，方法体不再提到某个实例的类型，代入别的实参才能核对。
/// </summary>
internal static class ConstrainedReceivers
{
    public static ManagedBody Run(ManagedBody body, ManagedTypes types)
    {
        body = Copies(body);
        var program = new Lazy<Program>(() => Program.Compile(body, types));
        var blocks = body.Blocks.ToDictionary(b => b.Address, b => b.Statements.ToArray());
        var changed = false;
        foreach (var (block, statements) in blocks)
            for (var i = 0; i < statements.Length; i++)
            {
                if (statements[i] is ManagedCall { Invocation: { Receiver: { } storage } own } direct && own.ThroughConstraint() is var (type, declared))
                {
                    statements[i] = direct with { Pending = null, Invocation = own with { Method = declared, Receiver = storage.Type is ByRefRef ? storage : new AddressValue(storage), Virtual = true, Constraint = type } };
                    changed = true;
                    continue;
                }
                // 受约束调用在调用时才读引用：实参求值不能有事件，也不能触发类初始化，否则读取会移到它们之后。
                if (statements[i] is not ManagedCall { Invocation: { Virtual: true, Receiver.Type: GenericParameterRef parameter } invocation } call
                    || !invocation.Arguments.All(Movable)) continue;
                if (Loaded(body, program, blocks, block, i, invocation, parameter) is not var (address, absorbed)) continue;
                foreach (var (at, index) in absorbed) blocks[at][index] = null!;
                statements[i] = call with { Invocation = invocation with { Receiver = address, Constraint = parameter } };
                changed = true;
            }
        return !changed ? body : body with { Blocks = body.Blocks.Select(b => b with { Statements = blocks[b.Address].Where(s => s is not null).ToArray() }).ToArray() };
    }

    /// <summary>定义取自值类型的实例时，T 的值复制到见证类型的局部再取地址调用：局部只接过这个值，它就是 T；按见证类型声明也写不合法。</summary>
    private static ManagedBody Copies(ManagedBody body)
    {
        var statements = body.Blocks.SelectMany(b => b.Statements).ToArray();
        var copies = statements.OfType<ManagedAssignment>().Where(a => a.Value.Type is GenericParameterRef { Binding.Layout: { } layout } && layout.Equals(a.Target.Type)).DistinctBy(a => a.Target.Variable)
            .Where(a => statements.Count(s => Program.Definitions(s).Contains(a.Target.Variable)) == 1 && !statements.SelectMany(ManagedValues.Edges).SelectMany(e => e.Copies).Any(c => c.Target.Variable.Equals(a.Target.Variable)))
            .ToDictionary(a => a.Target.Variable, a => a.Value);
        if (copies.Count == 0) return body;
        ManagedValue Value(ManagedValue v) => v is LocalValue l ? Local(l) : v is AddressValue { Target: LocalValue held } ? new AddressValue(Local(held)) : ManagedValues.Map(v, Value);
        LocalValue Local(LocalValue l) => copies.TryGetValue(l.Variable, out var value) ? l with { Type = value.Type, Width = value.Width } : l;
        return body with { Blocks = body.Blocks.Select(b => b with { Statements = b.Statements.Select(s => ManagedValues.Map(s, Value) is ManagedAssignment a ? a with { Target = Local(a.Target) } : ManagedValues.Map(s, Value)).ToArray() }).ToArray() };
    }

    /// <summary>
    /// 接收者是从字段或数组元素读到局部的 T，读出之后到调用之间只有判空：写成对原位置的调用。引用类型的实例上两种写法相同，
    /// 源码是 x.f?.M() 还是先取进局部，要看值类型的实例是不是在原位置调用；只读字段上的调用编译器固定先复制。
    /// </summary>
    public static ManagedBody InPlace(ManagedBody body)
    {
        var blocks = body.Blocks.ToDictionary(b => b.Address, b => b.Statements.ToArray());
        var incoming = blocks.SelectMany(b => b.Value.SelectMany(ManagedValues.Edges).Select(e => (e.Target, From: b.Key, Edge: e))).ToLookup(e => e.Target);
        var changed = false;
        foreach (var (address, statements) in blocks)
            for (var i = 0; i < statements.Length; i++)
                if (statements[i] is ManagedCall { Invocation: { Virtual: true, Constraint: null, Receiver: LocalValue { Type: GenericParameterRef parameter } held } invocation } call && invocation.Arguments.All(Movable) && Place(address, i, held.Variable) is { } place)
                {
                    statements[i] = call with { Invocation = invocation with { Receiver = new AddressValue(place), Constraint = parameter } };
                    changed = true;
                }
        return !changed ? body : body with { Blocks = body.Blocks.Select(b => b with { Statements = blocks[b.Address] }).ToArray() };

        ManagedValue? Place(ulong block, int index, Variable held)
        {
            var assigned = new HashSet<Variable>();
            for (var visited = new HashSet<ulong>(); visited.Add(block);)
            {
                for (var i = index - 1; i >= 0; i--)
                    switch (blocks[block][i])
                    {
                        case ManagedAssignment { Target.Variable: var target, Value: var value } when target.Equals(held):
                            return value is FieldValue { Accessor: null, Field.Field: var field } && (field.Attributes & System.Reflection.FieldAttributes.InitOnly) == 0 || value is ArrayElementValue
                                ? ManagedValues.Walk(value).OfType<LocalValue>().Any(l => assigned.Contains(l.Variable)) ? null : value : null;
                        case ManagedAssignment { Target.Variable: var other, Value: var value } when Movable(value): assigned.Add(other); break;
                        case ManagedCheck { Condition: var condition } when Movable(condition): break;
                        default: return null;
                    }
                if (incoming[block].ToArray() is not [var (_, from, edge)] || !edge.Copies.All(c => Movable(c.Value)) || edge.Copies.Any(c => c.Target.Variable.Equals(held))
                    || blocks[from][^1] is not ManagedJump and not ManagedBranch || blocks[from][^1] is ManagedBranch { Condition: var tested } && !Movable(tested)
                    || body.Regions.Any(r => r.Try.Contains(from) != r.Try.Contains(block) || r.HandlerEntry == block)) return null;
                assigned.UnionWith(edge.Copies.Select(c => c.Target.Variable));
                (block, index) = (from, blocks[from].Length - 1);
            }
            return null;
        }
    }

    /// <summary>接收者的读取可以移到这个求值之后：没有事件，也不读静态字段，它可能触发类初始化，静态构造函数能改写接收者所在的存储。</summary>
    private static bool Movable(ManagedValue value) => EntryFacts.Evaluable(value)
        && !ManagedValues.Walk(value).Any(v => v is StaticFieldValue field && ClassInitialization.TriggersOnStaticField(field.Field.DeclaringType));

    /// <summary>求值除了空引用不抛别的异常；读静态字段可能触发类初始化，算会抛出。</summary>
    private static bool Quiet(ManagedValue value) => (ManagedEffects.Value(value).Exceptions & ~ExceptionEffect.NullReference) == 0;

    /// <summary>
    /// 接收者是经引用读出的 T：直接读出，或读到只为这次调用服务的局部。返回引用，以及并入调用的语句：局部的读取，和从同一个引用读出的值的判空
    /// （受约束调用在引用类型上自己判空，抛出的异常相同；值类型装箱后不是空）。
    /// 从读取到调用之间不能改变存储：沿唯一前驱往回找，途中只允许跳转、检查与没有事件、不触发类初始化的赋值（含边上的复制）。
    /// 判空与调用之间有抛出别的异常的检查、有自带越界检查的读取、有处理块还要读的局部被赋值、或两者不在同样的异常区里时不并入，
    /// 否则先抛出的异常、处理块看到的值或接住异常的处理块会变。
    /// 只读引用（in）上的调用，编译器对类型形参固定先复制到临时局部，方法改动的是副本，不写成对原地址的调用。
    /// </summary>
    private static (ManagedValue Address, List<(ulong Block, int Index)> Absorbed)? Loaded(ManagedBody body, Lazy<Program> program, Dictionary<ulong, ManagedStatement[]> blocks, ulong block, int index, ManagedInvocation invocation, GenericParameterRef parameter)
    {
        var statements = blocks.Values.SelectMany(s => s).Where(s => s is not null).ToArray();
        bool Fresh(Variable local) => statements.Count(s => Program.Definitions(s).Contains(local)) == 1
            && !statements.SelectMany(ManagedValues.Edges).SelectMany(e => e.Copies).Any(c => c.Target.Variable.Equals(local));
        int Uses(Variable local) => statements.SelectMany(Program.Uses).Count(v => v.Equals(local));
        bool Copied(ManagedValue reference) => reference is ArgumentValue { Index: >= 0 and var at } && body.Method.Method.Parameters[at].IsReadOnlyReference;
        var receiver = invocation.Receiver!;
        var address = receiver is IndirectValue { Address: { Type: ByRefRef { Element: var element } } direct } && element.Equals(parameter) && !Copied(direct) ? direct : null;
        var held = (receiver as LocalValue)?.Variable;
        var absorbed = new List<(ulong, int)>();
        var tests = new Dictionary<Variable, (ulong, int)>();
        var guarded = !invocation.Arguments.All(Quiet);
        var visited = new HashSet<ulong>();
        // 异常送到的处理块还要读这个局部：判空移到赋值之后，处理块看到的就是新值。
        bool Caught(Variable local, ulong at) => body.Regions.Any(r => r.Try.Contains(at) && program.Value.HandlerLiveIn(r).Contains(local));
        while (visited.Add(block))
        {
            for (var i = index - 1; i >= 0; i--)
                switch (blocks[block][i])
                {
                    case null: continue;
                    case ManagedAssignment { Target.Variable: var target, Value: IndirectValue { Address: ArgumentValue { Type: ByRefRef { Element: var pointee } } from } }
                        when pointee.Equals(parameter) && !Copied(from) && (target.Equals(held) || from.Equals(address) && tests.ContainsKey(target)):
                        var tested = tests.TryGetValue(target, out var test);
                        if (!Fresh(target) || Uses(target) != (target.Equals(held) ? 1 : 0) + (tested ? 1 : 0)) return Found();
                        if (tested) absorbed.Add(test);
                        absorbed.Add((block, i));
                        address ??= from;
                        continue;
                    case ManagedAssignment { Target.Variable: var assigned, Value: var value } when Movable(value):
                        guarded |= !Quiet(value) || Caught(assigned, block);
                        continue;
                    case ManagedCheck { Condition: ComparisonValue { Condition: Cond.Eq, Left: LocalValue value, Right: ConstantValue { Bits: 0 } }, Exception.Method.Owner.FullName: "System.NullReferenceException" } when !guarded:
                        tests[value.Variable] = (block, i);
                        continue;
                    case ManagedCheck { Condition: var condition } when Movable(condition):
                        guarded = true;
                        continue;
                    default: return Found();
                }
            var predecessors = blocks.Where(b => b.Value.Where(s => s is not null).SelectMany(ManagedValues.Edges).Any(e => e.Target == block)).Select(b => b.Key).ToArray();
            if (predecessors is not [var previous] || blocks[previous][^1] is not ManagedJump { Edge.Copies: var copies } || !copies.All(c => Movable(c.Value))) return Found();
            guarded |= !copies.All(c => Quiet(c.Value) && !Caught(c.Target.Variable, previous)) || body.Regions.Any(r => r.Try.Contains(previous) != r.Try.Contains(block));
            (block, index) = (previous, blocks[previous].Length - 1);
        }
        return Found();

        (ManagedValue, List<(ulong, int)>)? Found() => address is null ? null : (address, absorbed);
    }
}
