using System.Reflection;
using Cpp2CS.Ir;
using Cpp2CS.Model;
using Cpp2CS.Recovery.Lowering;

namespace Cpp2CS.Tests;

/// <summary>类型形参上的虚调用写成受约束调用：读取与调用之间没有写入或事件、读出的值没有别的用处时才成立；它自己会判空，原来的判空并入调用。</summary>
internal static class ConstrainedReceiverChecks
{
    public static void Run(Assertions check)
    {
        var f = RuleCheckModel.Build(false);
        var owner = MethodRef.Open(f.Callers["CallRead"]);
        // 改写只看接收者与语句，调用哪个方法无关。
        var callee = owner;
        var t = new GenericParameterRef("T", true, 0);
        var other = new GenericParameterRef("U", true, 1);
        var reference = new ArgumentValue(0, new ByRefRef(t), 64);
        var load = new IndirectValue(reference, t, 64);
        LocalValue Local(int id, TypeRef? type = null) => new(new Variable(Storage.Temp(id), 1), type ?? t, 64);
        var (value, flag, address) = (Local(1), Local(2, f.Types.Object), Local(3, new ByRefRef(t)));
        var impure = new StaticCallValue(callee, f.Types.Object, 64, false);
        ManagedCall Call(ManagedValue receiver, bool dispatched = true, params ManagedValue[] arguments) => new(9, new(callee, receiver, arguments, dispatched), null);
        ManagedAssignment Read() => new(1, value, load);
        ManagedCheck Test() => new(2, new ComparisonValue(Cond.Eq, flag, new ConstantValue(0, f.Types.Object, 64), f.Types.Boolean), callee);
        ManagedBody Body(params ManagedStatement[][] blocks) => new(owner, blocks.Select((b, i) => new ManagedBlock((ulong)i * 0x10, b)).ToArray());
        ManagedStatement To(int block, params ManagedCopy[] copies) => new ManagedJump(8, new((ulong)block * 0x10, copies));
        ManagedReturn End() => new(10, null);

        void Case(string name, bool expected, ManagedBody body)
        {
            var result = ConstrainedReceivers.Run(body, f.Types);
            var call = result.Blocks.SelectMany(b => b.Statements).OfType<ManagedCall>().Last();
            var rewritten = call.Invocation is { Virtual: true, Constraint: { } constraint, Receiver: { Type: ByRefRef } receiver } && constraint.Equals(t) && receiver.Equals(reference);
            check.Equal(expected, rewritten, "类型形参的接收者：" + name);
            check.True(expected ? !result.Blocks.SelectMany(b => b.Statements).Any(s => s is ManagedAssignment { Value: IndirectValue } a && a.Target.Equals(value)) : ReferenceEquals(result, body),
                "类型形参的接收者：" + name + (expected ? "，原来的读取一并去掉" : "，方法体不变"));
        }

        Case("直接经引用读出的 T", true, Body([Call(load), End()]));
        Case("读到局部再调用", true, Body([Read(), Call(value), End()]));
        Case("读取与调用之间只有检查和纯赋值", true, Body([Read(), new ManagedAssignment(2, flag, new ConstantValue(0, f.Types.Object, 64)), Test(), Call(value), End()]));
        Case("读取在唯一前驱里", true, Body([Read(), To(1, new ManagedCopy(flag, new ConstantValue(0, f.Types.Object, 64)))], [Call(value), End()]));
        Case("不分派的调用不改", false, Body([Call(load, dispatched: false), End()]));
        // 只读引用上的调用，编译器先复制到临时局部，方法改动的是副本。
        var marker = new TypeDef { Index = 0, Assembly = "mscorlib.dll", Namespace = "System.Runtime.CompilerServices", Name = "IsReadOnlyAttribute", Token = 0, Attributes = TypeAttributes.Public, IsValueType = false, IsEnum = false };
        var constructor = new MethodDef { Index = 0, Owner = marker, Name = ".ctor", Token = 0, Slot = -1, Attributes = MethodAttributes.Public, ImplAttributes = 0, ReturnType = new PrimitiveRef("void") };
        var source = owner.Method;
        var readOnly = new MethodDef { Index = source.Index, Owner = source.Owner, Name = source.Name, Token = source.Token, Slot = -1, Attributes = source.Attributes, ImplAttributes = 0, ReturnType = source.ReturnType };
        readOnly.Parameters = [new ParameterDef("value", new ByRefRef(t), ParameterAttributes.In, null, false) { CustomAttributes = [new CustomAttributeDef(constructor, [], [], [])] }];
        Case("只读引用上直接调用", false, Body([Call(load), End()]) with { Method = new MethodRef(readOnly, [], []) });
        Case("从只读引用读到局部再调用", false, Body([Read(), Call(value), End()]) with { Method = new MethodRef(readOnly, [], []) });
        Case("引用指向别的类型形参", false, Body([Call(new IndirectValue(new ArgumentValue(0, new ByRefRef(other), 64), t, 64)), End()]));
        Case("读到局部，引用指向别的类型形参", false, Body([new ManagedAssignment(1, value, new IndirectValue(new ArgumentValue(0, new ByRefRef(other), 64), t, 64)), Call(value), End()]));
        Case("实参求值有事件", false, Body([Call(load, true, impure), End()]));
        Case("读出的值还有别的用处", false, Body([Read(), Call(value), new ManagedReturn(10, value)]));
        Case("局部有两次赋值", false, Body([new ManagedAssignment(0, value, load), Read(), Call(value), End()]));
        Case("局部还在边上被赋值", false, Body([Read(), Call(value), To(1, new ManagedCopy(value, new ConstantValue(0, t, 64)))], [End()]));
        Case("途中写过存储", false, Body([Read(), new ManagedStore(2, load, new ConstantValue(0, t, 64)), Call(value), End()]));
        Case("途中的赋值有事件", false, Body([Read(), new ManagedAssignment(2, flag, impure), Call(value), End()]));
        Case("途中的检查有事件", false, Body([Read(), new ManagedCheck(2, new ComparisonValue(Cond.Eq, impure, new ConstantValue(0, f.Types.Object, 64), f.Types.Boolean), callee), Call(value), End()]));
        Case("途中的边上复制有事件", false, Body([Read(), To(1, new ManagedCopy(flag, impure))], [Call(value), End()]));
        Case("引用本身在局部里，途中可能改指别处", false, Body([new ManagedAssignment(1, value, new IndirectValue(address, t, 64)), new ManagedAssignment(2, address, reference), Call(value), End()]));
        Case("读取只在两个前驱之一里", false, Body(
            [new ManagedBranch(8, new ComparisonValue(Cond.Eq, flag, new ConstantValue(0, f.Types.Object, 64), f.Types.Boolean), new(0x10, []), new(0x20, []))],
            [Read(), To(2)], [Call(value), End()]));
        Case("两个前驱都跳到调用处，只有先出现的那个读过", false, Body(
            [new ManagedBranch(8, new ComparisonValue(Cond.Eq, flag, new ConstantValue(0, f.Types.Object, 64), f.Types.Boolean), new(0x10, []), new(0x20, []))],
            [Read(), To(3)], [To(3)], [Call(value), End()]));
        Case("前驱以分支结束", false, Body(
            [Read(), new ManagedBranch(8, new ComparisonValue(Cond.Eq, impure, new ConstantValue(0, f.Types.Object, 64), f.Types.Boolean), new(0x10, []), new(0x20, []))],
            [Call(value), End()], [End()]));

        // 判空并入调用：受约束调用自己判空。读出的值另存在局部里，或就是接收者自己。
        var tested = Local(4);
        var failure = new MethodRef(((DefinitionRef)f.Types.Corlib("System.NullReferenceException")).Definition.Methods.First(m => m.Name == ".ctor"), [], []);
        ManagedCheck Empty(LocalValue local, MethodRef? exception = null, Cond condition = Cond.Eq) => new(2, new ComparisonValue(condition, local, new ConstantValue(0, t, 64), f.Types.Boolean), exception ?? failure);
        ManagedAssignment Probe(ManagedValue? from = null) => new(1, tested, from ?? load);
        void Absorbs(string name, bool expected, ManagedBody body)
        {
            var statements = ConstrainedReceivers.Run(body, f.Types).Blocks.SelectMany(b => b.Statements).ToArray();
            check.True(statements.OfType<ManagedCall>().Last() is { Invocation: { Constraint: { } constraint, Receiver: { } receiver } } && constraint.Equals(t) && receiver.Equals(reference), "受约束调用的判空：" + name + "，调用照常改写");
            check.Equal(expected, !statements.OfType<ManagedCheck>().Any(c => c.Condition is ComparisonValue { Left: LocalValue { Type: GenericParameterRef } }), "受约束调用的判空：" + name);
        }
        Absorbs("另读一次来判空", true, Body([Probe(), Empty(tested), Read(), Call(value), End()]));
        Absorbs("直接读出的接收者", true, Body([Probe(), Empty(tested), Call(load), End()]));
        Absorbs("判的就是接收者", true, Body([Read(), Empty(value), Call(value), End()]));
        Absorbs("判空在唯一前驱里", true, Body([Probe(), Empty(tested), To(1)], [Read(), Call(value), End()]));
        Absorbs("途中为别的用处再读一次", true, Body([Probe(), Empty(tested), new ManagedAssignment(3, Local(6), load), Read(), Call(value), new ManagedReturn(10, Local(6))]));
        Absorbs("判空之后还有别的检查，先抛出的异常会变", false, Body([Probe(), Empty(tested), Test(), Read(), Call(value), End()]));
        var numbers = new ArrayElementValue(new ArgumentValue(0, new ArrayRef(f.Types.Object, 1), 64), new ConstantValue(0, f.Types.Int32, 32), f.Types.Object, 64);
        Absorbs("判空之后读数组元素，它自带越界检查", false, Body([Probe(), Empty(tested), new ManagedAssignment(3, flag, numbers), Read(), Call(value), End()]));
        Absorbs("实参里读数组元素", false, Body([Probe(), Empty(tested), Read(), Call(value, true, numbers), End()]));
        Absorbs("途中的边上复制里读数组元素", false, Body([Probe(), Empty(tested), To(1, new ManagedCopy(flag, numbers))], [Read(), Call(value), End()]));
        var initialized = new TypeDef { Index = 0, Assembly = "Tests.dll", Namespace = "Tests", Name = "Settings", Token = 0, Attributes = TypeAttributes.Public, IsValueType = false, IsEnum = false };
        var setting = new StaticFieldValue(new FieldRef(new FieldDef { Index = 0, Owner = initialized, Name = "Current", Attributes = FieldAttributes.Static, Type = f.Types.Object, Offset = 0 }, new DefinitionRef(initialized, [])), f.Types.Object, 64);
        Absorbs("判空之后读静态字段，会触发类初始化", false, Body([Probe(), Empty(tested), new ManagedAssignment(3, flag, setting), Read(), Call(value), End()]));
        // 静态构造函数能改写接收者所在的存储：读取不能移到会触发它的读取之后。
        var watched = new TypeDef { Index = 1, Assembly = "Tests.dll", Namespace = "Tests", Name = "Watched", Token = 0, Attributes = TypeAttributes.Public, IsValueType = false, IsEnum = false };
        watched.Methods = [new MethodDef { Index = 0, Owner = watched, Name = ".cctor", Token = 0, Slot = -1, Attributes = MethodAttributes.Static, ImplAttributes = 0, ReturnType = new PrimitiveRef("void") }];
        var trigger = new StaticFieldValue(new FieldRef(new FieldDef { Index = 1, Owner = watched, Name = "Current", Attributes = FieldAttributes.Static, Type = f.Types.Object, Offset = 0 }, new DefinitionRef(watched, [])), f.Types.Object, 64);
        Case("途中读没有静态构造函数的类型的静态字段", true, Body([Read(), new ManagedAssignment(2, flag, setting), Call(value), End()]));
        Case("途中的赋值触发类初始化", false, Body([Read(), new ManagedAssignment(2, flag, trigger), Call(value), End()]));
        Case("途中的检查触发类初始化", false, Body([Read(), new ManagedCheck(2, new ComparisonValue(Cond.Eq, trigger, new ConstantValue(0, f.Types.Object, 64), f.Types.Boolean), callee), Call(value), End()]));
        Case("途中的边上复制触发类初始化", false, Body([Read(), To(1, new ManagedCopy(flag, trigger))], [Call(value), End()]));
        Case("实参求值触发类初始化", false, Body([Read(), Call(value, true, trigger), End()]));
        // 判空移到调用处之后，处理块看到的是中间赋过的值。
        ManagedRegion Caught(params ulong[] blocks) => new(blocks, 0x20, [0x20], Local(5, f.Types.Object), ManagedRegionKind.Catch);
        var nothing = new ConstantValue(0, f.Types.Object, 64);
        foreach (var read in new[] { true, false })
        {
            ManagedStatement[] handler = [new ManagedReturn(10, read ? flag : null)];
            var tail = read ? "处理块还要读，不并入" : "处理块不读，照常并入";
            Absorbs($"途中赋值的局部，{tail}", !read, Body([Probe(), Empty(tested), new ManagedAssignment(3, flag, nothing), Read(), Call(value), End()], [End()], handler) with { Regions = [Caught(0)] });
            Absorbs($"边上赋值的局部，{tail}", !read, Body([Probe(), Empty(tested), To(1, new ManagedCopy(flag, nothing))], [Read(), Call(value), End()], handler) with { Regions = [Caught(0, 0x10)] });
        }
        Absorbs("抛出的不是空引用异常", false, Body([Probe(), Empty(tested, callee), Read(), Call(value), End()]));
        Absorbs("判的是不为空", false, Body([Probe(), Empty(tested, condition: Cond.Ne), Read(), Call(value), End()]));
        Absorbs("判的值从别处读出", false, Body([Probe(new IndirectValue(new ArgumentValue(-1, new ByRefRef(t), 64), t, 64)), Empty(tested), Read(), Call(value), End()]));
        Absorbs("判的值还有别的用处", false, Body([Probe(), Empty(tested), Read(), Call(value), new ManagedReturn(10, tested)]));
        Absorbs("判空在另一个异常区里", false, Body([Probe(), Empty(tested), To(1)], [Read(), Call(value), End()], [End()]) with
            { Regions = [new ManagedRegion([0], 0x20, [0x20], Local(5, f.Types.Object), ManagedRegionKind.Catch)] });
        Case("判过空的接收者之间还有别的检查", false, Body([Read(), Empty(value), Test(), Call(value), End()]));
    }
}
