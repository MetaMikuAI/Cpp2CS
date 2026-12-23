using System.Reflection;
using Cpp2CS.Facts;
using Cpp2CS.Machine.Flow;
using Cpp2CS.Ir;
using Cpp2CS.Model;
using Cpp2CS.Recovery;
using Cpp2CS.Recovery.Calls;
using Cpp2CS.Recovery.Inlining;
using Cpp2CS.Recovery.Lowering;
using Cpp2CS.Recovery.Values;

namespace Cpp2CS.Tests;

/// <summary>
/// 访问权限类的折回：调用方按原生代码写出来会碰到不可访问的成员，要认出它内联的是哪个可访问的方法。
/// 每条写法配一个“差一点就不该命中”的反例。
/// </summary>
internal static partial class InlineRulesChecks
{
    /// <summary>Core 里的类型是被内联的一方，App.Host 是调用方。</summary>
    private sealed class Lab
    {
        public readonly Env E = CreateEnv();
        public readonly TypeDef Host, Pool;
        public readonly MethodDef Look, Use;
        public readonly DefinitionRef Object;

        public Lab()
        {
            Object = Env.Ref(E.Obj);
            Host = E.AddType(E.App, "App", "Host", TypeAttributes.Public | TypeAttributes.Class);
            Pool = E.AddType(E.Core, "Core", "Pool", TypeAttributes.Public | TypeAttributes.Class);
            Look = Method(Pool, "Look", E.Void);
            Use = Method(Pool, "Use", E.Void, ("x", Object));
        }

        public TypeDef Class(string name, TypeRef? parent = null, TypeAttributes access = TypeAttributes.Public) => E.AddType(E.Core, "Core", name, access | TypeAttributes.Class, parent);
        /// <summary>字段都是 int 或引用的结构体，按声明次序各占 8 字节。</summary>
        public (TypeDef Type, FieldDef[] Fields) Struct(string name, params (string Name, TypeRef Type)[] fields) => Struct(name, FieldAttributes.Private, fields);
        public (TypeDef Type, FieldDef[] Fields) Open(string name, params (string Name, TypeRef Type)[] fields) => Struct(name, FieldAttributes.Public, fields);
        private (TypeDef Type, FieldDef[] Fields) Struct(string name, FieldAttributes access, (string Name, TypeRef Type)[] fields)
        {
            var type = E.AddType(E.Core, "Core", name, TypeAttributes.Public | TypeAttributes.Sealed | TypeAttributes.BeforeFieldInit, isValue: true);
            var defined = fields.Select(f => E.AddField(type, f.Name, access, f.Type)).ToArray();
            E.Layouts.Struct(type, Env.Ref(type), [.. defined.Select((f, i) => (f, f.Type, f.Type.Equals(E.Int32) ? 4 : 8, i * 8))]);
            return (type, defined);
        }
        public MethodDef Method(TypeDef owner, string name, TypeRef result, params (string, TypeRef)[] parameters) => E.AddMethod(owner, name, MethodAttributes.Public | MethodAttributes.Static, result, parameters);
        public MethodDef Hidden(TypeDef owner, string name, TypeRef result, params (string, TypeRef)[] parameters) => E.AddMethod(owner, name, MethodAttributes.Private | MethodAttributes.Static, result, parameters);
        public MethodDef Instance(TypeDef owner, string name, TypeRef result, params (string, TypeRef)[] parameters) => E.AddMethod(owner, name, MethodAttributes.Public, result, parameters);
        public MethodDef Caller(TypeRef result, params (string, TypeRef)[] parameters) => Method(Host, "Run" + Host.Methods.Count, result, parameters);

        public ManagedValue Int(long value) => new ConstantValue((uint)value, E.Int32, 32);
        public ManagedValue Null(TypeRef type) => new ConstantValue(0, type, 64);
        public int Width(TypeRef type) => type is DefinitionRef { Definition.IsValueType: true } d && !d.Equals(E.Int32) && !d.Equals(E.Bool) && !d.Equals(E.Types.Single) ? 0 : E.Types.ValueWidth(type);
        public ArgumentValue Arg(int index, TypeRef type) => new(index, type, Width(type));
        public LocalValue Local(int id, TypeRef type) => new(new Variable(Storage.Temp(id), 1), type, Width(type));
        public FieldValue Field(ManagedValue owner, FieldDef field, ulong pending = 0, bool write = false) =>
            new(owner, Env.Ref(field), field.Type, Width(field.Type)) { Pending = pending == 0 ? null : new PendingAccess(pending, "内存 字段对调用方不可访问", write) };
        public ManagedAssignment Let(ulong at, LocalValue target, ManagedValue value) => new(at, target, value);
        public ManagedCall Call(ulong at, MethodDef method, LocalValue? result, ManagedValue? receiver, params ManagedValue[] arguments) =>
            new(at, new ManagedInvocation(Env.Ref(method), receiver, arguments, false), result);
        public ManagedCall Secret(ulong at, MethodDef method, LocalValue? result, ManagedValue? receiver, params ManagedValue[] arguments) => Call(at, method, result, receiver, arguments) with { Pending = Denied(at) };
        public ManagedCheck NotNull(ulong at, ManagedValue value) => new(at, new ComparisonValue(Cond.Eq, value, Null(value.Type), E.Bool), Env.Ref(E.NreCtor));
        public ManagedValue Equal(ManagedValue left, ManagedValue right, Cond condition = Cond.Eq) => new ComparisonValue(condition, left, right, E.Bool);
        public static ManagedEdge To(ulong target, params (LocalValue Target, ManagedValue Value)[] copies) => new(target, copies.Select(c => new ManagedCopy(c.Target, c.Value)).ToArray());

        public TemplateResult Fold(MethodDef caller, ManagedBody body, params (MethodDef Method, ManagedBody Body)[] templates) => Fold(caller, body, templates.Select(t => (Env.Ref(t.Method), t.Body)).ToArray());
        public TemplateResult Fold(MethodDef caller, ManagedBody body, params (MethodRef Method, ManagedBody Body)[] templates)
        {
            MethodRecoveryResult? Summary(MethodRef m) => templates.FirstOrDefault(t => t.Method.Equals(m)) is { Body: { } found } ? new(m, 0x100, found, []) : null;
            var evidence = new InlineEvidence(E.Types, Env.Ref(caller), Summary, referenced: [.. templates.Select(t => t.Method)]);
            return new InlineProof(E.Types, Env.Ref(caller), Summary, evidence).Run(body, new Dictionary<Variable, PendingConstruction>(), 40);
        }
        public ManagedBody Blocks(MethodDef method, params (ulong At, ManagedStatement[] Statements)[] blocks) => new(Env.Ref(method), blocks.Select(b => new ManagedBlock(b.At, b.Statements)).ToArray());
        public ManagedBody One(MethodDef method, params ManagedStatement[] statements) => Body(Env.Ref(method), statements);
        public static ManagedCall? Found(TemplateResult result, MethodDef method) => CallTo(result, method);
        public static string Text(TemplateResult result) => string.Join(" ; ", result.Body.Blocks.SelectMany(b => b.Statements).Select(s => s.ToString()));
    }

    private static void Access(Assertions check)
    {
        Access_AnotherInstanceOfTheReceiver(check);
        Access_GetterDeclaresBaseType(check);
        Access_TypeConstructedAtStartup(check);
        Access_BoxedBaseCall(check);
        Access_NestedMergeKeepsInterface(check);
        Access_InternalCallNames(check);
    }

    /// <summary>引用类型实参共享代码：在 Slot&lt;string&gt; 上折回时不能选 Slot&lt;Item&gt; 的方法。</summary>
    private static void Access_AnotherInstanceOfTheReceiver(Assertions check)
    {
        var f = new Lab();
        var slot = f.Class("Slot`1");
        slot.GenericParameters = [new GenericParameterDef { Name = "T", Position = 0, Attributes = GenericParameterAttributes.ReferenceTypeConstraint }];
        var secret = f.Hidden(slot, "Core", f.E.Void, ("x", f.Object));
        var put = f.Instance(slot, "Put", f.E.Void);
        DefinitionRef Of(TypeRef argument) => new(slot, [argument]);
        MethodRef Put(TypeRef argument) => new(put, [argument], []);
        TypeRef text = f.E.Types.String, item = Env.Ref(f.Class("Item"));
        var caller = f.Caller(f.E.Void, ("s", Of(text)));
        ManagedCall Core(ulong at, ManagedValue x, TypeRef argument, bool pending) => new(at, new ManagedInvocation(new MethodRef(secret, [argument], []), null, [x], false), null) { Pending = pending ? Denied(at) : null };
        (MethodRef, ManagedBody) Template(TypeRef argument) => (Put(argument), Body(Put(argument), Core(1, new ArgumentValue(-1, Of(argument), 64), argument, false), new ManagedReturn(2, null)));
        MethodRef? Folded(params TypeRef[] instances) => CallTo(f.Fold(caller, f.One(caller, f.NotNull(0xf, f.Arg(0, Of(text))), Core(0x10, f.Arg(0, Of(text)), text, true), new ManagedReturn(0x11, null)), instances.Select(Template).ToArray()), put)?.Invocation.Method;
        check.True(Folded(item, text) is { } chosen && chosen.Equals(Put(text)), "访问权限：接收者是哪个泛型实例，就折回成哪个实例的方法");
        check.True(Folded(item) is null, "访问权限：只有另一个实例的方法时不折回");
    }

    /// <summary>公开属性声明返回基类，字段是不公开的派生类：读出的值按基类承接，不转换回不可访问的类型。</summary>
    private static void Access_GetterDeclaresBaseType(Assertions check)
    {
        var f = new Lab();
        var parent = f.Class("Comparer");
        var hidden = f.Class("OrdinalComparer", Env.Ref(parent), TypeAttributes.NotPublic);
        var held = f.E.AddField(parent, "ordinal", FieldAttributes.Private | FieldAttributes.Static, Env.Ref(hidden));
        var getter = f.Method(parent, "get_Ordinal", Env.Ref(parent));
        var wide = f.Method(f.Pool, "Take", f.E.Void, ("c", Env.Ref(parent)));
        var narrow = f.Method(f.Pool, "TakeOrdinal", f.E.Void, ("c", Env.Ref(hidden)));
        ManagedValue Read(bool pending) => new StaticFieldValue(Env.Ref(held), Env.Ref(hidden), 64) { Pending = pending ? new PendingAccess(0x10, "内存 静态字段对调用方不可访问", false) : null };
        ManagedAssignment? Folded(MethodDef used)
        {
            var caller = f.Caller(f.E.Void);
            var local = f.Local(1, Env.Ref(hidden));
            var result = f.Fold(caller, f.One(caller, f.Let(0x10, local, Read(true)), f.Call(0x11, used, null, null, local), new ManagedReturn(0x12, null)), (getter, f.One(getter, new ManagedReturn(1, Read(false)))));
            return result.Body.Blocks.SelectMany(b => b.Statements).OfType<ManagedAssignment>().SingleOrDefault(a => a.Value is StaticFieldValue { Accessor: not null });
        }
        check.True(Folded(wide) is { } based && based.Target.Type.Equals(Env.Ref(parent)) && based.Value.Type.Equals(Env.Ref(parent)) && based.Value is StaticFieldValue { Accessor: { } accessor } && accessor.ValueType.Equals(Env.Ref(parent)),
            "访问权限：使用处接受基类时，局部与读出的值都按属性声明的类型");
        check.True(Folded(narrow) is { } kept && kept.Target.Type.Equals(Env.Ref(hidden)), "访问权限：使用处要求派生类时保持原样");
    }

    /// <summary>启动时提前构造的类型没有初始化检查：折回它的实例方法不要求调用方有这次初始化。</summary>
    private static void Access_TypeConstructedAtStartup(Assertions check)
    {
        foreach (var eager in new[] { true, false })
        {
            var f = new Lab();
            var (turn, fields) = f.Open("Turn", ("x", f.E.Int32));
            var type = Env.Ref(turn);
            f.E.AddMethod(turn, ".cctor", MethodAttributes.Private | MethodAttributes.Static | MethodAttributes.RTSpecialName, f.E.Void);
            if (eager)
            {
                var attribute = f.E.AddType(f.E.Core, "Unity.IL2CPP.CompilerServices", "Il2CppEagerStaticClassConstructionAttribute", TypeAttributes.NotPublic | TypeAttributes.Class);
                turn.CustomAttributes = [new CustomAttributeDef(f.E.AddMethod(attribute, ".ctor", MethodAttributes.Public | MethodAttributes.RTSpecialName, f.E.Void), [], [], [])];
            }
            var secret = f.Hidden(f.Pool, "Angles", f.E.Void, ("x", f.E.Int32));
            var instance = f.Instance(turn, "Show", f.E.Void);
            var fixedOne = f.Method(turn, "Reset", f.E.Void);
            ManagedValue X(int owner) => f.Field(new ArgumentValue(owner, new ByRefRef(type), 64), fields[0]);
            var caller = f.Caller(f.E.Void, ("t", new ByRefRef(type)));
            check.Equal(eager, Lab.Found(f.Fold(caller, f.One(caller, f.Secret(0x10, secret, null, null, X(0)), new ManagedReturn(0x11, null)),
                (instance, f.One(instance, f.Call(1, secret, null, null, X(-1)), new ManagedReturn(2, null)))), instance) is not null, $"访问权限：值类型的实例方法，类型{(eager ? "在启动时构造" : "要先初始化")}");
            check.Equal(eager, Lab.Found(f.Fold(caller, f.One(caller, f.Secret(0x10, secret, null, null, f.Int(3)), new ManagedReturn(0x11, null)),
                (fixedOne, f.One(fixedOne, f.Call(1, secret, null, null, f.Int(3)), new ManagedReturn(2, null)))), fixedOne) is not null, $"访问权限：静态方法，类型{(eager ? "在启动时构造" : "要先初始化")}");
            check.Equal(!eager, ClassInitialization.TriggersOnStaticField(turn), "访问权限：启动时构造的类型，读静态字段不触发初始化");
        }
    }

    /// <summary>值类型里的 base.M()：装箱值直接作接收者；它还有别的用处、或是分派调用时不动。</summary>
    private static void Access_BoxedBaseCall(Assertions check)
    {
        var f = new Lab();
        var (pair, _) = f.Struct("Pair", ("x", f.E.Int32));
        var hash = f.E.AddSlotted(f.E.Val, "GetHashCode", MethodAttributes.Public | MethodAttributes.Virtual, 2, f.E.Int32);
        var caller = f.Instance(pair, "GetHashCode", f.E.Int32);
        var (boxed, result) = (f.Local(1, f.Object), f.Local(2, f.E.Int32));
        ManagedBody Written(bool dispatched, bool again) => BoxedReceivers.Run(f.One(caller, f.Let(1, boxed, new BoxValue(new IndirectValue(new ArgumentValue(-1, new ByRefRef(Env.Ref(pair)), 64), Env.Ref(pair), 0), Env.Ref(pair), f.Object)),
            f.Call(2, hash, result, boxed) with { Invocation = new ManagedInvocation(Env.Ref(hash), boxed, [], dispatched) }, again ? f.Call(3, f.Use, null, null, boxed) : f.Call(3, f.Look, null, null), new ManagedReturn(4, result)));
        bool Direct(ManagedBody body) => body.Blocks[0].Statements[0] is ManagedCall { Invocation.Receiver: BoxValue };
        check.True(Direct(Written(false, false)), "访问权限：base 调用的接收者就是刚装箱的值");
        check.True(!Direct(Written(true, false)), "访问权限：分派调用不改");
        check.True(!Direct(Written(false, true)), "访问权限：装箱结果还有别的用处时不改");
    }

    private static MethodRecoveryResult Lowered(FoldedCallChecks.Fixture f, MethodDef caller, ProgramFacts facts, params Block[] blocks)
    {
        var method = new MethodRef(caller, [], []);
        var function = new MachineFunction { Entry = 0, Range = new(0, 0x100, CodeRegion.Managed, default), Blocks = [.. blocks] };
        function.Renumber();
        var signature = facts.Abi.Machine(method, out _)!;
        var environment = new MethodEnvironment(method, signature, new CallShapes(facts, facts.Abi, (_, _) => false)) { Layout = new([]) };
        return MethodDecompiler.Lower(new MethodAnalysis(method, 0, signature, function, new(), environment.Layout, ValueModel.Build(function, environment)) { Environment = environment }, f.Types, facts, _ => null, _ => null);
    }

    /// <summary>三个类只有公共接口，分两次汇合：第一次汇合的下界落到 object，合起来仍是这个接口。</summary>
    private static void Access_NestedMergeKeepsInterface(Assertions check)
    {
        foreach (var (name, missing) in new[] { ("三个来源都实现接口", -1), ("里层的一个来源没有实现", 1), ("外层的来源没有实现", 2) })
        {
            var f = new FoldedCallChecks.Fixture();
            var signer = new DefinitionRef(f.AddType("Tests.dll", "ISigner", TypeAttributes.Public | TypeAttributes.Interface | TypeAttributes.Abstract), []);
            var classes = Enumerable.Range(0, 3).Select(i =>
            {
                var type = f.AddType("Tests.dll", "Signer" + i, TypeAttributes.Public);
                if (i != missing) type.Interfaces = [signer];
                return new DefinitionRef(type, []);
            }).ToArray();
            var host = f.AddType("Tests.dll", "Host", TypeAttributes.Public);
            var take = f.AddMethod(host, "Take", MethodAttributes.Public | MethodAttributes.Static, f.Void, 0x06000400, f.Param("s", signer));
            var caller = f.AddMethod(host, "Run", MethodAttributes.Public | MethodAttributes.Static, f.Void, 0x06000401,
                [f.Param("one", f.Types.Boolean), f.Param("two", f.Types.Boolean), .. classes.Select((c, i) => f.Param("s" + i, c))]);
            const ulong entry = 0x4000;
            var facts = f.BuildFacts(new Dictionary<ulong, MethodRef[]> { [entry] = [new(take, [], [])] });
            Expr Argument(int index, int width) => new Use(new Variable(Storage.Gpr(index), 0), width);
            Variable Value(int version) => new(Storage.Gpr(8), version);
            Block Arm(ulong at, int version, int source, ulong next) => new(at) { End = at + 8, Statements = [new Define(at, Value(version), Argument(source, 64)), new Jump(at + 4, next)] };
            var head = new Block(0) { End = 0x8, Statements = [new Branch(4, new Compare(Cond.Ne, Argument(0, 8), Expr.C(0, 8)), 0x8, 0x30)] };
            var inner = new Block(0x8) { End = 0x10, Statements = [new Branch(0xc, new Compare(Cond.Ne, Argument(1, 8), Expr.C(0, 8)), 0x10, 0x18)] };
            var (first, second, third) = (Arm(0x10, 1, 2, 0x20), Arm(0x18, 2, 3, 0x20), Arm(0x30, 4, 4, 0x40));
            var nested = new Block(0x20) { End = 0x28, Statements = [new Phi(0x20, Value(3), [Value(1), Value(2)]), new Jump(0x24, 0x40)] };
            var outer = new Block(0x40) { End = 0x50, Statements = [new Phi(0x40, Value(5), [Value(3), Value(4)]), new Call(0x44, CallKind.Direct, Expr.C(entry, 64)) { Sources = [Storage.Gpr(0)], Arguments = [new Use(Value(5), 64)] }, new Return(0x48)] };
            foreach (var (from, to) in new[] { (head, inner), (head, third), (inner, first), (inner, second), (first, nested), (second, nested), (nested, outer), (third, outer) }) MachineFunction.AddEdge(from, to);
            var passed = Lowered(f, caller, facts, head, inner, first, second, nested, third, outer).Body?.Blocks.SelectMany(b => b.Statements).OfType<ManagedCall>().SingleOrDefault(c => c.Invocation.Method.Method == take)?.Invocation.Arguments[0];
            check.Equal(missing < 0, passed?.Type.Equals(signer) == true, $"访问权限：两层汇合的类型，{name}");
        }
    }

    /// <summary>几个内部调用登记了同一份实现：写调用方访问得到的那个。</summary>
    private static void Access_InternalCallNames(Assertions check)
    {
        foreach (var (name, access, expected) in new[] { ("有一个可访问", MethodAttributes.Public, true), ("都不可访问", MethodAttributes.Private, false) })
        {
            var f = new FoldedCallChecks.Fixture();
            var owner = f.AddType("Core.dll", "Numbers", TypeAttributes.Public);
            MethodDef Internal(string label, MethodAttributes attributes, uint token) => f.AddMethod(owner, label, attributes | MethodAttributes.Static, f.Int32, token, MethodImplAttributes.InternalCall, f.Param("x", f.Int32));
            MethodDef[] shared = [Internal("Hidden", MethodAttributes.Private, 0x06000400), Internal("Shown", access, 0x06000401)];
            var caller = f.AddMethod(f.AddType("Tests.dll", "Host", TypeAttributes.Public), "Run", MethodAttributes.Public | MethodAttributes.Static, f.Int32, 0x06000402, f.Param("x", f.Int32));
            const ulong entry = 0x4000;
            var facts = f.BuildFacts([], internalCalls: new InternalCallImplementations(new Dictionary<ulong, MethodDef[]> { [entry] = shared }, new HashSet<ulong> { entry }));
            var result = new Variable(Storage.Gpr(0), 1);
            var lowered = Lowered(f, caller, facts, new Block(0) { End = 0x10, Statements = [
                new Call(4, CallKind.Direct, Expr.C(entry, 64)) { Sources = [Storage.Gpr(0)], Arguments = [new Use(new Variable(Storage.Gpr(0), 0), 32)], Results = [Storage.Gpr(0)], Defines = [result] },
                new Return(8) { Pieces = [new(0, new Use(result, 32))] }] });
            var called = lowered.Body?.Blocks.SelectMany(b => b.Statements).OfType<ManagedCall>().Where(c => c.Pending is null).Select(c => c.Invocation.Method.Method).ToArray() ?? [];
            check.Equal(expected, called is [var only] && only == shared[1], $"访问权限：同一实现的几个内部调用，{name}");
        }
    }

    private static ManagedCall Inlined(ManagedCall call) => call with { Inlined = true };

    /// <summary>集合的 MoveNext：越界时清标志返回假，否则前进一格、置标志返回真。</summary>
    private sealed class WalkerFixture
    {
        public readonly Lab F = new();
        public readonly DefinitionRef Type;
        public readonly FieldDef Index, Count, Valid;
        public readonly MethodDef Next;
        public readonly ManagedBody Template;
        /// <param name="lying">走完时也返回 true：返回值不再等于写过的标志。</param>
        public WalkerFixture(bool lying = false)
        {
            var walker = F.Class("Walker");
            Type = Env.Ref(walker);
            (Index, Count, Valid) = (F.E.AddField(walker, "index", FieldAttributes.Private, F.E.Int32), F.E.AddField(walker, "count", FieldAttributes.Private, F.E.Int32), F.E.AddField(walker, "valid", FieldAttributes.Private, F.E.Bool));
            Next = F.Instance(walker, "MoveNext", F.E.Bool);
            var self = new ArgumentValue(-1, Type, 64);
            var (i, n) = (F.Local(5, F.E.Int32), F.Local(6, F.E.Int32));
            Template = F.Blocks(Next,
                (1, [F.Let(1, n, F.Field(self, Count)), F.Let(2, i, F.Field(self, Index)), new ManagedBranch(3, F.Equal(i, n, Cond.Slt), Lab.To(8), Lab.To(4))]),
                (4, [new ManagedStore(4, F.Field(self, Valid), Flag(0)), new ManagedReturn(5, Flag(lying ? 1ul : 0ul))]),
                (8, [new ManagedStore(8, F.Field(self, Index), More(i)), new ManagedStore(9, F.Field(self, Valid), Flag(1)), new ManagedReturn(10, Flag(1))]));
        }
        public ManagedValue Flag(ulong bit) => new ConstantValue(bit, F.E.Bool, 8);
        public ManagedValue More(ManagedValue value) => new BinaryValue(BinOp.Add, value, F.Int(1), F.E.Int32, 32);
        /// <summary>while (w.MoveNext()) Look(); 其中 MoveNext 已经内联；folded 时退出的一边先折回成了一次单独的调用。</summary>
        public (MethodDef Method, ManagedBody Body) Loop(bool folded, int step = 1)
        {
            var caller = F.Caller(F.E.Void, ("w", Type));
            var w = F.Arg(0, Type);
            var (i, n) = (F.Local(1, F.E.Int32), F.Local(2, F.E.Int32));
            ManagedStatement leave = folded ? Inlined(F.Call(0x40, Next, F.Local(3, F.E.Bool), w) with { Invocation = new ManagedInvocation(Env.Ref(Next), w, [], true) })
                : new ManagedStore(0x40, F.Field(w, Valid, 0x40, true), Flag(0));
            return (caller, F.Blocks(caller,
                (0x10, [new ManagedJump(0x10, Lab.To(0x20))]),
                (0x20, [F.Let(0x20, n, F.Field(w, Count, 0x20)), F.Let(0x21, i, F.Field(w, Index, 0x21)), new ManagedBranch(0x22, F.Equal(i, n, Cond.Sge), Lab.To(0x40), Lab.To(0x30))]),
                (0x30, [new ManagedStore(0x30, F.Field(w, Index, 0x30, true), new BinaryValue(BinOp.Add, i, F.Int(step), F.E.Int32, 32)), new ManagedStore(0x31, F.Field(w, Valid, 0x31, true), Flag(1)), F.Call(0x32, F.Look, null, null), new ManagedJump(0x33, Lab.To(0x20))]),
                (0x40, [leave, new ManagedReturn(0x41, null)])));
        }
    }

}
