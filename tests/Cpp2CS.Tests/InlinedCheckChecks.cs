using System.Reflection;
using Cpp2CS.Facts;
using Cpp2CS.Idioms;
using Cpp2CS.Ir;
using Cpp2CS.Machine.Flow;
using Cpp2CS.Machine.Ssa;
using Cpp2CS.Recovery;
using Cpp2CS.Recovery.Calls;
using Cpp2CS.Recovery.Shape;
using Cpp2CS.Recovery.Typing;
using Cpp2CS.Recovery.Values;

namespace Cpp2CS.Tests;

/// <summary>内联进来的类型检查、判空和共享泛型的分支被合并、打散或隔着别的东西之后，仍按它们查的是什么来认。</summary>
internal static class InlinedCheckChecks
{
    private const ulong Thrower = 0x9000, OtherThrower = 0x9100;
    private const string InvalidCast = "System.InvalidCastException", NullReference = "System.NullReferenceException";
    private static readonly Variable Object = new(Storage.Gpr(0), 0), Other = new(Storage.Gpr(1), 0), Flag = new(Storage.Gpr(2), 0);
    private static readonly Expr Some = new Compare(Cond.Ne, new Use(Flag, 64), Expr.C(0, 64));

    private static Variable T(int index, int width = 64) => new(new Storage(Bank.Temp, index, width), 1);
    private static Expr V(int index, int width = 64) => new Use(T(index), width);
    private static Expr Add(Expr root, long offset) => new Binary(BinOp.Add, root, Expr.C((ulong)offset, 64), 64);
    private static Expr Zero(Variable value) => new Compare(Cond.Eq, new Use(value, 64), Expr.C(0, 64));
    private static Call Op(ulong at, OpKind kind, object? operand, params Expr[] arguments) => new(at, CallKind.Direct, Expr.C(0, 64)) { Op = new(kind, operand), Arguments = arguments };
    private static Call Raise(ulong at, ulong helper = Thrower) => new(at, CallKind.Direct, Expr.C(helper, 64)) { DoesNotReturn = true };

    private static MachineFunction Graph(params (ulong Start, Stmt[] Statements)[] parts) => Guarded(null, parts);

    /// <summary>按各块末尾的跳转连边；protect 的前一块抛出时进入后一块。</summary>
    private static MachineFunction Guarded((ulong Block, ulong Pad)? protect, params (ulong Start, Stmt[] Statements)[] parts)
    {
        var blocks = parts.Select(p => new Block(p.Start) { End = p.Start + 0x10, Statements = [.. p.Statements] }).ToList();
        foreach (var block in blocks)
            foreach (var target in block.Statements[^1] switch { Jump j => [j.Target], Branch b => [b.Target, b.Fallthrough], _ => Array.Empty<ulong>() })
                MachineFunction.AddEdge(block, blocks.Single(b => b.Start == target));
        if (protect is var (inside, landing))
        {
            var pad = blocks.Single(b => b.Start == landing);
            pad.IsLandingPad = true;
            MachineFunction.AttachHandler(blocks.Single(b => b.Start == inside), pad);
        }
        var function = new MachineFunction { Entry = 0, Range = new(0, 0x100, CodeRegion.Managed, default), Blocks = blocks };
        function.Renumber();
        return function;
    }

    private static DefinitionRef Type(string name, bool value) => new(new TypeDef
    {
        Index = 920, Assembly = "Tests.dll", Namespace = "Tests", Name = name, Token = 0, Attributes = TypeAttributes.Public | TypeAttributes.Sealed, IsValueType = value, IsEnum = false,
    }, []);

    public static void Run(Assertions check)
    {
        var fixture = RuleCheckModel.Build(false, dispatch: true);
        var guard = ContractChecks.GuardFacts(fixture);
        var facts = new ProgramFacts(guard.Base with
        {
            Helpers = new HelperDirectory(new Dictionary<ulong, RuntimeHelper>
            {
                [Thrower] = new(Thrower, HelperKind.Throw, InvalidCast, "test", 1), [OtherThrower] = new(OtherThrower, HelperKind.Throw, NullReference, "test", 1),
            }),
        });
        Known(check, facts);
        Chains(check, facts);
        Unboxing(check, facts);
        FarThrows(check, facts);
        Handles(check, facts);
        SavedMethodInfo(check, facts);
        Splitting(check, facts, fixture);
        SplitNumber(check, facts);
        FreshObjects(check);
    }

    private static IdiomState State(ProgramFacts facts, MachineFunction function) => new(new IdiomRewriter(facts), function);
    private static Block At(MachineFunction function, ulong start) => function.Blocks.Single(b => b.Start == start);

    /// <summary>几条路径各自查过对象的类型或比较过空，合流之后它要么是空、要么是那个类型。</summary>
    private static void Known(Assertions check, ProgramFacts facts)
    {
        var (wanted, unrelated) = (Type("Wanted", false), Type("Unrelated", false));
        // 0：对象为空到 0x40；非空到 0x10 做检查；0x10 之后按无关的条件走 0x20 或直接到 0x40，两条路都到 0x40。
        string Joined(Stmt[] checks, bool bypass = false, DefinitionRef? sought = null)
        {
            var function = Graph((0, bypass ? [new Branch(0, Some, 8, 0x20)] : [new Jump(0, 8)]), (8, [new Branch(8, Zero(Object), 0x40, 0x10)]), (0x10, [.. checks, new Branch(0x1c, Some, 0x20, 0x40)]),
                (0x20, [new Jump(0x20, 0x40)]), (0x40, [Op(0x40, OpKind.NullCheck, null, new Use(Object, 64)), new Return(0x44)]));
            State(facts, function).CheckedReferenceValues();
            var join = At(function, 0x40).Statements.OfType<Call>().ToArray();
            return join is [{ Op: { Kind: OpKind.IsInst, Operand: var type }, SameObject: CastEquality.AfterCall, Defines: [var cast] }, { Arguments: [Use { Variable: var used }] }] && used == cast && Equals(type, sought ?? wanted) ? "转换" : join.Length == 1 ? "不变" : "别的";
        }
        Stmt Header(Variable of) => new Define(0x10, T(1), new Load(new Use(of, 64), 64));
        Stmt Exact(DefinitionRef type) => Op(0x14, OpKind.ThrowIf, InvalidCast, new Compare(Cond.Ne, V(1), new Symbol(SymbolKind.Class, type)));
        Stmt[] Inherited(DefinitionRef type) => [Op(0x14, OpKind.TypeCheck, type, V(1)) with { Results = [T(2).Storage], Defines = [T(2)] }, Op(0x18, OpKind.ThrowIf, InvalidCast, Zero(T(2)))];
        check.Equal("转换", Joined([Header(Object), Exact(wanted)]), "空的一侧与查过类的两条路径合流：补一次转换");
        check.Equal("转换", Joined([Header(Object), .. Inherited(wanted)]), "查的是继承关系时一样");
        check.Equal("不变", Joined([Header(Object), Exact(wanted)], bypass: true), "反例：有一条路径没有查过");
        check.Equal("不变", Joined([Header(Other), Exact(wanted)]), "反例：查的是别的对象");
        check.Equal("不变", Joined([Header(Object), .. Inherited(wanted).Take(1)]), "反例：查了但没有抛出，结果还不知道");

        // 检查在被保护的块里：抛出时还没有查完，处理块不知道结果。
        var guarded = Guarded((0x10, 0x20), (0, [new Branch(0, Zero(Object), 0x40, 0x10)]), (0x10, [new Define(0x10, T(1), new Load(new Use(Object, 64), 64)), Op(0x14, OpKind.ThrowIf, InvalidCast, new Compare(Cond.Ne, V(1), new Symbol(SymbolKind.Class, wanted))), new Jump(0x18, 0x40)]),
            (0x20, [new Jump(0x20, 0x40)]), (0x40, [Op(0x40, OpKind.NullCheck, null, new Use(Object, 64)), new Return(0x44)]));
        State(facts, guarded).CheckedReferenceValues();
        check.True(At(guarded, 0x40).Statements.OfType<Call>().Count() == 1, "反例：经处理块到达合流的那条路径上，检查可能正是抛出的那一次");
        check.Equal("转换", Joined([Header(Object), Exact(unrelated)], sought: unrelated), "查的是哪个类，补的就是哪个类");
    }

    /// <summary>抛出形式的继承检查：深度一次、那一层的类一次。后一次可以还是分支，失败的一侧抛出同一种异常。</summary>
    private static void Chains(Assertions check, ProgramFacts facts)
    {
        var (layout, wanted, unrelated) = (facts.RuntimeLayout, Type("Wanted", false), Type("Unrelated", false));
        Expr Class(DefinitionRef type) => new Symbol(SymbolKind.Class, type);
        bool Recognized(ulong thrown = Thrower, DefinitionRef? compared = null, Stmt? aside = null)
        {
            var function = Graph((0,
                [
                    new Define(0, T(1), new Load(new Use(Object, 64), 64)), new Define(1, T(2), new Ir.Convert(ConvKind.ZeroExtend, new Load(Add(V(1), layout.ClassTypeHierarchyDepth), 8), 64)),
                    new Define(2, T(3), new Ir.Convert(ConvKind.ZeroExtend, new Load(Add(Class(wanted), layout.ClassTypeHierarchyDepth), 8), 64)),
                    Op(3, OpKind.ThrowIf, InvalidCast, new Compare(Cond.Ult, V(2, 8), V(3, 8))), new Define(4, T(4), new Load(Add(V(1), layout.ClassTypeHierarchy), 64)),
                    new Define(5, T(5), new Load(Add(new Binary(BinOp.Add, V(4), new Binary(BinOp.Shl, V(3), Expr.C(3, 64), 64), 64), -8), 64)), new Branch(6, new Compare(Cond.Ne, V(5), Class(compared ?? wanted)), 0x20, 0x10),
                ]),
                (0x10, [new Return(0x10)]), (0x20, [.. aside is null ? [] : new[] { aside }, Raise(0x24, thrown)]));
            State(facts, function).CheckedTypeChains();
            var head = At(function, 0).Statements;
            return head.OfType<Call>().Any(c => c.Op is { Kind: OpKind.TypeCheck, Operand: var type } && Equals(type, wanted)) && head[^1] is Jump { Target: 0x10 } && At(function, 0).Successors.Count == 1;
        }
        check.True(Recognized(), "后一次比较是分支，失败的一侧抛出同一种异常：合成一次继承检查，分支去掉");
        check.True(!Recognized(OtherThrower), "反例：失败的一侧抛出另一种异常");
        check.True(!Recognized(compared: unrelated), "反例：两次比较的不是同一个类");
        check.True(!Recognized(aside: new Store(0x20, new Use(Other, 64), Expr.C(1, 64))), "反例：抛出之前还写了内存");

        // 深度只写进寄存器的低字节：读的也只是低字节，旧值不相干。前面另有一次认出的检查时，这一次的后一半先不动，等两半凑齐。
        Stmt[] Halves(ulong at, Variable header, int first) =>
        [
            new Define(at, T(first), new Ir.Convert(ConvKind.ZeroExtend, new Load(Add(new Use(header, 64), layout.ClassTypeHierarchyDepth), 8), 64)),
            Op(at + 1, OpKind.ThrowIf, InvalidCast, new Compare(Cond.Ult, V(first, 8), new Load(Add(Class(wanted), layout.ClassTypeHierarchyDepth), 8))), new Define(at + 2, T(first + 1), new Load(Add(new Use(header, 64), layout.ClassTypeHierarchy), 64)),
            new Define(at + 3, T(first + 2), new Load(Add(new Binary(BinOp.Add, V(first + 1), new Binary(BinOp.Shl, new Ir.Convert(ConvKind.ZeroExtend, new Load(Add(Class(wanted), layout.ClassTypeHierarchyDepth), 8), 64), Expr.C(3, 64), 64), 64), -8), 64)),
            Op(at + 4, OpKind.ThrowIf, InvalidCast, new Compare(Cond.Ne, V(first + 2), Class(wanted))),
        ];
        var twice = Graph((0, [new Define(0, T(1), new Load(new Use(Object, 64), 64)), new Define(1, T(2), new Insert(new Use(Other, 64), new Load(Add(V(1), layout.ClassTypeHierarchyDepth), 8), 0)), new Branch(2, new Compare(Cond.Ult, V(2, 8), new Load(Add(Class(wanted), layout.ClassTypeHierarchyDepth), 8)), 0x40, 0x10)]),
            (0x10, [new Define(0x10, T(3), new Load(Add(V(1), layout.ClassTypeHierarchy), 64)), new Define(0x11, T(4), new Load(Add(new Binary(BinOp.Add, V(3), new Binary(BinOp.Shl, new Ir.Convert(ConvKind.ZeroExtend, new Load(Add(Class(wanted), layout.ClassTypeHierarchyDepth), 8), 64), Expr.C(3, 64), 64), 64), -8), 64)),
                new Branch(0x12, new Compare(Cond.Ne, V(4), Class(wanted)), 0x40, 0x20)]),
            (0x20, [.. Halves(0x20, T(1), 10), new Return(0x28)]), (0x40, [new Return(0x40)]));
        var both = State(facts, twice);
        check.True(both.TypeChecks(), "分支形式的检查，深度写在寄存器的低字节里：照样认出");
        both.Cleanup();
        both.CheckedTypeChains();
        check.True(At(twice, 0x20).Statements.OfType<Call>().Any(c => c.Op?.Kind == OpKind.TypeCheck), "同一个对象查了两次，后一次的两半各自抛出：两次都认出");

        // 空对象上取 (x as T) 的成员：深度不够直接抛空引用，那一层的类不符先选出 null，再由判空抛出。
        bool Deferred(Expr needed, Stmt? between = null, Expr? otherwise = null)
        {
            var function = Graph((0,
                [
                    new Define(0, T(1), new Load(new Use(Object, 64), 64)), Op(3, OpKind.ThrowIf, NullReference, new Compare(Cond.Ult, new Load(Add(V(1), layout.ClassTypeHierarchyDepth), 8), new Load(Add(Class(wanted), layout.ClassTypeHierarchyDepth), 8))),
                    new Define(4, T(4), new Load(Add(V(1), layout.ClassTypeHierarchy), 64)), new Define(5, T(5), new Load(Add(new Binary(BinOp.Add, V(4), new Binary(BinOp.Shl, new Ir.Convert(ConvKind.ZeroExtend, new Load(Add(Class(wanted), layout.ClassTypeHierarchyDepth), 8), 64), Expr.C(3, 64), 64), 64), -8), 64)),
                    new Define(6, T(6), new Select(new Compare(Cond.Eq, V(5), Class(wanted)), new Use(Object, 64), otherwise ?? Expr.C(0, 64), 64)), .. between is null ? [] : new[] { between }, Op(7, OpKind.NullCheck, null, needed), new Return(8) { Value = V(6) },
                ]));
            State(facts, function).CheckedTypeChains();
            var statements = At(function, 0).Statements;
            return statements.OfType<Call>().Any(c => c.Op is { Kind: OpKind.TypeCheck }) && !statements.OfType<Call>().Any(c => c.Op is { Kind: OpKind.ThrowIf });
        }
        check.True(Deferred(V(6)) && Deferred(Expr.C(0, 64)), "深度不够与类不符最后都抛空引用：是一次转换加一次判空");
        check.True(!Deferred(new Use(Other, 64)), "反例：判空的是别的对象，类不符时不抛");
        check.True(!Deferred(V(6), new Store(6, new Use(Other, 64), Expr.C(1, 64))), "反例：类不符的那条路先写了内存才抛");
        check.True(!Deferred(V(6), otherwise: new Use(Other, 64)), "反例：类不符时选出的不是 null");
    }

    /// <summary>obj is T 成立的一侧拆箱：编译器去掉了重复的检查，类型由走到这里的分支给出。</summary>
    private static void Unboxing(Assertions check, ProgramFacts facts)
    {
        var number = Type("Number", true);
        TypeRef? Unboxed(bool taken = true, Stmt? between = null, bool rejoined = false, Variable? of = null)
        {
            var unbox = Op(0x24, OpKind.Unbox, null, new Use(of ?? Object, 64), Expr.C(0, 64)) with { Results = [Storage.Gpr(0)], Defines = [new(Storage.Gpr(0), 5)] };
            var function = Graph((0, [new Define(0, T(1), new Load(new Use(Object, 64), 64)), new Branch(4, new Compare(Cond.Eq, V(1), new Symbol(SymbolKind.Class, number)), taken ? 0x20u : 0x10u, taken ? 0x10u : 0x20u)]),
                (0x10, [rejoined ? new Jump(0x10, 0x20) : new Return(0x10)]), (0x20, [.. between is null ? [] : new[] { between }, unbox, new Return(0x28)]));
            State(facts, function).UnboxGuards();
            return At(function, 0x20).Statements.OfType<Call>().Single(c => c.Op?.Kind == OpKind.Unbox).Op!.Operand as TypeRef;
        }
        check.True(number.Equals(Unboxed()) && number.Equals(Unboxed(between: new Store(0x20, new Use(Other, 64), Expr.C(1, 64)))), "比较相等的一侧拆箱：类型就是比较的类；对象的类不会变，中间写过别处也一样");
        check.True(Unboxed(taken: false) is null, "反例：在不相等的一侧");
        check.True(Unboxed(rejoined: true) is null, "反例：两侧又合到一起");
        check.True(Unboxed(of: Other) is null, "反例：比较的是别的对象");

        // 刚做过的检查优先：它随拆箱一起去掉，不能只取分支给的类型而把它留下。
        var element = facts.RuntimeLayout.ClassElementClass;
        var repeated = Graph((0, [new Define(0, T(1), new Load(new Use(Object, 64), 64)), new Branch(4, new Compare(Cond.Eq, V(1), new Symbol(SymbolKind.Class, number)), 0x20, 0x10)]), (0x10, [new Return(0x10)]),
            (0x20, [Op(0x20, OpKind.ThrowIf, InvalidCast, new Compare(Cond.Ne, new Load(Add(V(1), element), 64), new Load(Add(new Symbol(SymbolKind.Class, number), element), 64))),
                Op(0x24, OpKind.Unbox, null, new Use(Object, 64), Expr.C(0, 64)), new Return(0x28)]));
        State(facts, repeated).UnboxGuards();
        check.True(At(repeated, 0x20).Statements.OfType<Call>().ToArray() is [{ Op: { Kind: OpKind.Unbox, Operand: var kept } }] && number.Equals(kept), "拆箱前刚查过一次：连同那次检查一起并进拆箱");
    }

    /// <summary>条件抛出的失败一侧，隔着只对齐栈的压栈才到抛出：仍是一次检查。</summary>
    private static void FarThrows(Assertions check, ProgramFacts facts)
    {
        var fault = facts.Helpers.Helpers.Values.First(h => h.Detail == NullReference).Address;
        bool Folded(Stmt between, bool handled = false)
        {
            var function = Guarded(handled ? (0x30, 0x40) : null, (0, [new Branch(0, Zero(Object), 0x20, 0x10)]), (0x10, [new Return(0x10)]), (0x20, [between, new Jump(0x24, 0x30)]), (0x30, [Raise(0x30, fault)]), (0x40, [new Return(0x40)]));
            State(facts, function).Checks();
            return At(function, 0).Statements.OfType<Call>().Any(c => c.Op is { Kind: OpKind.NullCheck, Operand: null } && c.Arguments is [Use { Variable: var tested }] && tested == Object);
        }
        var push = new Store(0x20, new FrameAddress(-0x48), new Use(new Variable(Storage.Gpr(9), 0), 64));
        check.True(Folded(push), "失败一侧先对齐栈再抛出：认作判空");
        check.True(!Folded(push, handled: true), "反例：抛出由本函数的处理块接住，它看得到刚压进去的内容");
        check.True(!Folded(new Store(0x20, new Use(Other, 64), Expr.C(1, 64))) && !Folded(new Define(0x20, T(1), new Load(new Use(Other, 64), 64))), "反例：抛出之前写了别处的内存，或读了可能不能读的地址");
    }

    /// <summary>T 按值传递时句柄就是地址，按引用时地址是存着句柄的那个槽：分支两侧是同一个值的两种表示。</summary>
    private static void Handles(Assertions check, ProgramFacts facts)
    {
        var generic = new GenericParameterRef("T", false, 0);
        var flag = new ClassProperty(generic, ClassPropertyKind.IsValueType, 1);
        var slot = new FrameAddress(-0x40);
        // 句柄先存进槽；值类型一侧从槽里取回，引用类型一侧直接用槽的地址，那一臂是空的。
        bool Merged(bool early = false, Stmt? written = null, Expr? address = null)
        {
            var read = new Define(early ? 4u : 0x10u, T(1), new Load(slot, 64));
            var function = Graph((0, [new Store(0, slot, new Use(Object, 64)), new Define(2, T(2), address ?? slot), .. early ? [read] : Array.Empty<Stmt>(), .. written is null ? [] : new[] { written }, new Branch(8, flag, 0x10, 0x20)]),
                (0x10, [.. early ? [] : new Stmt[] { read }, new Jump(0x14, 0x20)]), (0x20, [new Nop(0x20, "合流")]));
            var join = At(function, 0x20);
            join.Statements.AddRange([new Phi(0x20, T(3), join.Predecessors.Select(p => p.Start == 0 ? T(2) : T(1)).ToArray()), new Return(0x24) { Value = V(3) }]);
            State(facts, function).SharedValues();
            return At(function, 0).Statements[^1] is Jump;
        }
        check.True(Merged() && Merged(early: true), "一侧从槽里取回句柄，另一侧是槽的地址：分支没有托管意义");
        check.True(!Merged(early: true, written: new Store(6, slot, new Use(Other, 64))), "反例：取回之后槽又写过，两侧不是同一个句柄");
        check.True(!Merged(address: new FrameAddress(-0x50)), "反例：另一侧是别的槽的地址");

        // 按 sizeof(T) 复制，大小绕着循环搬：0 → 0x10 → 0x20 → 0x10 或 0x30。
        bool Copied(Expr other)
        {
            var size = new ClassProperty(generic, ClassPropertyKind.StackSlotSize, 32);
            var function = Graph((0, [new Define(0, T(10), new Ir.Convert(ConvKind.ZeroExtend, size, 64)), new Define(1, T(11), other), new Jump(4, 0x10)]), (0x10, [new Phi(0x10, T(12), [T(10), T(13)]), new Jump(0x14, 0x20)]),
                (0x20, [new Phi(0x20, T(13), [T(12)]), Op(0x24, OpKind.Import, "memcpy", new Use(Object, 64), new Use(Other, 64), V(12)), new Branch(0x28, Some, 0x10, 0x30)]), (0x30, [new Return(0x30) { Value = V(11) }]));
            if (other is not Const) At(function, 0x20).Statements[0] = new Phi(0x20, T(13), [T(11)]);
            SharedValuesPass.CopyOperations(State(facts, function));
            return At(function, 0x20).Statements.OfType<Call>().Single().Op!.Kind == OpKind.CopyGenericValue;
        }
        check.True(Copied(Expr.C(0, 64)), "大小的各个来源都是 sizeof(T)：是对 T 位置的复制");
        check.True(!Copied(new Load(Add(new Use(Object, 64), 0x18), 64)), "反例：有一个来源不是 sizeof(T)");
    }

    /// <summary>隐藏的 MethodInfo 存进栈上再取回：取回的就是入口值。</summary>
    private static void SavedMethodInfo(Assertions check, ProgramFacts facts)
    {
        var slot = new FrameAddress(-0x40);
        bool Recovered(Expr stored, params Stmt[] between)
        {
            var function = Graph((0, [new Store(0, slot, stored), new Call(4, CallKind.Direct, Expr.C(0x4000, 64)) { Arguments = [new FrameAddress(-0x60)], Sources = [Storage.Gpr(0)] }, .. between, new Define(8, T(1), new Load(slot, 64)), new Return(12) { Value = V(1) }]));
            var state = State(facts, function);
            state.selfMethodInfo = Flag.Storage;
            IdiomPipeline.SavedMethodInfo(state);
            return At(function, 0).Statements.OfType<Define>().Single(d => d.Target == T(1)).Value is Use { Variable: var taken } && taken == Flag;
        }
        var entry = new Use(Flag, 64);
        check.True(Recovered(entry), "中间有来历不明的调用也一样：没有人拿到过这个槽的地址");
        check.True(!Recovered(new Use(Other, 64)), "反例：存的是普通实参，它可以按 ref 传出去再改");
        check.True(!Recovered(entry, new Call(6, CallKind.Direct, Expr.C(0x4000, 64)) { Arguments = [slot], Sources = [Storage.Gpr(0)] }), "反例：槽的地址交了出去");
        check.True(!Recovered(entry, new Store(6, new FrameAddress(-0x44), Expr.C(0, 64))), "反例：槽里又写过别的");
        Stmt Cleared(long from) => Op(6, OpKind.Import, "memset", new FrameAddress(from), Expr.C(0, 64), Expr.C(0x10, 64));
        check.True(!Recovered(entry, Cleared(-0x48)) && Recovered(entry, Cleared(-0x50)), "反例：用完之后这一格归了别的局部，它从更低的地方开始，由一次调用写满；正好止于槽之前的不算");
    }

    /// <summary>几条路径各查一个类或各访问一个静态字段，共用的那次比较或访问按路径分开。</summary>
    private static void Splitting(Assertions check, ProgramFacts facts, RuleCheckModel.Fixture fixture)
    {
        var (first, second) = (new Symbol(SymbolKind.Class, Type("First", false)), new Symbol(SymbolKind.Class, Type("Second", false)));
        int Splits(Expr left, Expr right, Func<Expr, Stmt[]> use)
        {
            var function = Graph((0, [new Branch(0, Some, 0x10, 0x20)]), (0x10, [new Define(0x10, T(1), left), new Jump(0x18, 0x30)]), (0x20, [new Define(0x20, T(2), right), new Jump(0x28, 0x30)]),
                (0x30, [new Phi(0x30, T(3), [T(1), T(2)]), .. use(V(3))]), (0x40, [new Return(0x40)]), (0x50, [new Return(0x50) { Value = Expr.C(1, 64) }]));
            return PathSplitting.Run(function, f => ValueModel.Build(f, new MergedPathChecks.Arguments()), values => new TypeOracle(fixture.Types, facts, new(fixture.Callers["Store"], [], []), c => new(c, [], null), values),
                new ConservativeCallModel(facts.Abi.Convention), new SplitLabels());
        }
        Stmt[] Compared(Expr chosen) => [new Define(0x34, T(4), new Load(new Use(Object, 64), 64)), new Branch(0x38, new Compare(Cond.Ne, V(4), chosen), 0x40, 0x50)];
        Stmt[] Moved(Expr chosen) => [Op(0x34, OpKind.CopyGenericValue, fixture.Types.Int64, new FrameAddress(-0x20), chosen), new Jump(0x38, 0x40)];
        Stmt[] Written(Expr chosen) => [new Store(0x34, new Binary(BinOp.Add, new Symbol(SymbolKind.StaticFields, first.Value), chosen, 64), new Use(Object, 64)), new Jump(0x38, 0x40)];
        check.True(Splits(first, second, Compared) == 1, "拿来比较的类由合流选出：每条路径各查一个类");
        check.True(Splits(first, first, Compared) == 0 && Splits(new Use(Object, 64), new Use(Other, 64), Compared) == 0, "反例：两条路径是同一个类，或选的不是类");
        check.True(Splits(new FrameAddress(-0x40), new Load(Add(new Use(Object, 64), 0x10), 64), Moved) == 1, "运行时操作要访问的位置由合流选出：每条路径各访问一处");
        check.True(Splits(new Use(Object, 64), new Use(Object, 64), Moved) == 0, "反例：两条路径是同一处");
        check.True(Splits(Expr.C(0x10, 64), Expr.C(0x20, 64), Written) == 1, "写入的静态字段由合流的偏移选出：每条路径各写一个字段");
        check.True(Splits(Expr.C(0x10, 64), Expr.C(0x10, 64), Written) == 0 && Splits(Expr.C(0x10, 64), new Use(Other, 64), Written) == 0, "反例：偏移相同，或有一条路径的偏移不是常量");
    }

    /// <summary>取整数部分的调用（动态导入，或由登记给它的内部调用指明）拆成算式；结果可以放在归本函数用的实参回存区。</summary>
    private static void SplitNumber(Assertions check, ProgramFacts facts)
    {
        var convention = Front.X64.X64Machine.CreateWin64Convention();
        bool Replaced(long place, bool named = true)
        {
            var block = new Block(0) { Statements = [new Call(0, CallKind.Direct, Expr.C(0x7000, 64)) { Op = named ? new RuntimeOp(OpKind.Import, "modf") : null, Arguments = [new Use(new Variable(Storage.Vec(0), 0), 128), new FrameAddress(place)], Sources = [Storage.Vec(0), convention.IntegerArguments[1]],
                Results = [convention.FloatResults[0]], Defines = [new(convention.FloatResults[0], 1)] }, new Return(4)] };
            var next = 100;
            MathImportNormalizer.Run(new() { Entry = 0, Range = new(0, 8, CodeRegion.Managed, default), Blocks = [block] }, () => T(next++), convention, (8, 40));
            return !block.Statements.OfType<Call>().Any();
        }
        check.True(Replaced(-0x20) && Replaced(0x18), "整数部分写进局部或回存区：拆成算式");
        check.True(!Replaced(0x18, named: false), "反例：没有认成取整数部分的调用不动");
        check.True(!Replaced(0x24) && !Replaced(0x28), "反例：写到了回存区之外，那里是调用方的");
    }

    /// <summary>以刚分配或刚装箱的对象的虚方法建委托：对象的类是确定的，虚表槽上就是那个方法。</summary>
    private static void FreshObjects(Assertions check)
    {
        var f = new FoldedCallChecks.Fixture();
        var made = f.AddType("Tests.dll", "Comparer", TypeAttributes.Public);
        var compare = f.AddMethod(made, "Compare", MethodAttributes.Public | MethodAttributes.Virtual, f.Int32, 0x06000a01, default(MethodImplAttributes), 3, []);
        var (number, optional) = (f.AddType("Tests.dll", "Number", TypeAttributes.Public, valueType: true), f.AddType("System.dll", "Nullable", TypeAttributes.Public, valueType: true, ns: "System"));
        foreach (var (owner, token) in new[] { (number, 0x06000a03u), (optional, 0x06000a04u) }) f.AddMethod(owner, "ToString", MethodAttributes.Public | MethodAttributes.Virtual, f.Object, token, default(MethodImplAttributes), 3, []);
        var method = new MethodRef(f.AddMethod(f.AddType("Tests.dll", "Host", TypeAttributes.Public), "Caller", MethodAttributes.Public | MethodAttributes.Static, f.Void, 0x06000a02), [], []);
        var facts = f.BuildFacts([]);
        var layout = facts.RuntimeLayout;
        var taken = Add(V(1), layout.ClassVtable + 3 * layout.VirtualInvokeDataSize + layout.VirtualInvokeDataMethod);
        bool Known(OpKind kind, TypeDef? of = null)
        {
            var type = new DefinitionRef(of ?? made, []);
            var function = Graph((0, [Op(0, kind, type, new Symbol(SymbolKind.Class, type)) with { Results = [T(3).Storage], Defines = [T(3)] }, new Define(4, T(1), new Load(V(3), 64)), new Define(8, T(2), new Load(taken, 64)), new Return(12) { Value = V(2) }]));
            var values = ValueModel.Build(function, new MethodEnvironment(method, facts.Abi.Machine(method, out _)!, new CallShapes(facts, facts.Abi, (_, _) => false)));
            return values.Of(T(2)) is EntitySym { Symbol: { Kind: SymbolKind.Method, Value: MethodRef found } } && found.Method == (of ?? made).Methods[0];
        }
        check.True(Known(OpKind.NewObject) && Known(OpKind.Box, number), "刚分配或装箱的对象：虚表槽上的方法是确定的");
        check.True(!Known(OpKind.IsInst), "反例：转换得到的对象可以是派生类，槽上是哪个方法不知道");
        check.True(!Known(OpKind.Box, optional) && !Known(OpKind.Box), "反例：Nullable<T> 装箱得到的是装着 T 的箱子，槽上是 T 的方法；引用类型装箱就是原来那个对象");
    }
}
