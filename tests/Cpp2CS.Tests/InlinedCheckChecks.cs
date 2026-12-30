using System.Reflection;
using Cpp2CS.Facts;
using Cpp2CS.Idioms;
using Cpp2CS.Ir;
using Cpp2CS.Machine.Flow;
using Cpp2CS.Machine.Ssa;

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
}
