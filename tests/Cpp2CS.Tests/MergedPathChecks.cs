using System.Reflection;
using Cpp2CS.Contracts;
using Cpp2CS.Facts;
using Cpp2CS.Front.X64;
using Cpp2CS.Idioms;
using Cpp2CS.Ir;
using Cpp2CS.Machine.Flow;
using Cpp2CS.Machine.Ssa;
using Cpp2CS.Recovery.Calls;
using Cpp2CS.Recovery.Memory;
using Cpp2CS.Recovery.Shape;
using Cpp2CS.Recovery.Typing;
using Cpp2CS.Recovery.Values;

namespace Cpp2CS.Tests;

/// <summary>
/// 编译器把几条路径的尾部合在一起、把用完的实参槽另作他用、把实参写在动态分配出来的那一段里之后，规则仍按语义认：
/// 检查各在自己的入边上，槽号由各条路径带来，读到的是不是入口时的内容逐次判断。
/// </summary>
internal static class MergedPathChecks
{
    private static readonly Variable Object = new(Storage.Gpr(0), 0), Other = new(Storage.Gpr(1), 0), Flag = new(Storage.Gpr(2), 0);

    private static MachineFunction Graph(params (ulong Start, Stmt[] Statements)[] parts)
    {
        var blocks = parts.Select(p => new Block(p.Start) { End = p.Start + 0x10, Statements = [.. p.Statements] }).ToList();
        foreach (var block in blocks)
            foreach (var target in block.Statements[^1] switch { Jump j => [j.Target], Branch b => [b.Target, b.Fallthrough], _ => Array.Empty<ulong>() })
                MachineFunction.AddEdge(block, blocks.Single(b => b.Start == target));
        var function = new MachineFunction { Entry = 0, Range = new(0, 0x100, CodeRegion.Managed, default), Blocks = blocks };
        function.Renumber();
        return function;
    }

    private static Expr Add(Expr root, long offset) => new Binary(BinOp.Add, root, Expr.C((ulong)offset, 64), 64);
    private static Expr Word(Expr address) => new Load(address, 64);
    private static DefinitionRef Value(string name) => new(new TypeDef
    {
        Index = 910, Assembly = "Tests.dll", Namespace = "Tests", Name = name, Token = 0,
        Attributes = TypeAttributes.Public | TypeAttributes.Sealed, IsValueType = true, IsEnum = false,
    }, []);

    public static void Run(Assertions check)
    {
        var fixture = RuleCheckModel.Build(false, dispatch: true);
        var facts = ContractChecks.GuardFacts(fixture);
        UnboxChecks(check, facts);
        ChosenSlots(check, facts);
    }

    /// <summary>拆箱之前的类型检查各在自己的入边上。</summary>
    private static void UnboxChecks(Assertions check, ProgramFacts facts)
    {
        var (point, other) = (Value("Point"), Value("Other"));
        var element = facts.RuntimeLayout.ClassElementClass;
        Stmt Checked(ulong at, DefinitionRef type, Variable obj) => new Call(at, CallKind.Direct, Expr.C(0, 64))
        {
            Op = new(OpKind.ThrowIf, "System.InvalidCastException"),
            Arguments = [new Compare(Cond.Ne, Word(Add(Word(new Use(obj, 64)), element)), Word(Add(new Symbol(SymbolKind.Class, type), element)))],
        };
        (bool Changed, Call Unbox, MachineFunction Function) Merged(Stmt[] left, Stmt[] right)
        {
            var function = Graph((0, [new Branch(0, new Use(Flag, 1), 0x10, 0x20)]), (0x10, [.. left, new Jump(0x18, 0x30)]), (0x20, [.. right, new Jump(0x28, 0x30)]),
                (0x30, [new Call(0x30, CallKind.Direct, Expr.C(0, 64)) { Op = new(OpKind.Unbox, null), Arguments = [new Use(Object, 64), Expr.C(0, 64)], Results = [Storage.Gpr(0)], Defines = [new(Storage.Gpr(0), 1)] }, new Return(0x34)]));
            var state = new IdiomState(new IdiomRewriter(facts), function);
            return (state.UnboxGuards(), function.Blocks[^1].Statements.OfType<Call>().Single(), function);
        }
        bool Gone(MachineFunction function) => !function.Blocks.SelectMany(b => b.Statements).Any(s => s is Call { Op.Kind: OpKind.ThrowIf });

        var same = Merged([Checked(0x10, point, Object)], [Checked(0x20, point, Object)]);
        check.True(same.Changed && Equals(same.Unbox.Op!.Operand, point) && Gone(same.Function), "两条路径各自检查同一个类型，尾部合用一次拆箱：类型由检查给出");
        var different = Merged([Checked(0x10, point, Object)], [Checked(0x20, other, Object)]);
        check.True(different.Changed && different.Unbox is { Op.Operand: null, Arguments: [_, Use { Variable: var joined }] } && different.Function.Blocks[^1].Statements[0] is Phi phi && phi.Target == joined && Gone(different.Function),
            "两条路径检查的类型不同：类型是合流值，留给路径拆分");
        check.True(!Merged([Checked(0x10, point, Object)], []).Changed, "反例：有一条路径没有检查过");
        check.True(!Merged([Checked(0x10, point, Object)], [Checked(0x20, point, Other)]).Changed, "反例：有一条路径检查的是别的对象");
        check.True(!Merged([Checked(0x10, point, Object)], [Checked(0x20, point, Object), new Call(0x24, CallKind.Direct, Expr.C(0x4000, 64))]).Changed, "反例：检查之后还有调用，检查不能移过它");
    }

    /// <summary>接口查找的槽号起初是合流值，拆开之后补到查找与调用上。</summary>
    private static void ChosenSlots(Assertions check, ProgramFacts facts)
    {
        var iface = new DefinitionRef(new TypeDef
        {
            Index = 911, Assembly = "Tests.dll", Namespace = "Tests", Name = "IWanted", Token = 0,
            Attributes = TypeAttributes.Public | TypeAttributes.Interface | TypeAttributes.Abstract, IsValueType = false, IsEnum = false,
        }, []);
        (bool Changed, Call[] Calls) Refreshed(Expr number, int known = InterfaceLookups.ChosenSlot)
        {
            var data = new Variable(Storage.Gpr(0), 5);
            var function = Graph((0,
            [
                new Call(0, CallKind.Direct, Expr.C(0, 64)) { Op = new(OpKind.InterfaceInvokeData, ((object?)iface, known)), Arguments = [new Use(Object, 64), new Symbol(SymbolKind.Class, iface), number], Results = [Storage.Gpr(0)], Defines = [data] },
                new Call(4, CallKind.Indirect, Word(new Use(data, 64))) { Op = new(OpKind.CallInterface, ((object?)iface, known)), Arguments = [new Use(Object, 64)], Sources = [Storage.Gpr(0)] },
                new Return(8),
            ]));
            var changed = new IdiomState(new IdiomRewriter(facts), function).RefreshInterfaceOperands();
            return (changed, [.. function.Blocks[0].Statements.OfType<Call>()]);
        }
        check.True(Refreshed(Expr.C(3, 32)) is { Changed: true, Calls: var settled } && settled.All(c => c.Op!.Operand is ValueTuple<object?, int> { Item2: 3 }), "槽号定下来之后，查找与用它结果的调用都补上");
        check.True(Refreshed(new Use(Other, 32)) is { Changed: false, Calls: var open } && open.All(c => c.Op!.Operand is ValueTuple<object?, int> { Item2: InterfaceLookups.ChosenSlot }), "反例：槽号还是变量，不猜");
        check.True(!Refreshed(Expr.C(3, 32), 0).Changed, "反例：已经定下的槽号不改");

        // 槽号由合流块的 φ 带来的查找，合流块按路径分开。
        int Separated(int known)
        {
            var (first, second, picked, data) = (new Variable(Storage.Temp(1), 1), new Variable(Storage.Temp(2), 1), new Variable(Storage.Temp(3), 1), new Variable(Storage.Gpr(0), 5));
            var function = Graph((0, [new Branch(0, new Compare(Cond.Eq, new Use(Flag, 64), Expr.C(0, 64)), 0x10, 0x20)]), (0x10, [new Define(0x10, first, Expr.C(0, 64)), new Jump(0x18, 0x30)]), (0x20, [new Define(0x20, second, Expr.C(5, 64)), new Jump(0x28, 0x30)]),
                (0x30, [new Phi(0x30, picked, [first, second]), new Call(0x34, CallKind.Direct, Expr.C(0, 64)) { Op = new(OpKind.InterfaceInvokeData, ((object?)iface, known)), Arguments = [new Use(Object, 64), new Symbol(SymbolKind.Class, iface), new Use(picked, 64)], Results = [Storage.Gpr(0)], Defines = [data] },
                    new Return(0x38) { Value = new Use(data, 64) }]));
            var fixture = RuleCheckModel.Build(false);
            return PathSplitting.Run(function, f => ValueModel.Build(f, new Arguments()), values => new TypeOracle(fixture.Types, facts, new(fixture.Callers["Store"], [], []), c => new(c, [], null), values),
                new ConservativeCallModel(facts.Abi.Convention), facts.Abi.Convention.StackPointer, new PathSplitting.SplitLabels());
        }
        check.True(Separated(InterfaceLookups.ChosenSlot) == 1, "槽号待定的查找所在的合流块按路径分开");
        check.True(Separated(0) == 0, "反例：槽号已定的不为它拆分");
    }

    private sealed class Arguments : IValueEnvironment
    {
        public Sym? Entry(SymTable syms, Storage storage) => syms.Arg((int)storage.Index, 64);
        public Sym? CallResult(SymTable syms, Call call, int index, IReadOnlyList<Sym> arguments) => null;
        public Sym? MetadataRead(SymTable syms, Sym address, int width) => null;
    }
}
