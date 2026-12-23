using System.Reflection;
using Cpp2CS.Facts;
using Cpp2CS.Ir;
using Cpp2CS.Machine.Flow;
using Cpp2CS.Recovery;
using Cpp2CS.Recovery.Calls;
using Cpp2CS.Recovery.Values;

namespace Cpp2CS.Tests;

/// <summary>两条路径上的值类型不同时取哪一个。</summary>
internal static class ScalarJoinChecks
{
    /// <summary>布尔与同宽的整数合并后可能是 0 和 1 以外的值，按整数看待。</summary>
    internal static void Run(Assertions check)
    {
        var f = new FoldedCallChecks.Fixture();
        var caller = f.AddMethod(f.AddType("Tests.dll", "Host", TypeAttributes.Public), "Same", MethodAttributes.Public | MethodAttributes.Static, f.Types.Boolean, 0x06000400,
            f.Param("choose", f.Types.Boolean), f.Param("flag", f.Types.Boolean), f.Param("raw", f.Byte), f.Param("other", f.Types.Boolean));
        var facts = f.BuildFacts([]);
        var method = new MethodRef(caller, [], []);
        Expr Argument(int index) => new Use(new Variable(Storage.Gpr(index), 0), 8);
        var condition = new Compare(Cond.Ne, Argument(0), Expr.C(0, 8));
        // 返回“合并后的值等于 5”。
        ManagedValue? Compared(params Block[] blocks)
        {
            var function = new MachineFunction { Entry = 0, Range = new(0, 0x100, CodeRegion.Managed, default), Blocks = [.. blocks] };
            function.Renumber();
            var signature = facts.Abi.Machine(method, out _)!;
            var environment = new MethodEnvironment(method, signature, new CallShapes(facts, facts.Abi, (_, _) => false)) { Layout = new([]) };
            var lowered = MethodDecompiler.Lower(new MethodAnalysis(method, 0, signature, function, new(), environment.Layout, ValueModel.Build(function, environment)) { Environment = environment }, f.Types, facts, _ => null, _ => null);
            return lowered.Holes.Count > 0 ? null : lowered.Body?.Blocks.SelectMany(b => b.Statements).OfType<ManagedReturn>().Single().Value;
        }
        Return Test(Expr value) => new(0x40) { Pieces = [new(0, new Ir.Convert(ConvKind.ZeroExtend, new Compare(Cond.Eq, value, Expr.C(5, 8)), 8))] };
        ManagedValue? Selected(int first, int second) => Compared(new Block(0) { End = 0x44, Statements = [Test(new Select(condition, Argument(first), Argument(second), 8))] });
        ManagedValue? Merged(int first, int second)
        {
            var (left, right, merged) = (new Variable(Storage.Gpr(8), 1), new Variable(Storage.Gpr(8), 2), new Variable(Storage.Gpr(8), 3));
            var head = new Block(0) { End = 0x10, Statements = [new Branch(0xc, condition, 0x10, 0x20)] };
            var (yes, no) = (new Block(0x10) { End = 0x20, Statements = [new Define(0x10, left, Argument(first)), new Jump(0x14, 0x30)] }, new Block(0x20) { End = 0x30, Statements = [new Define(0x20, right, Argument(second)), new Jump(0x24, 0x30)] });
            var join = new Block(0x30) { End = 0x44, Statements = [new Phi(0x30, merged, [left, right]), Test(new Use(merged, 8))] };
            MachineFunction.AddEdge(head, yes); MachineFunction.AddEdge(head, no); MachineFunction.AddEdge(yes, join); MachineFunction.AddEdge(no, join);
            return Compared(head, yes, no, join);
        }
        static bool Five(ManagedValue? value) => value is not null && ManagedValues.Walk(value).OfType<ConstantValue>().Any(c => c.Bits == 5);
        foreach (var (name, build) in new (string, Func<int, int, ManagedValue?>)[] { ("条件传送", Selected), ("合流", Merged) })
        {
            check.True(Five(build(1, 2)), $"{name}：布尔在前、字节在后时按字节比较");
            check.True(Five(build(2, 1)), $"{name}：字节在前、布尔在后时按字节比较");
            check.True(build(1, 3) is { } both && !Five(both), $"{name}：两边都是布尔时仍是布尔");
        }
    }
}
