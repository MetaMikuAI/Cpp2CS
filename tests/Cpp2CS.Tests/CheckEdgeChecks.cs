using Cpp2CS.Facts;
using Cpp2CS.Idioms;
using Cpp2CS.Ir;
using Cpp2CS.Machine.Flow;

namespace Cpp2CS.Tests;

/// <summary>条件抛出折叠成检查之后，落地点只属于这次检查，不连带同一块里排在前面的调用。</summary>
internal static class CheckEdgeChecks
{
    public static void Run(Assertions check, ProgramFacts facts)
    {
        var thrower = facts.Helpers.Helpers.Values.First(h => h is { Kind: HelperKind.Throw, Detail: "System.NullReferenceException" }).Address;
        foreach (var variant in new[] { "call-before", "type-check-before", "store-before", "same-handler", "unprotected" })
        {
            var (head, normal, raise, pad) = (new Block(0) { End = 0x10 }, new Block(0x10) { End = 0x14 }, new Block(0x20) { End = 0x24 }, new Block(0x30) { End = 0x34, IsLandingPad = true });
            Stmt first = variant switch
            {
                "store-before" => new Store(0, Expr.C(0x1000, 64), Expr.C(1, 64)),
                "type-check-before" => new Call(0, CallKind.Direct, Expr.C(0, 64)) { Op = new(OpKind.TypeCheck, null) },
                _ => new Call(0, CallKind.Direct, Expr.C(0x5000, 64)),
            };
            head.Statements = [first, new Branch(8, new Compare(Cond.Eq, new Read(Storage.Gpr(19), 64), Expr.C(0, 64)), 0x20, 0x10)];
            normal.Statements = [new Return(0x10)];
            raise.Statements = [new Call(0x20, CallKind.Direct, Expr.C(thrower, 64)) { DoesNotReturn = true }];
            pad.Statements = [new Return(0x30)];
            var function = new MachineFunction { Entry = 0, Range = new(0, 0x40, CodeRegion.Managed, default), Blocks = [head, normal, raise, pad] };
            MachineFunction.AddEdge(head, raise);
            MachineFunction.AddEdge(head, normal);
            if (variant != "unprotected") MachineFunction.AttachHandler(raise, pad);
            if (variant == "same-handler") MachineFunction.AttachHandler(head, pad);
            check.True(new IdiomState(new IdiomRewriter(facts), function).Checks(), $"判空折叠 {variant}");
            var owner = function.Blocks.Single(b => b.Statements.Any(s => s is Call { Op.Kind: OpKind.NullCheck }));
            check.Equal(variant != "unprotected", owner.Handler == pad, $"判空的落地点 {variant}");
            if (first is Call { Op: null }) check.Equal(variant == "same-handler", head.Handler == pad, $"前面的调用受不受保护 {variant}");
            check.Equal(variant == "call-before", owner != head, $"只在前面有调用时切开 {variant}");
            check.True(owner.NormalSuccessors.Single() == normal && (owner == head || head.Successors.SequenceEqual([owner])), $"切开后的边 {variant}");
        }
    }
}
