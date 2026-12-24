using System.Reflection;
using Cpp2CS.Ir;
using Cpp2CS.Managed;
using Cpp2CS.Model;
using Cpp2CS.Recovery;
using Cpp2CS.Recovery.Inlining;

namespace Cpp2CS.Tests;

internal static partial class InlineRulesChecks
{
    /// <summary>同一个方法的两份方法体整体比较：两边各从头执行，事件与返回值在每条路径上都相同才算相符。</summary>
    private static void Agrees(Assertions check)
    {
        var e = CreateEnv();
        var owner = e.AddType(e.App, "App", "Pair", TypeAttributes.Public | TypeAttributes.Class);
        var (field, other) = (e.AddField(owner, "first", FieldAttributes.Public, e.Int32), e.AddField(owner, "second", FieldAttributes.Public, e.Int32));
        var log = e.AddMethod(owner, "Log", MethodAttributes.Public | MethodAttributes.Static, e.Void, ("x", e.Int32));
        ManagedValue Number(ulong bits) => new ConstantValue(bits, e.Int32, 32);
        foreach (var isStatic in new[] { true, false })
        {
            var method = Env.Ref(e.AddMethod(owner, isStatic ? "Pick" : "Choose", MethodAttributes.Public | (isStatic ? MethodAttributes.Static : 0), e.Int32, ("x", e.Int32), ("pair", Env.Ref(owner))));
            var pair = isStatic ? new ArgumentValue(1, Env.Ref(owner), 64) : new ArgumentValue(-1, Env.Ref(owner), 64);
            ManagedValue Read(FieldDef f) => new FieldValue(pair, Env.Ref(f), e.Int32, 32);
            ManagedStatement Log(ManagedValue value) => new ManagedCall(4, new(Env.Ref(log), null, [value], false), null);
            // if (x == 0) { Log(1); return pair.first; } return pair.second;
            ManagedBody Pick(bool swapped = false, ulong logged = 1, bool early = false, FieldDef? read = null)
            {
                var kept = Env.Local(1, e.Int32);
                ManagedBlock zero = new(0x10, [.. early ? [new ManagedAssignment(1, kept, Read(field))] : Array.Empty<ManagedStatement>(), Log(Number(logged)), new ManagedReturn(5, early ? kept : Read(read ?? field))]), rest = new(0x20, [new ManagedReturn(6, Read(other))]);
                var test = new ComparisonValue(swapped ? Cond.Ne : Cond.Eq, new ArgumentValue(0, e.Int32, 32), Number(0), e.Bool);
                return new(method, [new(0, [new ManagedBranch(0, test, new(swapped ? 0x20UL : 0x10, []), new(swapped ? 0x10UL : 0x20, []))]), zero, rest]);
            }
            var proof = new InlineProof(e.Types, method, _ => null, new InlineEvidence(e.Types, method, _ => null));
            var kind = isStatic ? "静态方法" : "实例方法";
            check.True(proof.Agrees(Pick(), Pick(swapped: true)), $"{kind}：分支写反了方向，行为相同");
            check.True(!proof.Agrees(Pick(), Pick(logged: 2)), $"反例：{kind}的一路上实参不同");
            check.True(!proof.Agrees(Pick(), Pick(read: other)), $"反例：{kind}返回别的字段");
            check.True(!proof.Agrees(Pick(), Pick(early: true)), $"反例：{kind}在调用之前就读了字段");
            ManagedBody Loop() => new(method, [new(0, [new ManagedJump(0, new(0x10, []))]), new(0x10, [Log(Number(1)), new ManagedBranch(5, new ComparisonValue(Cond.Eq, Read(field), Number(0), e.Bool), new(0x10, []), new(0x20, []))]), new(0x20, [new ManagedReturn(6, Number(0))])]);
            check.True(!proof.Agrees(Loop(), Loop()), $"{kind}有环时不比，不算相符");
        }
    }
}
