using Mono.Cecil.Cil;
using Cpp2CS.Ir;
using Cpp2CS.Output;

namespace Cpp2CS.Tests;

/// <summary>同宽位重解释写出与缺少 Unsafe.As 时回退 BitConverter 的检查。</summary>
internal static class ReinterpretChecks
{
    public static void Run(Assertions check) => BitReinterpretationEmission(check);

    private static void BitReinterpretationEmission(Assertions check)
    {
        var withUnsafe = RuleCheckModel.Build(includeUnsafe: true);
        var withoutUnsafe = RuleCheckModel.Build(includeUnsafe: false);
        var (from, to) = (withUnsafe.Types.Double, withUnsafe.Types.Int64);
        check.True(BitConversions.UnsafeAs(withUnsafe.Types, from, to) is not null, "目标库有 Unsafe.As 时优先选用");
        check.True(BitConversions.UnsafeAs(withoutUnsafe.Types, from, to) is null, "目标库没有 Unsafe.As 时不合成调用");
        check.True(BitConversions.Find(withoutUnsafe.Types, withoutUnsafe.Types.Double, withoutUnsafe.Types.Int64) is not null, "没有 Unsafe.As 时保留 BitConverter 回退");
        var withBody = new ManagedBody(new MethodRef(withUnsafe.Callers["Convert"], [], []), [new(0, [
            new ManagedReturn(0, new ConversionValue(ConvKind.Bitcast, new ArgumentValue(0, withUnsafe.Types.Double, 64), withUnsafe.Types.Int64, 64)),
        ])]);
        var withIl = new BodyEmitter(withUnsafe.Skeleton, withUnsafe.Types).BuildInstance(withBody).Instructions.ToList();
        check.True(withIl.Any(i => i.OpCode == OpCodes.Call && (i.Operand as Mono.Cecil.MethodReference)?.Name == "As")
            && withIl.All(i => (i.Operand as Mono.Cecil.MethodReference)?.Name != "DoubleToInt64Bits"),
            "同宽位重解释写出 Unsafe.As，不产生 BitConverter 调用");
        var withoutBody = new ManagedBody(new MethodRef(withoutUnsafe.Callers["Convert"], [], []), [new(0, [
            new ManagedReturn(0, new ConversionValue(ConvKind.Bitcast, new ArgumentValue(0, withoutUnsafe.Types.Double, 64), withoutUnsafe.Types.Int64, 64)),
        ])]);
        var withoutIl = new BodyEmitter(withoutUnsafe.Skeleton, withoutUnsafe.Types).BuildInstance(withoutBody).Instructions.ToList();
        check.True(withoutIl.Any(i => i.OpCode == OpCodes.Call && (i.Operand as Mono.Cecil.MethodReference)?.Name == "DoubleToInt64Bits")
            && withoutIl.All(i => (i.Operand as Mono.Cecil.MethodReference)?.Name != "As"),
            "目标库缺少 Unsafe.As 时回退 BitConverter 而不抛异常");
    }

}
