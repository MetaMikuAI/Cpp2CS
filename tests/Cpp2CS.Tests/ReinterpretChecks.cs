using Mono.Cecil.Cil;
using Cpp2CS.Ir;
using Cpp2CS.Output;
using Cpp2CS.Pipeline;

namespace Cpp2CS.Tests;

/// <summary>同宽位重解释写出与缺少 Unsafe.As 时回退 BitConverter 的检查。</summary>
internal static class ReinterpretChecks
{
    public static void Run(Assertions check)
    {
        BitReinterpretationEmission(check);
        NativeArithmeticAndComparisonEmission(check);
    }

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

    private static void NativeArithmeticAndComparisonEmission(Assertions check)
    {
        var fixture = RuleCheckModel.Build(includeUnsafe: true);
        var types = fixture.Types;
        var caller = fixture.Callers["Convert"];
        var methodRef = new MethodRef(caller, [], []);
        var validation = new BodyValidation(types, EmissionPolicy.Checked, methodRef);

        var arg = new ArgumentValue(0, types.Double, 64);
        var int32A = new LocalValue(new Variable(Storage.Temp(1), 1), types.Int32, 32);
        var int32B = new LocalValue(new Variable(Storage.Temp(2), 1), types.Int32, 32);
        var u64A = new LocalValue(new Variable(Storage.Temp(3), 1), types.UInt64, 64);
        var u64B = new LocalValue(new Variable(Storage.Temp(4), 1), types.UInt64, 64);
        var u16A = new LocalValue(new Variable(Storage.Temp(5), 1), types.UInt16, 16);
        var u32A = new LocalValue(new Variable(Storage.Temp(6), 1), types.UInt32, 32);
        var sremOut = new LocalValue(new Variable(Storage.Temp(7), 1), types.Int32, 32);
        var uremOut = new LocalValue(new Variable(Storage.Temp(8), 1), types.UInt64, 64);
        var bswap16Out = new LocalValue(new Variable(Storage.Temp(9), 1), types.UInt16, 16);
        var bswap32Out = new LocalValue(new Variable(Storage.Temp(10), 1), types.UInt32, 32);
        var bswap64Out = new LocalValue(new Variable(Storage.Temp(11), 1), types.UInt64, 64);
        var fueqOut = new LocalValue(new Variable(Storage.Temp(12), 1), types.Boolean, 1);

        var body = new ManagedBody(methodRef, [new(0, [
            new ManagedAssignment(0, int32A, new ConstantValue(10, types.Int32, 32)),
            new ManagedAssignment(4, int32B, new ConstantValue(3, types.Int32, 32)),
            new ManagedAssignment(8, u64A, new ConstantValue(10, types.UInt64, 64)),
            new ManagedAssignment(12, u64B, new ConstantValue(3, types.UInt64, 64)),
            new ManagedAssignment(16, u16A, new ConstantValue(0x1234, types.UInt16, 16)),
            new ManagedAssignment(20, u32A, new ConstantValue(0x12345678, types.UInt32, 32)),
            new ManagedAssignment(24, sremOut, new BinaryValue(BinOp.SRem, int32A, int32B, types.Int32, 32)),
            new ManagedAssignment(28, uremOut, new BinaryValue(BinOp.URem, u64A, u64B, types.UInt64, 64)),
            new ManagedAssignment(32, bswap16Out, new UnaryValue(UnOp.Bswap, u16A, types.UInt16, 16)),
            new ManagedAssignment(36, bswap32Out, new UnaryValue(UnOp.Bswap, u32A, types.UInt32, 32)),
            new ManagedAssignment(40, bswap64Out, new UnaryValue(UnOp.Bswap, u64A, types.UInt64, 64)),
            new ManagedAssignment(44, fueqOut, new ComparisonValue(Cond.FUeq, arg, arg, types.Boolean)),
            new ManagedReturn(48, new ConversionValue(ConvKind.ZeroExtend, fueqOut, types.Int64, 64)),
        ])]);

        check.True(validation.Check(body, true) is null, "非常量 SRem/URem、16/32/64 位 Bswap 与 FUeq 全部通过体校验");
        var built = new BodyEmitter(fixture.Skeleton, types).BuildInstance(body);
        fixture.Skeleton.Method(caller).Body = built;
        var instructions = built.Instructions.ToList();
        check.True(instructions.Any(i => i.OpCode == OpCodes.Rem) && instructions.Any(i => i.OpCode == OpCodes.Rem_Un),
            "非常量 SRem/URem 写出 rem 与 rem.un 及除零/溢出保护");
        check.True(instructions.Any(i => i.OpCode == OpCodes.Clt) && instructions.Any(i => i.OpCode == OpCodes.Cgt),
            "FUeq 按 !(clt | cgt) 写出以正确处理 NaN");

        var directory = Path.Combine(Path.GetTempPath(), "cpp2cs-arith-" + Guid.NewGuid().ToString("N"));
        try
        {
            fixture.Skeleton.Write(directory);
            var images = Directory.GetFiles(directory, "*.dll").ToDictionary(f => Path.GetFileNameWithoutExtension(f)!, f => Path.GetFileName(f)!);
            var token = new PublishedCilVerifier.MethodToken(Skeleton.ImageFileName(caller.Owner.Assembly), checked((int)fixture.Skeleton.Method(caller).MetadataToken.ToUInt32()));
            var failures = PublishedCilVerifier.Check(directory, images, [token]);
            check.Equal(0, failures.Count, "非常量余数、字节交换与 FUeq 方法体通过 ILVerify");
        }
        finally
        {
            if (Directory.Exists(directory)) Directory.Delete(directory, recursive: true);
        }

        // 反例校验：8 位 SRem、8 位 Bswap、以及位宽不一致的 Bswap 均被体校验拒绝。
        var u8 = new LocalValue(new Variable(Storage.Temp(20), 1), types.Byte, 8);
        check.True(validation.Check(new ManagedBody(methodRef, [new(0, [new ManagedReturn(0, new BinaryValue(BinOp.SRem, u8, u8, types.Byte, 8))])]), true) is not null,
            "8 位 SRem 被体校验拒绝");
        check.True(validation.Check(new ManagedBody(methodRef, [new(0, [new ManagedReturn(0, new UnaryValue(UnOp.Bswap, u8, types.Byte, 8))])]), true) is not null,
            "8 位 Bswap 被体校验拒绝");
        check.True(validation.Check(new ManagedBody(methodRef, [new(0, [new ManagedReturn(0, new UnaryValue(UnOp.Bswap, u32A, types.UInt16, 16))])]), true) is not null,
            "操作数与结果不同宽的 Bswap 被体校验拒绝");
    }
}
