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
        NativePointerStackConversionEmission(check);
        SubWordArrayElementEmission(check);
        ByRefArithmeticAndRuntimeHandleEmission(check);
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

        // Unsafe 是核心库内部的：调用方引用不到，改用公开的 BitConverter，读、写、换值三处一样。
        var hidden = RuleCheckModel.Build(includeUnsafe: true, hiddenUnsafe: true);
        var caller = hidden.Callers["Convert"];
        var (real, whole) = (hidden.Types.Double, hidden.Types.Int64);
        var (value, place) = (new LocalValue(new Variable(Storage.Temp(1), 1), real, 64), new LocalValue(new Variable(Storage.Temp(2), 1), new ByRefRef(real), 64));
        string[] Calls(params ManagedStatement[] statements) => [.. new BodyEmitter(hidden.Skeleton, hidden.Types).BuildInstance(new ManagedBody(new MethodRef(caller, [], []), [new(0, statements)]))
            .Instructions.Where(i => i.OpCode == OpCodes.Call).Select(i => ((Mono.Cecil.MethodReference)i.Operand).Name)];
        ManagedStatement[] prepared = [new ManagedAssignment(0, value, new ArgumentValue(0, real, 64)), new ManagedAssignment(1, place, new AddressValue(value))];
        check.True(Calls([.. prepared, new ManagedReturn(2, new ConversionValue(ConvKind.Bitcast, value, whole, 64))]) is ["DoubleToInt64Bits"], "引用不到 Unsafe.As：换值的类型用 BitConverter");
        check.True(Calls([.. prepared, new ManagedReturn(2, new IndirectValue(place, whole, 64))]) is ["DoubleToInt64Bits"], "引用不到 Unsafe.As：按别的类型读用 BitConverter");
        check.True(Calls([.. prepared, new ManagedStore(2, new IndirectValue(place, whole, 64), new ConstantValue(7, whole, 64)), new ManagedReturn(3, new ConstantValue(0, whole, 64))]) is ["Int64BitsToDouble"], "引用不到 Unsafe.As：按别的类型写，换的是值");
        check.True(BitConversions.Choose(hidden.Types, ((DefinitionRef)hidden.Types.Object).Definition, real, whole) is ({ Method.Name: "As" }, true), "反例：核心库自己引用得到，照旧用 Unsafe.As");
        check.True(BitConversions.Choose(hidden.Types, caller.Owner, hidden.Types.Boolean, real) is ({ Method.Name: "As" }, true), "反例：没有对应的 BitConverter，照原样写");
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
        var mulHighS32 = new LocalValue(new Variable(Storage.Temp(13), 1), types.Int32, 32);
        var mulHighU64 = new LocalValue(new Variable(Storage.Temp(14), 1), types.UInt64, 64);
        var mulHighS64 = new LocalValue(new Variable(Storage.Temp(15), 1), types.Int64, 64);
        var i64A = new LocalValue(new Variable(Storage.Temp(16), 1), types.Int64, 64);
        var i64B = new LocalValue(new Variable(Storage.Temp(17), 1), types.Int64, 64);

        var body = new ManagedBody(methodRef, [new(0, [
            new ManagedAssignment(0, int32A, new ConstantValue(10, types.Int32, 32)),
            new ManagedAssignment(4, int32B, new ConstantValue(3, types.Int32, 32)),
            new ManagedAssignment(8, u64A, new ConstantValue(10, types.UInt64, 64)),
            new ManagedAssignment(12, u64B, new ConstantValue(3, types.UInt64, 64)),
            new ManagedAssignment(14, i64A, new ConstantValue(unchecked((ulong)-10L), types.Int64, 64)),
            new ManagedAssignment(15, i64B, new ConstantValue(3, types.Int64, 64)),
            new ManagedAssignment(16, u16A, new ConstantValue(0x1234, types.UInt16, 16)),
            new ManagedAssignment(20, u32A, new ConstantValue(0x12345678, types.UInt32, 32)),
            new ManagedAssignment(24, sremOut, new BinaryValue(BinOp.SRem, int32A, int32B, types.Int32, 32)),
            new ManagedAssignment(28, uremOut, new BinaryValue(BinOp.URem, u64A, u64B, types.UInt64, 64)),
            new ManagedAssignment(32, bswap16Out, new UnaryValue(UnOp.Bswap, u16A, types.UInt16, 16)),
            new ManagedAssignment(36, bswap32Out, new UnaryValue(UnOp.Bswap, u32A, types.UInt32, 32)),
            new ManagedAssignment(40, bswap64Out, new UnaryValue(UnOp.Bswap, u64A, types.UInt64, 64)),
            new ManagedAssignment(41, mulHighS32, new BinaryValue(BinOp.MulHighS, int32A, int32B, types.Int32, 32)),
            new ManagedAssignment(42, mulHighU64, new BinaryValue(BinOp.MulHighU, u64A, u64B, types.UInt64, 64)),
            new ManagedAssignment(43, mulHighS64, new BinaryValue(BinOp.MulHighS, i64A, i64B, types.Int64, 64)),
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
        check.True(validation.Check(new ManagedBody(methodRef, [new(0, [new ManagedReturn(0, new BinaryValue(BinOp.MulHighS, u16A, u16A, types.UInt16, 16))])]), true) is not null,
            "反例：16 位 MulHighS 被体校验拒绝");
    }

    private static void NativePointerStackConversionEmission(Assertions check)
    {
        var fixture = RuleCheckModel.Build(includeUnsafe: true);
        var types = fixture.Types;
        var caller = fixture.Callers["Convert"];
        var methodRef = new MethodRef(caller, [], []);
        var intPtr = types.Corlib("System.IntPtr");
        var int64Local = new LocalValue(new Variable(Storage.Temp(30), 1), types.Int64, 64);
        var ptrLocal = new LocalValue(new Variable(Storage.Temp(31), 1), intPtr, 64);
        var body = new ManagedBody(methodRef, [new(0, [
            new ManagedAssignment(0, int64Local, new ConstantValue(42, types.Int64, 64)),
            new ManagedAssignment(4, ptrLocal, int64Local),
            new ManagedAssignment(8, int64Local, ptrLocal),
            new ManagedAssignment(12, ptrLocal, new ConversionValue(ConvKind.SignExtend, new ConstantValue(1, types.Int32, 32), intPtr, 64)),
            new ManagedReturn(16, new BinaryValue(BinOp.Add, int64Local, new ConstantValue(0, types.Int64, 64), types.Int64, 64)),
        ])]);
        var built = new BodyEmitter(fixture.Skeleton, types).BuildInstance(body);
        check.True(CilStackTypes.Check(fixture.Skeleton.Method(caller), built) is null,
            "native int 与 int64 间赋值与扩展通过求值栈类型校验");
        var ops = built.Instructions.Select(i => i.OpCode).ToList();
        check.True(ops.Contains(OpCodes.Conv_I) && ops.Contains(OpCodes.Conv_I8),
            "native int 与 int64 转换写出 conv.i 与 conv.i8");

        fixture.Skeleton.Method(caller).Body = built;
        var directory = Path.Combine(Path.GetTempPath(), "cpp2cs-nint-" + Guid.NewGuid().ToString("N"));
        try
        {
            fixture.Skeleton.Write(directory);
            var images = Directory.GetFiles(directory, "*.dll").ToDictionary(f => Path.GetFileNameWithoutExtension(f)!, f => Path.GetFileName(f)!);
            var token = new PublishedCilVerifier.MethodToken(Skeleton.ImageFileName(caller.Owner.Assembly), checked((int)fixture.Skeleton.Method(caller).MetadataToken.ToUInt32()));
            var failures = PublishedCilVerifier.Check(directory, images, [token]);
            check.Equal(0, failures.Count, "native int 与 int64 转换方法体通过 ILVerify");
        }
        finally
        {
            if (Directory.Exists(directory)) Directory.Delete(directory, recursive: true);
        }

        // 反例校验：缺少 conv.i 直接把 int64 存入 native int 局部时求值栈校验拒绝。
        var bad = new Mono.Cecil.Cil.MethodBody(fixture.Skeleton.Method(caller));
        var badPtr = new VariableDefinition(built.Variables[1].VariableType);
        bad.Variables.Add(badPtr);
        var il = bad.GetILProcessor();
        il.Emit(OpCodes.Ldc_I8, 42L);
        il.Emit(OpCodes.Stloc, badPtr);
        il.Emit(OpCodes.Ldc_I8, 0L);
        il.Emit(OpCodes.Ret);
        check.True(CilStackTypes.Check(fixture.Skeleton.Method(caller), bad) is not null,
            "未转换的 int64 存入 native int 被求值栈类型校验拒绝");
    }

    private static void SubWordArrayElementEmission(Assertions check)
    {
        var fixture = RuleCheckModel.Build(includeUnsafe: true);
        var types = fixture.Types;
        var caller = fixture.Callers["Convert"];
        var methodRef = new MethodRef(caller, [], []);
        var zero = new ConstantValue(0, types.Int32, 32);
        var charArr = new LocalValue(new Variable(Storage.Temp(40), 1), new ArrayRef(types.Char, 1), 64);
        var boolArr = new LocalValue(new Variable(Storage.Temp(41), 1), new ArrayRef(types.Boolean, 1), 64);
        var shortArr = new LocalValue(new Variable(Storage.Temp(42), 1), new ArrayRef(types.Int16, 1), 64);
        var charVal = new LocalValue(new Variable(Storage.Temp(43), 1), types.Char, 16);
        var boolVal = new LocalValue(new Variable(Storage.Temp(44), 1), types.Boolean, 8);
        var shortVal = new LocalValue(new Variable(Storage.Temp(45), 1), types.Int16, 16);
        var body = new ManagedBody(methodRef, [new(0, [
            new ManagedAssignment(0, charArr, new NewArrayValue(new ArrayRef(types.Char, 1), new ConstantValue(1, types.Int32, 32))),
            new ManagedAssignment(4, boolArr, new NewArrayValue(new ArrayRef(types.Boolean, 1), new ConstantValue(1, types.Int32, 32))),
            new ManagedAssignment(8, shortArr, new NewArrayValue(new ArrayRef(types.Int16, 1), new ConstantValue(1, types.Int32, 32))),
            new ManagedStore(12, new ArrayElementValue(charArr, zero, types.Char, 16), new ConstantValue(',', types.Char, 16)),
            new ManagedStore(16, new ArrayElementValue(boolArr, zero, types.Boolean, 8), new ConstantValue(1, types.Boolean, 8)),
            new ManagedStore(20, new ArrayElementValue(shortArr, zero, types.Int16, 16), new ConstantValue(7, types.Int16, 16)),
            new ManagedAssignment(24, charVal, new ArrayElementValue(charArr, zero, types.Char, 16)),
            new ManagedAssignment(28, boolVal, new ArrayElementValue(boolArr, zero, types.Boolean, 8)),
            new ManagedAssignment(32, shortVal, new ArrayElementValue(shortArr, zero, types.Int16, 16)),
            new ManagedReturn(36, new ConversionValue(ConvKind.ZeroExtend, charVal, types.Int64, 64)),
        ])]);

        var built = new BodyEmitter(fixture.Skeleton, types).BuildInstance(body);
        var ops = built.Instructions.Select(i => i.OpCode).ToList();
        check.True(ops.Contains(OpCodes.Stelem_I2) && ops.Contains(OpCodes.Stelem_I1)
            && ops.Contains(OpCodes.Ldelem_U2) && ops.Contains(OpCodes.Ldelem_U1) && ops.Contains(OpCodes.Ldelem_I2),
            "窄整型基元数组元素读写写出专用 stelem/ldelem 指令");

        fixture.Skeleton.Method(caller).Body = built;
        var directory = Path.Combine(Path.GetTempPath(), "cpp2cs-subelem-" + Guid.NewGuid().ToString("N"));
        try
        {
            fixture.Skeleton.Write(directory);
            var images = Directory.GetFiles(directory, "*.dll").ToDictionary(f => Path.GetFileNameWithoutExtension(f)!, f => Path.GetFileName(f)!);
            var token = new PublishedCilVerifier.MethodToken(Skeleton.ImageFileName(caller.Owner.Assembly), checked((int)fixture.Skeleton.Method(caller).MetadataToken.ToUInt32()));
            var failures = PublishedCilVerifier.Check(directory, images, [token]);
            check.Equal(0, failures.Count, "窄整型基元数组读写通过 ILVerify");

            // 反例：直接在核心库中写出 stelem.any System.Char 时 ILVerify 报错。
            var bad = new Mono.Cecil.Cil.MethodBody(fixture.Skeleton.Method(caller));
            var arr = new VariableDefinition(built.Variables[0].VariableType);
            bad.Variables.Add(arr);
            var il = bad.GetILProcessor();
            il.Emit(OpCodes.Ldc_I4_1);
            il.Emit(OpCodes.Newarr, built.Instructions.First(i => i.OpCode == OpCodes.Newarr).Operand as Mono.Cecil.TypeReference);
            il.Emit(OpCodes.Stloc, arr);
            il.Emit(OpCodes.Ldloc, arr);
            il.Emit(OpCodes.Ldc_I4_0);
            il.Emit(OpCodes.Ldc_I4, 44);
            il.Emit(OpCodes.Stelem_Any, fixture.Skeleton.Reference(fixture.Skeleton.Method(caller).Module, types.Char, null, null));
            il.Emit(OpCodes.Ldc_I8, 0L);
            il.Emit(OpCodes.Ret);
            fixture.Skeleton.Method(caller).Body = bad;
            fixture.Skeleton.Write(directory);
            var badFailures = PublishedCilVerifier.Check(directory, images, [token]);
            check.True(badFailures.Count > 0, "核心库直接使用 stelem.any System.Char 被 ILVerify 拒绝");
        }
        finally
        {
            if (Directory.Exists(directory)) Directory.Delete(directory, recursive: true);
        }
    }

    private static void ByRefArithmeticAndRuntimeHandleEmission(Assertions check)
    {
        var fixture = RuleCheckModel.Build(includeUnsafe: true);
        var types = fixture.Types;
        var intPtr = types.Corlib("System.IntPtr");
        var rthDef = ((DefinitionRef)types.RuntimeTypeHandle).Definition;
        var skeleton = fixture.Skeleton;
        if (!rthDef.Methods.Any(m => m.Name == "get_Value"))
        {
            var getter = new MethodDef
            {
                Index = fixture.Model.Methods.Count,
                Owner = rthDef,
                Name = "get_Value",
                Token = 0,
                Attributes = System.Reflection.MethodAttributes.Public,
                ImplAttributes = 0,
                Slot = -1,
                ReturnType = intPtr,
                Parameters = [],
            };
            rthDef.Methods = [.. rthDef.Methods, getter];
            var extendedModel = new ProgramModel
            {
                Image = fixture.Model.Image,
                MetadataVersion = fixture.Model.MetadataVersion,
                Assemblies = fixture.Model.Assemblies,
                Types = fixture.Model.Types,
                Methods = [.. fixture.Model.Methods, getter],
                Fields = fixture.Model.Fields,
                RuntimeTypes = fixture.Model.RuntimeTypes,
                MethodSpecs = fixture.Model.MethodSpecs,
                FieldRefs = fixture.Model.FieldRefs,
                StringLiterals = fixture.Model.StringLiterals,
                Code = fixture.Model.Code,
            };
            skeleton = new Skeleton(extendedModel);
            var cecilGetter = skeleton.Method(getter);
            var gil = cecilGetter.Body.GetILProcessor();
            gil.Emit(OpCodes.Ldc_I4_0);
            gil.Emit(OpCodes.Conv_I);
            gil.Emit(OpCodes.Ret);
        }

        var caller = fixture.Callers["Convert"];
        var methodRef = new MethodRef(caller, [], []);
        var byRefByte = new ByRefRef(types.Byte);
        var byteVal = new LocalValue(new Variable(Storage.Temp(50), 1), types.Byte, 8);
        var refLocal = new LocalValue(new Variable(Storage.Temp(51), 1), byRefByte, 64);
        var ptrLocal = new LocalValue(new Variable(Storage.Temp(52), 1), intPtr, 64);
        var cmpLocal = new LocalValue(new Variable(Storage.Temp(53), 1), types.Boolean, 1);

        var body = new ManagedBody(methodRef, [new(0, [
            new ManagedAssignment(0, byteVal, new ConstantValue(1, types.Byte, 8)),
            new ManagedAssignment(4, refLocal, new BinaryValue(BinOp.Add, new AddressValue(byteVal), new ConstantValue(0, types.Int64, 64), byRefByte, 64)),
            new ManagedAssignment(8, cmpLocal, new ComparisonValue(Cond.Ult, refLocal, new AddressValue(byteVal), types.Boolean)),
            new ManagedAssignment(12, cmpLocal, new ComparisonValue(Cond.Eq, refLocal, new ConstantValue(0, byRefByte, 64), types.Boolean)),
            new ManagedReturn(16, new ConstantValue(0, types.Int64, 64)),
        ])]);

        var built = new BodyEmitter(skeleton, types).BuildInstance(body);
        check.True(CilStackTypes.Check(skeleton.Method(caller), built) is null,
            "ByRef 加减与比较通过求值栈类型校验");
        var ops = built.Instructions.Select(i => i.OpCode).ToList();
        check.True(!ops.Contains(OpCodes.Conv_U8), "ByRef 算术与比较不写出非法 conv.u8");

        // 只含 RuntimeTypeHandle -> IntPtr 的方法体应通过 ILVerify。
        var handleBody = new ManagedBody(methodRef, [new(0, [
            new ManagedAssignment(0, ptrLocal, new TypeHandleValue(types.Int32, types.RuntimeTypeHandle, 64)),
            new ManagedReturn(4, new ConversionValue(ConvKind.ZeroExtend, ptrLocal, types.Int64, 64)),
        ])]);
        var handleBuilt = new BodyEmitter(skeleton, types).BuildInstance(handleBody);
        check.True(handleBuilt.Instructions.Any(i => i.OpCode == OpCodes.Call && (i.Operand as Mono.Cecil.MethodReference)?.Name == "get_Value"),
            "RuntimeTypeHandle 转 IntPtr 写出 get_Value 调用");
        skeleton.Method(caller).Body = handleBuilt;
        var directory = Path.Combine(Path.GetTempPath(), "cpp2cs-rth-" + Guid.NewGuid().ToString("N"));
        try
        {
            skeleton.Write(directory);
            var images = Directory.GetFiles(directory, "*.dll").ToDictionary(f => Path.GetFileNameWithoutExtension(f)!, f => Path.GetFileName(f)!);
            var token = new PublishedCilVerifier.MethodToken(Skeleton.ImageFileName(caller.Owner.Assembly), checked((int)skeleton.Method(caller).MetadataToken.ToUInt32()));
            var failures = PublishedCilVerifier.Check(directory, images, [token]);
            check.Equal(0, failures.Count, "RuntimeTypeHandle 经 get_Value 转 IntPtr 通过 ILVerify");
        }
        finally
        {
            if (Directory.Exists(directory)) Directory.Delete(directory, recursive: true);
        }
    }
}
