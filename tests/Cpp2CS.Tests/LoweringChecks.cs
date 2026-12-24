using System.Reflection;
using Cpp2CS.Ir;
using Cpp2CS.Machine.Storage;
using Cpp2CS.Output;
using Cpp2CS.Recovery.Control;
using Mono.Cecil.Cil;

namespace Cpp2CS.Tests;

/// <summary>数组元素写入检查选择、只读接收者副本与条件检查合并后区域前缀的检查。</summary>
internal static class LoweringChecks
{
    public static void Run(Assertions check)
    {
        ArrayElementStoreSelection(check);
        ReadonlyReceiverEmission(check);
        AsReceiverRegionPrefix(check);
    }

    private static void ArrayElementStoreSelection(Assertions check)
    {
        var fixture = RuleCheckModel.Build(true);
        var arrayType = new ArrayRef(fixture.Types.Object, 1);
        var bodyMethod = fixture.Callers["Store"];
        List<Instruction> Emit(ArrayElementValue element, ManagedValue value)
        {
            var body = new ManagedBody(new MethodRef(bodyMethod, [], []), [new(0, [
                new ManagedStore(0, element, value),
                new ManagedReturn(4, null),
            ])]);
            return new BodyEmitter(fixture.Skeleton, fixture.Types).BuildInstance(body).Instructions.ToList();
        }
        var array = new ArgumentValue(0, arrayType, 64);
        var index = new ArgumentValue(1, fixture.Types.Int32, 32);
        var value = new ArgumentValue(2, fixture.Types.Object, 64);
        var uncheckedStore = Emit(new ArrayElementValue(array, index, fixture.Types.Object, 64) { Checked = false }, value);
        check.True(uncheckedStore.Any(i => i.OpCode == OpCodes.Ldelema) && uncheckedStore.Any(i => i.OpCode == OpCodes.Stobj)
            && uncheckedStore.All(i => i.OpCode != OpCodes.Stelem_Any),
            "原生没有元素类型检查的引用数组写入写成 ldelema; stobj");
        var checkedStore = Emit(new ArrayElementValue(array, index, fixture.Types.Object, 64), value);
        check.True(checkedStore.Any(i => i.OpCode == OpCodes.Stelem_Any) && checkedStore.All(i => i.OpCode != OpCodes.Ldelema),
            "原生已有元素类型检查的写入保持 stelem");
        var nullStore = Emit(new ArrayElementValue(array, index, fixture.Types.Object, 64) { Checked = false },
            new ConstantValue(0, fixture.Types.Object, 64));
        check.True(nullStore.Any(i => i.OpCode == OpCodes.Stelem_Any), "写入 null 时 stelem 检查不会触发，保持 stelem");
        var valueTypeStore = Emit(new ArrayElementValue(array, index, fixture.Types.Int32, 32) { Checked = false },
            new ArgumentValue(2, fixture.Types.Int32, 32));
        check.True(valueTypeStore.Any(i => i.OpCode == OpCodes.Stelem_Any), "值类型元素写入保持 stelem");
    }

    private static void ReadonlyReceiverEmission(Assertions check)
    {
        var fixture = RuleCheckModel.Build(true);
        var target = fixture.Target;
        var read = new MethodRef(fixture.Read, [], []);
        List<Instruction> Emit(AddressValue receiver)
        {
            var method = fixture.Callers["CallRead"];
            var body = new ManagedBody(new MethodRef(method, [], []), [new(0, [
                new ManagedCall(0, new ManagedInvocation(read, receiver, [], false), null),
                new ManagedReturn(8, null),
            ])]);
            return new BodyEmitter(fixture.Skeleton, fixture.Types).BuildInstance(body).Instructions.ToList();
        }
        var classReceiver = new AddressValue(new FieldValue(new ArgumentValue(0, fixture.HolderClass, 64),
            new FieldRef(fixture.ClassReadonlyField, fixture.HolderClass), target, 32));
        var classIl = Emit(classReceiver);
        check.True(classIl.Any(i => i.OpCode == OpCodes.Ldflda) && classIl.All(i => i.OpCode != OpCodes.Ldloca),
            "引用类型只读实例字段作值类型方法接收者直接传字段地址");
        var structReceiver = new AddressValue(new FieldValue(new ArgumentValue(0, new ByRefRef(fixture.HolderStruct), 64),
            new FieldRef(fixture.StructReadonlyField, fixture.HolderStruct), target, 32));
        var structIl = Emit(structReceiver);
        check.True(structIl.Any(i => i.OpCode == OpCodes.Ldfld) && structIl.Any(i => i.OpCode == OpCodes.Ldloca)
            && structIl.All(i => i.OpCode != OpCodes.Ldflda),
            "值类型只读字段作值类型方法接收者保留防御性副本");
        // 结构体或方法声明成 readonly：方法不改动接收者，直接传原处的地址。
        var marker = new TypeDef { Index = 0, Assembly = "mscorlib.dll", Namespace = "System.Runtime.CompilerServices", Name = "IsReadOnlyAttribute", Token = 0, Attributes = System.Reflection.TypeAttributes.Public, IsValueType = false, IsEnum = false };
        var constructor = new MethodDef { Index = 0, Owner = marker, Name = ".ctor", Token = 0, Slot = -1, Attributes = System.Reflection.MethodAttributes.Public, ImplAttributes = 0, ReturnType = new PrimitiveRef("void") };
        CustomAttributeDef[] declared = [new CustomAttributeDef(constructor, [], [], [])];
        bool Direct() => Emit(structReceiver) is var il && il.Any(i => i.OpCode == OpCodes.Ldflda) && il.All(i => i.OpCode != OpCodes.Ldloca);
        fixture.Read.CustomAttributes = declared;
        check.True(Direct(), "readonly 方法在只读字段上直接传字段地址");
        (fixture.Read.CustomAttributes, fixture.Read.Owner.CustomAttributes) = ([], declared);
        check.True(Direct(), "readonly 结构体的方法在只读字段上直接传字段地址");
        fixture.Read.Owner.CustomAttributes = [];
        check.True(!Direct(), "反例：两者都没有声明，仍先复制");
    }

    private static void AsReceiverRegionPrefix(Assertions check)
    {
        var fixture = RuleCheckModel.Build(true);
        var target = fixture.Target;
        var field = new FieldRef(fixture.ClassReadonlyField, fixture.HolderClass);
        var checkCtor = new MethodRef(fixture.Types.CorlibDefinition("System.NullReferenceException")!.Methods[0], [], []);
        var arg = new ArgumentValue(0, fixture.Types.Object, 64);
        var condition = new ComparisonValue(Cond.Eq, new IsInstValue(arg, target), new ConstantValue(0, target, 64), fixture.Types.Boolean);
        var local = new LocalValue(new Variable(Storage.Temp(0), 1), fixture.Types.Object, 64);
        var blocks = new List<ManagedBlock>
        {
            new(0x10, [new ManagedCheck(0x10, condition, checkCtor), new ManagedJump(0x10, new ManagedEdge(0x20, []))]),
            new(0x20, [new ManagedAssignment(0x20, local, new FieldValue(arg, field, target, 32)), new ManagedReturn(0x20, null)]),
            new(0x30, [new ManagedReturn(0x30, null)]),
            new(0x40, [new ManagedReturn(0x40, null)]),
        };
        var body = new ManagedBody(new MethodRef(fixture.Callers["Store"], [], []), blocks)
        {
            Regions = [new ManagedRegion([0x10, 0x20, 0x30], 0x40, [0x40], null, ManagedRegionKind.Fault)],
        };
        var merged = AsReceivers.Run(body);
        check.True(merged.Regions.Count == 1 && merged.Regions[0].Try.SequenceEqual([0x20UL, 0x30UL]),
            "合并移除检查后只缩短区域开头的受影响前缀");
        var untouched = new ManagedBody(body.Method, [
            new(0x30, [new ManagedReturn(0x30, null)]),
            new(0x40, [new ManagedReturn(0x40, null)]),
        ]) { Regions = [new ManagedRegion([0x30], 0x40, [0x40], null, ManagedRegionKind.Fault)] };
        var unchanged = AsReceivers.Run(untouched);
        check.True(unchanged.Regions.Count == 1 && unchanged.Regions[0].Try.SequenceEqual(untouched.Regions[0].Try),
            "没有合并改写时区域保持不变");
    }

}
