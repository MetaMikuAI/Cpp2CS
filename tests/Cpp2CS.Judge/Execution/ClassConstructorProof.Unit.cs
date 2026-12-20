using Cpp2CS.Input;
using Iced.Intel;

namespace Cpp2CS.Judge.Execution;

internal sealed partial class ClassConstructorProof
{
    public static int Unit(string binary, string metadata)
    {
        var facts = FactsBuilder.Build(binary, metadata, derived: null);
        var index = new WorldIndex(facts, new ManagedTypes(facts.Model, facts.Layouts));
        using var proof = new ClassConstructorProof(index);
        var checks = new Assertions();
        proof.CheckArray(checks);
        proof.CheckBarrier(checks);
        proof.CheckTypes(checks);
        proof.CheckGuard(checks);
        proof.CheckFold(checks);
        return checks.Finish("静态构造证明");
    }

    private void CheckGuard(Assertions checks)
    {
        static bool X64(params byte[] bytes) =>
            GuardOperation(Decoder.Create(64, new ByteArrayCodeReader(bytes), 0UL).Decode());

        checks.True(GuardOperation(0, 0xaa0103f4, 8), "守卫可夹寄存器复制");
        checks.True(!GuardOperation(0, 0x94000000, 8), "守卫不可夹调用");
        checks.True(!GuardOperation(0, 0xaa0103e8, 8), "不可改写标志寄存器");
        checks.True(!GuardOperation(0, 0xf9400008, 8), "加载不可覆盖标志寄存器");
        checks.True(!GuardOperation(0, 0xf9000014, 8) && !X64(0x48, 0x89, 0x01), "拒绝分支前写内存");
        checks.True(!X64(0x48, 0x83, 0xc0, 0x01), "拒绝改写条件码");

        // 先将槽设为可读，以区分访存权限与冷臂的读写冲突。
        var flag = World.RuntimeBase + 32;
        var slot = flag + 16;
        slots.Add(slot, 1);
        guard = new(flag, 8, 20);
        pc = 4;
        Access(slot, 8, false, 0);
        pc = 12;
        checks.True(status == null && CheckGuardSlot(slot + 8) && !CheckGuardSlot(slot)
            && status == ProofStatus.ExternalRead && pc == 4, "拒绝加载冷臂第二个槽，定位到加载");
        status = null;
        guard = new(flag, 8, 20);
        pc = 4;
        Access(flag - 4, 8, false, 0);
        checks.Equal(ProofStatus.ExternalRead, status, "拒绝加载范围覆盖标志字节");
        status = null;
        guard = new(flag, 8, 20);
        Access(slot, 8, false, 0);
        pc = 12;
        checks.True(GuardOperation(4, 0xf9400014, 8) && X64(0x48, 0x8b, 0x01)
            && CheckGuardSlot(slot + 8), "允许加载与冷臂写入范围相邻的可读槽");
        pc = 20;
        Access(flag, 1, true, 1);
        checks.True(status == null && guard == null, "无冲突的加载允许守卫同址置位");
        slots.Clear();
    }

    private void CheckFold(Assertions checks)
    {
        var world = new World(index, 1, new Hints([], []), null, new InputOverrides(ForceUninitializedClasses: true));
        side = new NativeSide(world, cpu);
        world.Active = side;
        var cold = Facts.Model.Methods.First(m => m.Name == ".cctor" && m.Address != 0
            && m.Owner.GenericParameters.Count == 0 && !index.EagerTypes.Contains(m.Owner)
            && Facts.Code.At(m.Address) is { Region: CodeRegion.Managed } f && f.Start == m.Address);
        var target = Facts.Helpers.Helpers.Values.First(h => h.Kind == HelperKind.ClassInit && index.MethodsAt(h.Address).Count == 0);
        // 仅在单元专用索引内合成折叠候选，分别投递进入入口和调用初始化服务两条边。
        var candidates = (List<MethodRef>)index.MethodsAt(cold.Address);
        candidates.Add(MethodRef.Open(Facts.Model.Methods.First(m => m.Name != ".cctor" && m.Address != 0)));
        cpu.ResetEntryState(World.Sentinel);
        checks.True(Enter(cold.Address, (0, World.Sentinel, false)) && status == null, "含静态构造候选的折叠入口可进入");
        owner = index.Types.Object;
        cpu.SetRegisterPiece(index.StructAbi.Signature(MethodRef.Open(cold)).MethodInfo.Pieces.Single(),
            WorldState.Klass(new DefinitionRef(cold.Owner, [])));
        Enter(target.Address, (cold.Address, 0, false));
        checks.Equal(ProofStatus.ClassInit, status, "折叠入口调用冷类初始化服务仍拒绝");
        candidates.RemoveAt(candidates.Count - 1);
    }

    private void CheckTypes(Assertions checks)
    {
        var world = new World(index, 1, new Hints([], []), null);
        side = new NativeSide(world, cpu);
        world.Active = side;
        var obj = world.Klass(index.Types.Object);
        var text = world.Klass(index.Types.String);
        var address = side.New(index.Types.Object, RuntimeLayout.ObjectHeaderSize);
        objects.Clear();
        objects.Add((address, RuntimeLayout.ObjectHeaderSize));
        checks.Equal(address, TypeCheck(HelperKind.IsInst, address, obj), "相同类型返回原对象");
        checks.Equal(1UL, TypeCheck(HelperKind.IsAssignableFrom, obj, text), "字符串可赋给对象");
        checks.Equal(0UL, TypeCheck(HelperKind.IsInst, 0, text), "空引用不匹配");
        if (TypeCheck(HelperKind.IsInst, address, text) == 0)
            Helper(new RuntimeHelper(0, HelperKind.Throw, "System.ArrayTypeMismatchException", "类型检查失败", 1));
        checks.Equal(ProofStatus.Exception, status, "类型检查转入抛出路径时拒绝");
        status = null;
    }

    private void CheckBarrier(Assertions checks)
    {
        var world = new World(index, 1, new Hints([], []), null);
        var field = Facts.Model.Types.Where(t => t.GenericParameters.Count == 0)
            .SelectMany(t => t.Fields).First(f => f.IsStatic && !f.IsThreadStatic && ManagedTypes.IsReferenceType(f.Type)
                && !f.Attributes.HasFlag(System.Reflection.FieldAttributes.Literal));
        var other = world.StaticAddress(new FieldRef(field, new DefinitionRef(field.Owner, [])));
        statics = (World.RuntimeBase, 8);
        side = new NativeSide(world, cpu);
        Access(other, 8, true, 0);
        checks.Equal(ProofStatus.ExternalWrite, status, "拒绝直接写另一类的静态字段");
        status = null;
        Access(other, 8, false, 0);
        checks.Equal(ProofStatus.ExternalRead, status, "拒绝直接读另一类的静态字段");
        status = null;
        guard = new(World.RuntimeBase, 8, 20);
        pc = 4;
        Access(other, 8, false, 0);
        checks.True(status == ProofStatus.ExternalRead && pc == 4, "守卫内读外类静态字段仍在加载处拒绝");
        guard = null;
        status = null;
        objects.Add((World.HeapBase, 16));
        Barrier(null, i => i == 0 ? statics.Address : World.HeapBase);
        checks.True(status == null, "本类和新对象内的地址可作写屏障参数");
        Barrier(null, i => i == 0 ? statics.Address : other);
        checks.Equal(ProofStatus.ExternalWrite, status, "拒绝次参为其他类的静态区");
        status = null;
        Barrier(new WriteBarrierContract(0, null), _ => statics.Address + 1);
        checks.Equal(ProofStatus.ExternalWrite, status, "拒绝跨过静态区末尾的地址");
        status = null;

        var reference = World.HeapBase + 0x100;
        cpu.Write(statics.Address, StructAbi.Bytes(reference, 8));
        Barrier(null, i => i == 0 ? statics.Address : reference);
        checks.True(status == null, "允许本类静态区已存的范围外引用");
        cpu.Write(statics.Address, StructAbi.Bytes(reference + 8, 8));
        Barrier(null, i => i == 0 ? statics.Address : reference);
        checks.Equal(ProofStatus.ExternalWrite, status, "拒绝尚未存入的范围外引用");
        status = null;
        cpu.Write(other, StructAbi.Bytes(reference, 8));
        Barrier(null, i => i == 0 ? other : reference);
        checks.Equal(ProofStatus.ExternalWrite, status, "外类静态区已存同值仍拒绝");
        status = null;
    }

    private void CheckArray(Assertions checks)
    {
        checks.True(initializeArray != null, "字段句柄重载有登记入口");
        var destination = World.HeapBase;
        var handle = World.RuntimeBase;
        initializers.Add(handle, [1, 2, 3, 4]);
        InitializeArray(destination, handle);
        checks.Equal(ProofStatus.Call, status, "拒绝非本次分配的数组");
        status = null;
        arrays.Add(destination, 5);
        InitializeArray(destination, handle);
        checks.Equal(ProofStatus.Call, status, "拒绝过短的字段数据");
        status = null;
        arrays[destination] = 3;
        InitializeArray(destination, handle + 8);
        checks.Equal(ProofStatus.Call, status, "拒绝未从槽取得的句柄");
        status = null;
        InitializeArray(destination, handle);
        Span<byte> data = stackalloc byte[4];
        cpu.Read(destination + RuntimeLayout.ArrayData, data);
        checks.True(status == null && data.SequenceEqual(new byte[] { 1, 2, 3, 0 }), "只填充数组数据区");
    }
}
