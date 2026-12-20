using Iced.Intel;
using IR = Cpp2CS.Ir;

namespace Cpp2CS.Judge.Execution;

internal sealed partial class ClassConstructorProof
{
    private (ulong Address, ulong Size) statics;
    private readonly List<(ulong Address, ulong Size)> objects = [];
    private readonly Dictionary<ulong, int> arrays = [];
    private readonly Dictionary<ulong, byte[]> initializers = [];
    private readonly HashSet<ulong> written = [];
    private readonly Dictionary<ulong, ulong> slots = [];
    private MetadataGuard? guard;

    private sealed class MetadataGuard(ulong address, ulong branch, ulong store)
    {
        public ulong Address => address;
        public ulong Branch => branch;
        public ulong Store => store;
        public int Initializations;
        public List<GuardLoad> Loads { get; } = [];
    }

    public readonly record struct GuardLoad(ulong Pc, ulong Address, int Size)
    {
        public bool Overlaps(ulong start, ulong length) =>
            Address <= start ? start - Address < (ulong)Size : Address - start < length;
    }

    public event Action<GuardLoad>? ObservedGuardLoad;

    private TypeRef? coldCheck;

    internal static bool Inside(ulong address, int width, ulong start, ulong length) =>
        width > 0 && address >= start && (ulong)width <= length && address - start <= length - (ulong)width;

    private void Save(ulong address, int size)
    {
        Span<byte> value = stackalloc byte[1];
        for (var i = 0; i < size; i++)
        {
            var a = address + (ulong)i;
            if (!restore.ContainsKey(a) && cpu.TryRead(a, value)) restore.Add(a, value[0]);
        }
    }

    private void Access(ulong address, int size, bool write, long value)
    {
        if (guard is { } pending && pc < pending.Branch && status == null)
        {
            if (write) Reject(ProofStatus.ExternalWrite, "元数据守卫分支前写内存");
            else
            {
                var load = new GuardLoad(pc, address, size);
                ObservedGuardLoad?.Invoke(load);
                if (load.Overlaps(pending.Address, 1))
                    Reject(ProofStatus.ExternalRead, $"分支前加载 0x{address:x}+{size} 与标志 0x{pending.Address:x} 重叠");
                pending.Loads.Add(load);
                // 继续按普通访问核对来源，冷臂的槽地址要等实际调用时才能核对。
            }
        }
        if (Inside(address, size, World.StackBase, World.StackSize)) return;
        if (Inside(address, size, statics.Address, statics.Size))
        {
            if (write)
                for (var i = 0; i < size; i++) written.Add(address + (ulong)i);
            return;
        }
        foreach (var obj in objects)
            if (Inside(address, size, obj.Address, obj.Size)) return;
        // 停止模拟后本条写仍可能落入映像，连拒绝的写入也要还原。
        if (write && address < World.RuntimeBase) Save(address, size);
        if (status != null) return;
        if (address < 0x1000)
        {
            Reject(ProofStatus.Exception, "访问零页");
            return;
        }
        if (write && size == 1 && (byte)value == 1 &&
            guard is { Initializations: > 0 } g && g.Address == address && g.Store == pc)
        {
            guard = null;
            return;
        }
        if (!write)
        {
            if (Readable(address, size)) return;
            if (size == 1 && guard == null && Image.SectionAt(address) is { Writable: true, Executable: false }
                && side.ReadValue(address, 1) == 0 && FindGuard(address) is { } found)
            {
                guard = found;
                return;
            }
        }
        Reject(write ? ProofStatus.ExternalWrite : ProofStatus.ExternalRead, $"0x{address:x}+{size}");
    }

    private bool Readable(ulong address, int size)
    {
        if (size == 8 && slots.ContainsKey(address)) return true;
        if (size == 8 && (WorldState.TypeOfKlass(address - RuntimeLayout.ClassStaticFields) is DefinitionRef
            || WorldState.TypeOfKlass(address - RuntimeLayout.ClassElementClass) is ArrayRef)) return true;
        if (size == 4 && WorldState.TypeOfKlass(address - RuntimeLayout.ClassCctorFinishedOrNoCctor) is { } type)
        {
            if (!type.Equals(owner) && WorldState.Uninitialized(type))
                coldCheck ??= type;
            return true;
        }
        var section = Image.SectionAt(address);
        if (section == null || section.Executable || !Inside(address, size, section.Address, section.Size)
            || Image.Resolve(address) is not { Kind: AddressKind.FileBacked } data || data.AvailableBytes < (ulong)size)
            return false;
        for (var i = 0; i < size; i++)
            if (Image.Imports.ContainsKey((address + (ulong)i) & ~7UL)) return false;
        return !section.Writable || Image.RelroRanges.Any(r => Inside(address, size, r.Address, r.Size));
    }

    // 只解码当前机器指令，不使用函数分析或传播结果。加载的地址和宽度由访存回调提供。
    private static bool GuardOperation(List<IR.Stmt> effects, IR.Storage flag) =>
        effects.Count > 0 && effects.All(effect => effect is IR.Assign assignment
            && assignment.Target.Bank is IR.Bank.Gpr or IR.Bank.Vec or IR.Bank.Flags or IR.Bank.Temp
            && assignment.Target != flag
            && !IR.ExprMap.Walk(assignment.Value).Any(e =>
                e is IR.Unknown or IR.Intrinsic || e is IR.Read read && read.Storage == flag));

    private static bool GuardOperation(ulong site, uint word, int flag)
    {
        if (word == A64.Nop) return true;
        List<IR.Stmt> effects = [];
        Arm64Lifter.Lift(site, word, effects);
        return GuardOperation(effects, IR.Storage.Gpr(flag));
    }

    private static bool GuardOperation(in Instruction ins)
    {
        if (ins.FlowControl != FlowControl.Next || ins.RflagsModified != 0 || ins.RflagsRead != 0) return false;
        List<IR.Stmt> effects = [];
        Front.X64.X64Lifter.Lift(ins, effects);
        return GuardOperation(effects, IR.Storage.Flags);
    }

    private bool CheckGuardSlot(ulong slot)
    {
        if (guard == null) return true;
        foreach (var load in guard.Loads)
        {
            if (!load.Overlaps(slot, 8)) continue;
            pc = load.Pc;
            Reject(ProofStatus.ExternalRead, $"分支前加载 0x{load.Address:x}+{load.Size} 与冷臂槽 0x{slot:x} 重叠");
            return false;
        }
        guard.Initializations++;
        return true;
    }

    // 只承认跳过整段槽发布的字节守卫。实际冷臂还须逐次核对槽、写回值和写回地址。
    private MetadataGuard? FindGuard(ulong address)
    {
        var body = frames.Peek().Body;
        if (Arm)
        {
            var load = Image.ReadU32(pc);
            if ((load & 0xffc00000) != 0x39400000) return null; // ldrb
            for (var p = pc + 4; p + 4 <= body.End; p += 4)
            {
                var w = Image.ReadU32(p);
                if ((w & 0xfff8001f) == (0x37000000 | (uint)A64.Rd(load))) // tbnz Wt, #0
                {
                    var end = A64.Imm14Target(w, p);
                    if (end < p + 16 || end > body.End) return null;
                    var store = Image.ReadU32(end - 4);
                    if ((store & 0xffc00000) != 0x39000000
                        || Image.ReadU32(end - 8) != (0x52800020u | (uint)A64.Rd(store))) return null;
                    for (var site = p + 4; site < end - 8; site += 4)
                    {
                        var op = Image.ReadU32(site);
                        if (A64.IsAdrp(op) || A64.IsAddImmediate64(op) || (op & 0xffc00000) == 0xf9400000) continue;
                        if (!A64.IsBl(op) || Facts.Helpers.FrozenAt(A64.Imm26Target(op, site))?.Kind != HelperKind.InitMetadata)
                            return null;
                    }
                    return new(address, p, end - 4);
                }
                if (!GuardOperation(p, w, A64.Rd(load))) break;
            }
            return null;
        }
        var cmp = Decode(pc);
        if (cmp.Mnemonic != Mnemonic.Cmp || !cmp.IsIPRelativeMemoryOperand || cmp.Op1Kind != OpKind.Immediate8 || cmp.Immediate8 != 0
            || cmp.NextIP >= body.End) return null;
        var branch = Decode(cmp.NextIP);
        while (branch.NextIP < body.End && GuardOperation(branch))
            branch = Decode(branch.NextIP);
        if (branch.Mnemonic != Mnemonic.Jne || branch.NearBranchTarget > body.End) return null;
        for (var p = branch.NextIP; p < branch.NearBranchTarget;)
        {
            var ins = Decode(p);
            if (ins.NextIP == branch.NearBranchTarget && ins.Mnemonic == Mnemonic.Mov
                && ins.IsIPRelativeMemoryOperand && ins.IPRelativeMemoryAddress == cmp.IPRelativeMemoryAddress
                && ins.Op1Kind == OpKind.Immediate8 && ins.Immediate8 == 1) return new(address, branch.IP, p);
            if (!(ins.Mnemonic == Mnemonic.Lea && ins.IsIPRelativeMemoryOperand)
                && !(ins.FlowControl == FlowControl.Call && Facts.Helpers.FrozenAt(ins.NearBranchTarget)?.Kind == HelperKind.InitMetadata))
                return null;
            p = ins.NextIP;
        }
        return null;
    }

    private void InitializeArray(ulong array, ulong handle)
    {
        if (!arrays.TryGetValue(array, out var size) || !initializers.TryGetValue(handle, out var data) || data.Length < size)
        {
            Reject(ProofStatus.Call, "数组初始化缺少本次分配的数组或足量字段数据");
            return;
        }
        if (size != 0) cpu.Write(array + RuntimeLayout.ArrayData, data.AsSpan(0, size));
        if (calls.Count < 32) calls.Add($"数组初始化 {size} 字节");
    }

    private bool WritableReference(ulong address) =>
        Inside(address, 8, statics.Address, statics.Size)
        || Inside(address, 8, World.StackBase, World.StackSize)
        || objects.Any(o => Inside(address, 8, o.Address, o.Size));

    private void Barrier(WriteBarrierContract? contract, Func<int, ulong> arg)
    {
        // 无精确契约时，原生调用原型为两个指针。空引用值不指向可写内存。
        int[] positions = contract?.ArgumentPositions ?? [0, 1];
        foreach (var i in positions)
        {
            var address = arg(i);
            if (address == 0 && i != contract?.Destination) continue;
            if (WritableReference(address)) continue;
            // 仅从通过范围核对的地址读取，不能用另一个免检值作依据。
            if (i != contract?.Destination && positions.Any(j =>
                j != i && WritableReference(arg(j)) && side.Read64(arg(j)) == address))
            {
                if (calls.Count < 32) calls.Add($"写屏障参数 {i} 已存入允许范围，值 0x{address:x}");
                continue;
            }
            Reject(ProofStatus.ExternalWrite, $"写屏障参数 {i} 位于 0x{address:x}");
            return;
        }
        if (contract?.StoredValue is { } position)
        {
            var destination = arg(contract.Destination);
            var value = arg(position);
            Access(destination, 8, true, (long)value);
            if (status == null) cpu.Write(destination, StructAbi.Bytes(value, 8));
        }
    }

    private ulong TypeCheck(HelperKind kind, ulong first, ulong second)
    {
        TypeRef Type(ulong pointer) => WorldState.TypeOfKlass(pointer)
            ?? throw new Unsupported($"类型检查的类指针未登记 0x{pointer:x}");
        if (kind == HelperKind.IsAssignableFrom)
            return WorldState.Types.IsAssignable(Type(second), Type(first)) ? 1UL : 0;
        if (first == 0) return 0;
        if (!objects.Any(o => o.Address == first)
            && !slots.Any(s => s.Value == first && Facts.Usages.At(s.Key)?.Usage.Kind == UsageKind.StringLiteral))
            throw new Unsupported("类型检查对象的来源不明");
        return WorldState.Types.IsAssignable(side.TypeOf(first), Type(second)) ? first : 0;
    }

    private void Helper(RuntimeHelper helper)
    {
        if (guard != null && helper.Kind != HelperKind.InitMetadata) throw new Unsupported("元数据初始化臂含其他调用");
        var arg = cpu.GetIntArg(0);
        TypeRef Klass() => WorldState.TypeOfKlass(arg) ?? throw new Unsupported($"未识别的类指针 0x{arg:x}");
        switch (helper.Kind)
        {
            case HelperKind.InitMetadata:
            {
                var slot = Facts.Usages.At(arg) ?? throw new Unsupported($"未登记槽 0x{arg:x}");
                if (!CheckGuardSlot(arg)) return;
                if (!slots.TryGetValue(arg, out var word))
                {
                    word = WorldState.SlotValue(slot.Usage);
                    if (word == 0) throw new Unsupported($"未解析槽 0x{arg:x}");
                    Save(arg, 8);
                    cpu.Write(arg, StructAbi.Bytes(word, 8));
                    slots.Add(arg, word);
                    if (slot.Usage is { Kind: UsageKind.FieldInfo, Value: FieldRef { Field.InitialValue: { } data } })
                        initializers[word] = data;
                }
                if (helper.ReturnsInitializedMetadata || cpu.ReturnsMetadataValue(helper.Address)) cpu.SetIntResult(word);
                if (calls.Count < 32)
                {
                    var label = slot.Usage.Kind is UsageKind.FieldInfo or UsageKind.TypeInfo ? slot.Usage.Value.ToString() : "";
                    calls.Add($"槽 0x{arg:x} {slot.Usage.Kind} #{slot.Usage.Index} {label}");
                }
                return;
            }
            case HelperKind.IsInst:
            case HelperKind.IsAssignableFrom:
                cpu.SetIntResult(TypeCheck(helper.Kind, arg, cpu.GetIntArg(1)));
                return;
            case HelperKind.WriteBarrier:
                Barrier(helper.Barrier, cpu.GetIntArg);
                return;
            case HelperKind.ClassInit:
            case HelperKind.ObjectNew:
            {
                var type = Klass();
                if (!type.Equals(owner) && WorldState.Uninitialized(type))
                {
                    Reject(ProofStatus.ClassInit, $"触发 {type}");
                    return;
                }
                if (helper.Kind == HelperKind.ClassInit) return;
                if (type is not DefinitionRef d || Facts.Layouts.Of(d) is not { InstanceSize: >= RuntimeLayout.ObjectHeaderSize } layout)
                    throw new Unsupported($"对象布局 {type}");
                var address = side.New(type, layout.InstanceSize);
                objects.Add((address, (ulong)layout.InstanceSize));
                cpu.SetIntResult(address);
                return;
            }
            case HelperKind.NewArray:
            {
                if (Klass() is not ArrayRef { IsVector: true } array) throw new Unsupported("非一维数组");
                var length = (long)cpu.GetIntArg(1);
                if (length < 0) { Reject(ProofStatus.Exception, "数组长度为负"); return; }
                var address = side.NewArray(array, length);
                var size = checked((int)length * WorldState.StorageSize(array.Element));
                arrays.Add(address, size);
                objects.Add((address, (ulong)(RuntimeLayout.ArrayData + size)));
                if (calls.Count < 32) calls.Add($"分配 {array} 长度 {length}");
                cpu.SetIntResult(address);
                return;
            }
            default:
                Reject(HelperPrototypes.IsNoReturn(helper.Kind) ? ProofStatus.Exception : ProofStatus.Call,
                    $"不允许的 helper 0x{helper.Address:x} {helper}");
                return;
        }
    }
}
