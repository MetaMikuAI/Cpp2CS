using System.Reflection;
using Iced.Intel;

namespace Cpp2CS.Judge.Execution;

internal enum ProofStatus { Benign, ExternalRead, ExternalWrite, Call, ClassInit, Indirect, Limit, Exception, Unsupported }

internal sealed record ConstructorResult(ProofStatus Status, int Instructions, int StaticBytes, int Objects, ulong Pc,
    string Detail, string Calls);

/// <summary>独立的原生草稿执行。每个候选重建世界，只有从入口正常返回且没有未决检查时才成立。</summary>
[ShapeModel("静态构造普查", Basis = "原生逐指令访存、调用和返回，IL2CPP 元数据槽、类布局与冻结 helper 契约")]
internal sealed partial class ClassConstructorProof : IDisposable
{
    private readonly WorldIndex index;
    private readonly MethodDef? initializeArray;
    private readonly INativePlatform cpu;
    private ProgramFacts Facts => index.Facts;
    private ImageDocument Image => Facts.Model.Image;
    private bool Arm => Image.Architecture == Architecture.Arm64;
    private static readonly byte[] emptyStack = new byte[World.StackSize];
    private readonly Stack<(CodeFunction Body, ulong Return)> frames = [];
    public HashSet<ulong> Entered { get; } = [];
    private readonly List<string> calls = [];
    private readonly Dictionary<ulong, byte> restore = [];
    private NativeSide side = null!;
    private World WorldState => side.World;
    private TypeRef owner = null!;
    private (ulong Site, ulong Return, bool Indirect)? transfer;
    private ProofStatus? status;
    private string detail = "";
    private ulong pc;
    private int instructions;

    public ClassConstructorProof(WorldIndex index)
    {
        this.index = index;
        var types = index.Types;
        var contract = types.CorlibMethod("System.Runtime.CompilerServices.RuntimeHelpers", "InitializeArray",
            types.Corlib("System.Array"), types.RuntimeFieldHandle)?.Method;
        if (contract is { IsStatic: true, IsSupplemental: false, Address: not 0 } && ManagedTypes.IsVoid(contract.ReturnType)
            && Facts.Registrations.At(contract.Address).Any(e => e.Kind == EntryKind.Method && e.Method?.Method == contract))
            initializeArray = contract;
        cpu = NativePlatformFactory.CreatePlatform(Facts);
        cpu.Initialize((_, _) => { }, (_, _) => { },
            (a, size) => { Reject(ProofStatus.Unsupported, $"未映射 0x{a:x}+{size}"); return false; },
            a => Reject(ProofStatus.Exception, $"零页 0x{a:x}"), error => Reject(ProofStatus.Unsupported, error));
        cpu.Observe(Instruction, (address, width, write, value) =>
        {
            try { Access(address, width, write, value); }
            catch (Unsupported e) { Reject(ProofStatus.Unsupported, e.Message); }
        });
    }

    public void Dispose() => cpu.Dispose();

    public ConstructorResult Check(MethodDef constructor)
    {
        frames.Clear();
        calls.Clear();
        objects.Clear();
        arrays.Clear();
        initializers.Clear();
        written.Clear();
        slots.Clear();
        guard = null;
        coldCheck = null;
        transfer = null;
        status = null;
        detail = "";
        instructions = 0;
        pc = constructor.Address;
        foreach (var (address, value) in restore) cpu.Write(address, [value]);
        restore.Clear();
        try
        {
            Execute(constructor);
        }
        catch (Unsupported e) { Reject(ProofStatus.Unsupported, e.Message); }
        return new(status ?? ProofStatus.Unsupported, instructions, written.Count, objects.Count, pc,
            detail, string.Join(" | ", calls));
    }

    private void Execute(MethodDef constructor)
    {
        var deadline = DateTime.UtcNow.AddSeconds(60);
        if (constructor.Owner.GenericParameters.Count != 0 || constructor.GenericParameters.Count != 0)
            throw new Unsupported("开放泛型定义没有唯一的封闭布局和入口");
        if (pc == 0 || Facts.Code.At(pc) is not { Region: CodeRegion.Managed } entry || entry.Start != pc)
            throw new Unsupported("没有登记的托管入口区间");
        var method = MethodRef.Open(constructor);
        owner = method.DeclaringType;
        var world = new World(index, 1, new Hints([], []), null, new InputOverrides(ForceUninitializedClasses: true));
        side = new NativeSide(world, cpu);
        if (!world.Uninitialized(owner)) throw new Unsupported("候选类不是冷态");
        var klass = world.Klass(owner);
        var info = world.MethodInfo(method);
        cpu.Write(World.RuntimeBase, world.RuntimeBytes);
        world.Active = side;
        var layout = RuntimeLayout.ForVersion(Facts.Registrations.Il2CppVersion);
        statics = (side.Read64(klass + RuntimeLayout.ClassStaticFields), side.ReadValue(klass + layout.ClassStaticFieldsSize, 4));
        cpu.Write(World.StackBase, emptyStack);
        cpu.InitializeThread();
        cpu.ResetEntryState(World.Sentinel);
        cpu.SetRegisterPiece(index.StructAbi.Signature(method).MethodInfo.Pieces.Single(), info);
        frames.Push((entry, World.Sentinel));
        var timeout = (ulong)Math.Max(1, (deadline - DateTime.UtcNow).TotalMicroseconds);
        var error = cpu.Start(entry.Start, NativeMachine.InstructionLimit + 1, timeout);
        if (DateTime.UtcNow >= deadline)
        {
            status = ProofStatus.Limit;
            detail = "超过时间上限";
        }
        else if (coldCheck != null && status != ProofStatus.ClassInit)
        {
            status = ProofStatus.ExternalRead;
            detail = $"读取其他类的初始化状态 {coldCheck}，未确认初始化调用";
        }
        else if (error != 0 && status is null or ProofStatus.Benign)
        {
            status = ProofStatus.Unsupported;
            detail = cpu.FormatError(error);
        }
        else if (status == null) Reject(ProofStatus.Limit, "未在指令或时间上限内返回");
    }

    private void Reject(ProofStatus reason, string message)
    {
        if (status != null) return;
        status = reason;
        detail = message;
        cpu.Stop();
    }

    // Unicorn 回调不能让托管异常穿过原生栈。只接收已声明的模拟能力不足。
    private void Instruction(ulong address, uint size)
    {
        if (status != null) return;
        try
        {
            if (transfer is { } edge)
            {
                transfer = null;
                if (!Enter(address, edge)) return;
            }
            pc = address;
            if (frames.Count == 0 || !frames.Peek().Body.Contains(pc) || size is 0 or > 15)
                throw new Unsupported($"指令越出函数区间 0x{pc:x}");
            instructions++;
            if ((ulong)instructions > NativeMachine.InstructionLimit)
            {
                Reject(ProofStatus.Limit, "超过指令上限");
                return;
            }
            if (Arm) ArmInstruction();
            else X64Instruction(size);
        }
        catch (Unsupported e) { Reject(ProofStatus.Unsupported, e.Message); }
    }

    private void ArmInstruction()
    {
        var word = Image.ReadU32(pc);
        if (A64.IsRet(word))
        {
            if (word != 0xd65f03c0) throw new Unsupported("非标准返回");
            Return(false);
        }
        else if (A64.IsBl(word) || A64.IsBlr(word)) transfer = (pc, pc + 4, A64.IsBlr(word));
        else if (A64.IsBr(word) || A64.IsB(word) && !frames.Peek().Body.Contains(A64.Imm26Target(word, pc)))
            transfer = (pc, 0, A64.IsBr(word));
        else if (A64.IsTrap(word)) Reject(ProofStatus.Exception, "陷阱");
        else if ((word & 0xffc00000) == 0xd5000000 && word != A64.Nop)
            throw new Unsupported("系统指令或栅栏");
    }

    private Instruction Decode(ulong address)
    {
        var bytes = Image.ReadUpTo(address, 15);
        if (bytes.IsEmpty) throw new Unsupported("指令不在映像中");
        return Decoder.Create(64, new ByteArrayCodeReader(bytes.ToArray()), address).Decode();
    }

    private void X64Instruction(uint size)
    {
        var ins = Decode(pc);
        if (ins.IsInvalid || ins.Length != size || ins.HasLockPrefix
            || ins.Mnemonic is Mnemonic.Mfence or Mnemonic.Lfence or Mnemonic.Sfence or Mnemonic.Rdtsc
                or Mnemonic.Rdtscp or Mnemonic.Rdrand or Mnemonic.Rdseed or Mnemonic.Cpuid
            || ins.Mnemonic == Mnemonic.Xchg && (ins.Op0Kind == OpKind.Memory || ins.Op1Kind == OpKind.Memory))
            throw new Unsupported($"未建模指令 {ins}");
        switch (ins.FlowControl)
        {
            case FlowControl.Return when ins.Mnemonic == Mnemonic.Ret && ins.OpCount == 0: Return(false); break;
            case FlowControl.Call when ins.Mnemonic == Mnemonic.Call:
            case FlowControl.IndirectCall:
                transfer = (pc, ins.NextIP, ins.FlowControl == FlowControl.IndirectCall);
                break;
            case FlowControl.UnconditionalBranch:
                if (!frames.Peek().Body.Contains(ins.NearBranchTarget)) transfer = (pc, 0, false);
                break;
            case FlowControl.IndirectBranch: transfer = (pc, 0, true); break;
            case FlowControl.Exception:
            case FlowControl.Interrupt: Reject(ProofStatus.Exception, ins.ToString()); break;
            case FlowControl.Next:
            case FlowControl.ConditionalBranch: break;
            default: throw new Unsupported($"未建模控制流 {ins}");
        }
    }

    private bool Enter(ulong target, (ulong Site, ulong Return, bool Indirect) edge)
    {
        var helper = Facts.Helpers.FrozenAt(target);
        var methods = index.MethodsAt(target);
        var internalCalls = Facts.InternalCalls.At(target);
        var name = methods.FirstOrDefault()?.Method;
        if (calls.Count < 32)
        {
            var label = name == null ? "" : $" {name}({name.ImplAttributes})";
            if (name != null && objects.Count > 0 && objects.Any(o => o.Address == cpu.GetIntArg(0)))
            {
                var second = cpu.GetIntArg(1);
                var slot = slots.FirstOrDefault(p => p.Value == second).Key;
                label += $" 首参寄存器等于新对象地址，次参寄存器{(slot == 0 ? "无对应槽" : $"等于槽值 0x{slot:x}")}";
            }
            calls.Add($"0x{edge.Site:x}->0x{target:x} {helper?.ToString() ?? "未收录"}{label}");
        }
        if (!Arm && !Inside(cpu.Sp, 8, World.StackBase, World.StackSize))
            throw new Unsupported("调用栈越界");
        var arrayCall = initializeArray?.Address == target;
        if (arrayCall || helper is { Kind: not HelperKind.Unknown } && methods.Count == 0)
        {
            if (arrayCall)
            {
                if (guard != null || methods.Count == 0 || methods.Any(m => m.Method != initializeArray))
                    throw new Unsupported("数组初始化入口有歧义或位于元数据守卫内");
                InitializeArray(cpu.GetIntArg(0), cpu.GetIntArg(1));
            }
            else Helper(helper!);
            if (status == null)
            {
                if (edge.Return == 0) Return(true);
                else if (cpu.ReturnAddress != edge.Return || cpu.ReturnToCaller(World.Sentinel))
                    Reject(ProofStatus.Indirect, "helper 返回地址不符");
            }
            return false;
        }
        if (guard != null || internalCalls.Length != 0 || index.IsMemoryBarrier(target)
            || methods.Any(m => (m.Method.ImplAttributes & MethodImplAttributes.InternalCall) != 0
                || (m.Method.Attributes & MethodAttributes.PinvokeImpl) != 0)
            || Facts.Code.At(target) is not { Region: CodeRegion.Managed } body || body.Start != target)
        {
            Reject(edge.Indirect && methods.Count == 0 && internalCalls.Length == 0 ? ProofStatus.Indirect : ProofStatus.Call,
                $"无法进入 0x{target:x} {name} frozen={helper?.ToString() ?? "未收录"} internal={internalCalls.Length} {internalCalls.FirstOrDefault()}");
            return false;
        }
        if (methods.Any(m => m.Method.Name == ".cctor"))
        {
            Reject(ProofStatus.ClassInit, $"直接调用静态构造 0x{target:x}");
            return false;
        }
        if (frames.Count > CilInterpreter.MaxDepth || frames.Any(f => f.Body.Start == target))
        {
            Reject(ProofStatus.Limit, $"递归或调用过深 0x{target:x}");
            return false;
        }
        Entered.Add(body.Start);
        frames.Push((body, edge.Return));
        return true;
    }

    private void Return(bool helper)
    {
        if (guard != null) throw new Unsupported("元数据守卫未闭合");
        var expected = frames.Pop().Return;
        while (expected == 0) expected = frames.Pop().Return;
        if ((!Arm && !Inside(cpu.Sp, 8, World.StackBase, World.StackSize)) || cpu.ReturnAddress != expected)
        {
            Reject(ProofStatus.Indirect, "返回地址不符");
            return;
        }
        if (helper) cpu.ReturnToCaller(World.Sentinel);
        if (expected == World.Sentinel)
        {
            status = ProofStatus.Benign;
            cpu.Stop();
        }
    }
}
