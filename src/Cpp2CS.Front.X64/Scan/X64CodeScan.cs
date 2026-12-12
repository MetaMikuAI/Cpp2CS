using System.Collections.Concurrent;
using Cpp2CS.Ir;
using Cpp2CS.Machine.Flow;
using Iced.Intel;

namespace Cpp2CS.Front.X64;

using IcedOpKind = Iced.Intel.OpKind;

/// <summary>
/// x86_64 基于解码器的逐函数代码引用扫描（W6 实现，不含字节指纹）。
/// 使用 Iced 解码函数内的每条指令，识别直接调用、尾调用（含条件尾调用）、RIP 相对取址与访存。
/// </summary>
public sealed class X64CodeScan : ICodeScan
{
    private readonly CodeRef[] refs;
    private readonly int[] offsets;
    private readonly FunctionShape[] shapes;
    private readonly Register firstIntArgRegister;
    private readonly ConcurrentDictionary<ulong, Lazy<CodeRef[]>> fixedReferences = new();

    public X64CodeMap Map { get; }
    public IFunctionDirectory Functions => Map;
    public IReadOnlyList<CodeRef> All => refs;
    public IReadOnlyList<(ulong Site, ulong Target)> EscapingConditionals { get; }

    private X64CodeScan(
        X64CodeMap map,
        CodeRef[] refs,
        int[] offsets,
        FunctionShape[] shapes,
        List<(ulong, ulong)> escaping,
        Register firstIntArgRegister)
    {
        Map = map;
        this.refs = refs;
        this.offsets = offsets;
        this.shapes = shapes;
        EscapingConditionals = escaping;
        this.firstIntArgRegister = firstIntArgRegister;
    }

    public ReadOnlySpan<CodeRef> Of(int function) => refs.AsSpan(offsets[function], offsets[function + 1] - offsets[function]);

    public FunctionShape ShapeOf(int function) => shapes[function];

    /// <summary>
    /// 判定 reference 是否在同基本块内将 address 装入首个整数实参寄存器（SysV 为 RDI，Win64 为 RCX）
    /// 并在 callSite 调用之前保持不被覆写或转移控制流。
    /// </summary>
    public bool PassesAddressAsFirstArgument(CodeRef reference, ulong address, ulong callSite, CodeFunction function)
    {
        if (!function.Contains(reference.Site) || !function.Contains(callSite) || reference.Site >= callSite)
            return false;
        var span = Map.Slice(reference.Site, function.End);
        if (span.IsEmpty) return false;
        var reader = new ByteArrayCodeReader(span.ToArray());
        var decoder = Decoder.Create(64, reader, reference.Site);
        var infoFactory = new InstructionInfoFactory();

        decoder.Decode(out var first);
        if (first.IsInvalid || first.Length == 0 || !first.IsIPRelativeMemoryOperand
            || first.Op0Kind != IcedOpKind.Register || first.Op0Register != firstIntArgRegister)
            return false;

        var loadsAddress = reference.Kind switch
        {
            RefKind.Address => first.Mnemonic == Mnemonic.Lea
                && first.IPRelativeMemoryAddress == address && reference.Target == address,
            RefKind.Load => first.Mnemonic == Mnemonic.Mov
                && first.IPRelativeMemoryAddress == reference.Target
                && reference.Target != address && reference.LoadedPointer(Map.Image) == address,
            _ => false,
        };
        if (!loadsAddress) return false;

        var targetFullReg = firstIntArgRegister.GetFullRegister();
        while (decoder.IP < callSite)
        {
            decoder.Decode(out var ins);
            if (ins.IsInvalid || ins.Length == 0 || ins.FlowControl != FlowControl.Next)
                return false;
            var info = infoFactory.GetInfo(ins);
            foreach (var used in info.GetUsedRegisters())
            {
                if (used.Register.GetFullRegister() == targetFullReg
                    && used.Access is OpAccess.Write or OpAccess.CondWrite or OpAccess.ReadWrite or OpAccess.ReadCondWrite)
                    return false;
            }
        }
        if (decoder.IP != callSite) return false;
        decoder.Decode(out var callIns);
        return !callIns.IsInvalid && callIns.Mnemonic == Mnemonic.Call;
    }

    public static X64CodeScan Run(X64CodeMap map, Register? firstIntArgRegister = null)
    {
        var firstReg = firstIntArgRegister ?? (map.Image.Format == BinaryFormat.Pe64 ? Register.RCX : Register.RDI);
        var functions = map.Functions;
        var offsets = new int[functions.Count + 1];
        var shapes = new FunctionShape[functions.Count];
        var parts = new List<CodeRef>[functions.Count];
        var escaping = new List<(ulong, ulong)>[functions.Count];
        Parallel.For(0, functions.Count, new ParallelOptions { MaxDegreeOfParallelism = Environment.ProcessorCount }, i =>
        {
            var (list, shape, escapes) = ScanFunction(map, functions[i]);
            parts[i] = list;
            shapes[i] = shape;
            escaping[i] = escapes;
        });
        var total = 0;
        for (var i = 0; i < parts.Length; i++) { offsets[i] = total; total += parts[i].Count; }
        offsets[^1] = total;
        var refs = new CodeRef[total];
        for (var i = 0; i < parts.Length; i++) parts[i].CopyTo(refs, offsets[i]);
        return new(map, refs, offsets, shapes, escaping.Where(e => e is not null).SelectMany(e => e).ToList(), firstReg);
    }

    private static (List<CodeRef>, FunctionShape, List<(ulong, ulong)>) ScanFunction(X64CodeMap map, CodeFunction function)
    {
        var list = new List<CodeRef>();
        var escaping = new List<(ulong, ulong)>();
        int indirectCalls = 0, indirectJumps = 0, returns = 0;
        if (function.Region == CodeRegion.Plt) return (list, default, escaping);

        var infoFactory = new InstructionInfoFactory();
        var isPe = map.Image.Format == BinaryFormat.Pe64;
        var imageBase = map.Image.PreferredBase;
        void ScanSegment(ulong segStart, ulong segEnd)
        {
            var bytes = map.Slice(segStart, segEnd);
            if (bytes.IsEmpty) return;

            var reader = new ByteArrayCodeReader(bytes.ToArray());
            var decoder = Decoder.Create(64, reader, segStart);
            var end = segStart + (ulong)bytes.Length;
            var sawImageBase = false;

            while (decoder.IP < end)
            {
                decoder.Decode(out var ins);
                if (ins.IsInvalid || ins.Length == 0) break;
                var pc = ins.IP;

                // MSVC 常将 RVA 跳转表及字节索引表内嵌在函数尾部的 .pdata 范围内；发现指向函数尾部的内嵌表时截断线性扫描。
                if (isPe)
                {
                    if (ins.Mnemonic == Mnemonic.Lea && ins.IsIPRelativeMemoryOperand && ins.IPRelativeMemoryAddress == imageBase)
                        sawImageBase = true;
                    else if (sawImageBase && ins.MemoryBase != Register.None && ins.MemoryIndex != Register.None && ins.MemoryDisplSize >= 4)
                    {
                        var tableAddr = unchecked(imageBase + ins.MemoryDisplacement32);
                        if (tableAddr > ins.NextIP && tableAddr < end) end = tableAddr;
                    }
                }

                switch (ins.Mnemonic)
                {
                    case Mnemonic.Call:
                        if (ins.Op0Kind is IcedOpKind.NearBranch64 or IcedOpKind.NearBranch32 or IcedOpKind.NearBranch16)
                            list.Add(new(pc, ins.NearBranchTarget, RefKind.Call, 0));
                        else
                        {
                            indirectCalls++;
                            RecordIpRelativeMemory(ins, infoFactory, list);
                        }
                        continue;

                    case Mnemonic.Jmp:
                        if (ins.Op0Kind is IcedOpKind.NearBranch64 or IcedOpKind.NearBranch32 or IcedOpKind.NearBranch16)
                        {
                            var target = ins.NearBranchTarget;
                            if (!function.Contains(target))
                                list.Add(new(pc, target, RefKind.TailCall, 0));
                        }
                        else
                        {
                            indirectJumps++;
                            RecordIpRelativeMemory(ins, infoFactory, list);
                        }
                        continue;

                    case Mnemonic.Ret:
                        returns++;
                        continue;
                }

                if (ins.IsJccShortOrNear || ins.Mnemonic is Mnemonic.Jrcxz or Mnemonic.Jecxz)
                {
                    var target = ins.NearBranchTarget;
                    if (!function.Contains(target))
                    {
                        // x86_64 尾调用优化可直接用条件分支跳往另一函数入口，CfgBuilder 将其合成尾调用块。
                        if (map.IsEntry(target))
                            list.Add(new(pc, target, RefKind.TailCall, 0));
                        else
                            escaping.Add((pc, target));
                    }
                    continue;
                }

                if (ins.IsIPRelativeMemoryOperand)
                    RecordIpRelativeMemory(ins, infoFactory, list);
            }
        }

        ScanSegment(function.Start, function.End);
        foreach (var frag in function.Fragments) ScanSegment(frag.Start, frag.End);

        return (list, new(indirectCalls, indirectJumps, returns, escaping.Count), escaping);
    }

    private static void RecordIpRelativeMemory(in Instruction ins, InstructionInfoFactory infoFactory, List<CodeRef> list)
    {
        if (!ins.IsIPRelativeMemoryOperand) return;
        var target = ins.IPRelativeMemoryAddress;
        if (ins.Mnemonic == Mnemonic.Lea)
        {
            list.Add(new(ins.IP, target, RefKind.Address, 0));
            return;
        }
        var info = infoFactory.GetInfo(ins);
        var size = (byte)Math.Clamp(ins.MemorySize.GetSize(), 0, 255);
        for (var op = 0; op < ins.OpCount; op++)
        {
            if (ins.GetOpKind(op) != IcedOpKind.Memory) continue;
            var access = info.GetOpAccess(op);
            switch (access)
            {
                case OpAccess.Read or OpAccess.CondRead:
                    list.Add(new(ins.IP, target, RefKind.Load, size));
                    break;
                case OpAccess.Write or OpAccess.CondWrite:
                    list.Add(new(ins.IP, target, RefKind.Store, size));
                    break;
                case OpAccess.ReadWrite or OpAccess.ReadCondWrite:
                    list.Add(new(ins.IP, target, RefKind.Load, size));
                    list.Add(new(ins.IP, target, RefKind.Store, size));
                    break;
            }
            break;
        }
    }

    /// <summary>实际 CFG 的所有来路均给出同一地址时才返回该定址引用。</summary>
    public IReadOnlyList<CodeRef> FixedDataReferences(ulong entry) =>
        fixedReferences.GetOrAdd(entry, address => new(() => ResolveReferences(address))).Value;

    private CodeRef[] ResolveReferences(ulong entry)
    {
        if (Map.At(entry) is not { } range || range.Start != entry) return [];
        var machine = new X64Machine(new ImageView(Map.Image));
        var function = new CfgBuilder(machine, Map).Build(entry, range);
        // CFG 不完整时，即使当前已知前驱给出同一地址，也不能据此绑定访存。
        if (function.Problems.Count != 0 || function.UnresolvedIndirectJumps != 0) return [];
        var incoming = new EntryConstants(machine, entry);
        var result = new List<CodeRef>();
        foreach (var block in function.Blocks)
        {
            var state = new SymbolicState(machine.Convention, captureLoads: true);
            foreach (var statement in block.Statements)
            {
                var transfer = statement;
                foreach (var operand in ExprMap.Operands(statement))
                    foreach (var load in ExprMap.Walk(operand).OfType<Load>())
                    {
                        var reference = Add(load.Address, load.Width / 8, RefKind.Load, statement.Address);
                        // 只读重定位字可给出下一条解引用的实际地址。可写槽的内容仍是这次 load 的独立观察。
                        if (statement is Assign direct && ReferenceEquals(direct.Value, load) && reference?.LoadedPointer(Map.Image) is { } pointer)
                            transfer = direct with { Value = new Const(pointer, load.Width) };
                    }
                if (statement.MemoryWrite is { } write) Add(write.Address, write.Width / 8, RefKind.Store, statement.Address);
                else if (statement is OrderedAccess read) Add(read.Pointer, read.Width / 8, RefKind.Load, read.Address);
                else if (statement is Assign assign && assign.Target.Bank == Bank.Gpr && assign.Value.Width == 64
                    && IsRipRelativeLea(assign.Address))
                    Add(assign.Value, 0, RefKind.Address, assign.Address);
                state.Step(transfer);
            }

            CodeRef? Add(Expr address, int size, RefKind kind, ulong site)
            {
                var resolved = Fold.Simplify(ExprMap.Map(state.Eval(address),
                    e => e is Read register ? incoming.Resolve(register, block) : null));
                if (resolved is Const { Width: 64 } value)
                {
                    var reference = new CodeRef(site, value.Value, kind, checked((byte)size));
                    result.Add(reference);
                    return reference;
                }
                return null;
            }
        }
        return result.OrderBy(r => r.Site).ToArray();
    }

    private bool IsRipRelativeLea(ulong pc)
    {
        var slice = Map.Image.ReadUpTo(pc, 15);
        if (slice.IsEmpty) return false;
        var decoder = Decoder.Create(64, new ByteArrayCodeReader(slice.ToArray()), pc);
        decoder.Decode(out var ins);
        return !ins.IsInvalid && ins.Mnemonic == Mnemonic.Lea && ins.IsIPRelativeMemoryOperand;
    }
}
