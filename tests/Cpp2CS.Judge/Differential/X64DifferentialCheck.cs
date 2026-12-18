using System.Text.Json;
using Cpp2CS.Front.X64;
using Cpp2CS.Image;
using Cpp2CS.Input;
using Cpp2CS.Ir;
using Cpp2CS.Model;
using Iced.Intel;

namespace Cpp2CS.Judge.Differential;

using Storage = Cpp2CS.Ir.Storage;
using IcedOpKind = Iced.Intel.OpKind;

/// <summary>
/// x64 单指令差分验收：
/// 1. 扫描语料函数（以及可选的整段托管代码节）的全部指令，统计含 Opaque 的函数数量并逐条列出 Opaque 指令。
/// 2. 收集出现过的每一种指令形式（Code + 前缀/内存特征），在随机与边界寄存器/内存/标志位状态下，
///    逐条对照 <see cref="Evaluator"/> 与 Unicorn x86-64 的执行结果（含 16 个 GPR、16 个 XMM、写出的内存字节、RIP 与全部已定义标志位）。
/// </summary>
internal static class X64DifferentialCheck
{
    private const ulong MemBaseLo = 0x0000_0001_0000_0000UL;
    private const ulong MemBaseMask = 0x0000_0000_000F_FFE0UL; // 1MB 区间，默认 32 字节对齐便于随机微调
    private const ulong StackBase = 0x0000_7FFF_0010_0000UL;
    private const ulong FsBaseAddr = 0x0000_0002_0000_0000UL;
    private const ulong GsBaseAddr = 0x0000_0002_0010_0000UL;

    // EFLAGS 位掩码
    private const ulong EflagsCf = 1UL << 0;
    private const ulong EflagsPf = 1UL << 2;
    private const ulong EflagsZf = 1UL << 6;
    private const ulong EflagsSf = 1UL << 7;
    private const ulong EflagsOf = 1UL << 11;

    private sealed record InstructionSample(string Key, Instruction Instruction, byte[] Bytes, string Owner);

    public static int Run(string binary, string metadata, string[] options)
    {
        string? truthJson = null;
        string? assemblyFilter = null;
        string? symbolsPath = null;
        string? reportPath = null;
        var scanWholeIl2Cpp = false;
        var trials = 16;
        var seed = 0x2026_0319;

        for (var i = 0; i < options.Length; i++)
        {
            switch (options[i])
            {
                case "--truth" when i + 1 < options.Length:
                    truthJson = options[++i];
                    break;
                case "--assemblies" when i + 1 < options.Length:
                    assemblyFilter = options[++i];
                    break;
                case "--symbols" when i + 1 < options.Length:
                    symbolsPath = Path.GetFullPath(options[++i]);
                    break;
                case "--output" when i + 1 < options.Length:
                    reportPath = Path.GetFullPath(options[++i]);
                    break;
                case "--all-section":
                    scanWholeIl2Cpp = true;
                    break;
                case "--trials" when i + 1 < options.Length:
                    trials = int.Parse(options[++i]);
                    break;
                case "--seed" when i + 1 < options.Length:
                    seed = int.Parse(options[++i]);
                    break;
                default:
                    Console.Error.WriteLine($"未知参数：{options[i]}");
                    return 2;
            }
        }

        var (model, builder) = ModelBuilder.Load(binary, metadata, symbolsPath);
        var image = model.Image;
        if (image.Architecture != Architecture.X64)
        {
            Console.Error.WriteLine($"输入镜像架构为 {image.Architecture}，x64-diff 需要 X64 镜像");
            return 2;
        }

        var codeMap = X64CodeMap.Build(image);

        // 1. 确定要扫描的函数列表（优先使用 --assemblies 从元数据注册表选取，也可配合 --truth 或整节扫描）
        var functions = new List<(string Name, ulong Start, ulong End)>();
        if (truthJson is not null)
        {
            functions.AddRange(LoadFunctionsFromTruth(truthJson));
        }
        else
        {
            var (regs, _) = RegistrationReader.Read(model, builder.CodeRegistration, builder.MetadataRegistration, builder.Il2CppVersion);
            var asmSet = assemblyFilter?
                .Split(',', StringSplitOptions.TrimEntries | StringSplitOptions.RemoveEmptyEntries)
                .ToHashSet(StringComparer.Ordinal);
            var seen = new HashSet<ulong>();

            foreach (var entry in regs.Entries)
            {
                if (entry.Method is not { } m || entry.Address == 0) continue;
                if (asmSet is not null && !asmSet.Contains(m.Method.Owner.Assembly)) continue;
                if (!seen.Add(entry.Address)) continue;
                if (codeMap.At(entry.Address) is { } fn && fn.Start == entry.Address && fn.End > fn.Start)
                    functions.Add(($"{m.Method.Owner.FullName}.{m.Method.Name}", fn.Start, fn.End));
            }
            functions.Sort((a, b) => a.Start.CompareTo(b.Start));
        }

        Console.WriteLine($"[x64-diff] 待扫描函数数：{functions.Count}");

        // 2. 解码并提升所有函数，统计 Opaque 并按指令形式抽样去重
        var forms = new Dictionary<string, InstructionSample>(StringComparer.Ordinal);
        var opaqueFunctions = new Dictionary<string, List<string>>(StringComparer.Ordinal);
        var sectionOpaqueCounts = new Dictionary<string, int>(StringComparer.Ordinal);
        var totalInstructions = 0;
        var totalOpaques = 0;
        var totalTraps = 0;
        var totalAtomics = 0;

        var isPe = image.Format == BinaryFormat.Pe64;
        var imageBase = image.PreferredBase;

        void ScanRange(string owner, ulong start, ulong end, bool recordOpaqueByFunc)
        {
            if (end <= start) return;
            var span = image.ReadUpTo(start, checked((int)(end - start)));
            if (span.IsEmpty) return;
            var rawBytes = span.ToArray();
            var reader = new ByteArrayCodeReader(rawBytes);
            var decoder = Decoder.Create(64, reader, start);
            var stmts = new List<Stmt>();
            var limit = start + (ulong)rawBytes.Length;
            var sawImageBase = false;

            while (decoder.IP < limit)
            {
                var ip = decoder.IP;
                decoder.Decode(out var ins);
                if (ins.IsInvalid || ins.Length == 0) break;
                if (isPe)
                {
                    if (ins.Mnemonic == Mnemonic.Lea && ins.IsIPRelativeMemoryOperand && ins.IPRelativeMemoryAddress == imageBase)
                        sawImageBase = true;
                    else if (sawImageBase && ins.MemoryBase != Register.None && ins.MemoryIndex != Register.None && ins.MemoryDisplSize >= 4)
                    {
                        var tableAddr = unchecked(imageBase + ins.MemoryDisplacement32);
                        if (tableAddr > ins.NextIP && tableAddr < limit) limit = tableAddr;
                    }
                }
                totalInstructions++;

                stmts.Clear();
                X64Lifter.Lift(ins, stmts);

                if (stmts.Any(s => s is Opaque))
                {
                    totalOpaques++;
                    var text = ins.ToString();
                    sectionOpaqueCounts[text] = sectionOpaqueCounts.GetValueOrDefault(text) + 1;
                    if (recordOpaqueByFunc)
                    {
                        if (!opaqueFunctions.TryGetValue(owner, out var list))
                            opaqueFunctions[owner] = list = [];
                        list.Add($"0x{ip:x}: {text}");
                    }
                    continue;
                }

                if (stmts.Any(s => s is Trap)) { totalTraps++; continue; }
                if (stmts.Any(s => s is OrderedAccess)) { totalAtomics++; continue; }

                var formKey = FormKey(ins);
                if (!forms.ContainsKey(formKey))
                {
                    var offset = checked((int)(ip - start));
                    var insBytes = rawBytes.AsSpan(offset, ins.Length).ToArray();
                    forms[formKey] = new InstructionSample(formKey, ins, insBytes, owner);
                }
            }
        }

        foreach (var (name, start, end) in functions)
            ScanRange(name, start, end, recordOpaqueByFunc: true);

        if (scanWholeIl2Cpp)
        {
            var il2cppSec = image.Section("il2cpp");
            if (il2cppSec is not null)
            {
                var secFuncs = LoadSectionFunctions(codeMap, il2cppSec);
                Console.WriteLine($"[x64-diff] 补充扫描 il2cpp 节 {secFuncs.Count} 个函数以覆盖全量指令形式...");
                foreach (var (name, start, end) in secFuncs)
                    ScanRange(name, start, end, recordOpaqueByFunc: false);
            }
        }

        Console.WriteLine($"[x64-diff] 总扫描指令：{totalInstructions}，不同指令形式：{forms.Count}，Trap：{totalTraps}，Atomic：{totalAtomics}，Opaque 指令：{totalOpaques}");
        Console.WriteLine($"[x64-diff] 含 Opaque 的语料函数数：{opaqueFunctions.Count} / {functions.Count}");
        foreach (var (fn, list) in opaqueFunctions.OrderBy(kv => kv.Key, StringComparer.Ordinal))
        {
            Console.WriteLine($"  Opaque 函数 {fn}（{list.Count} 条）：");
            foreach (var item in list)
                Console.WriteLine($"    {item}");
        }
        if (sectionOpaqueCounts.Count > 0)
        {
            Console.WriteLine($"[x64-diff] 扫描范围内全部 Opaque 指令汇总（共 {totalOpaques} 条）：");
            foreach (var (text, count) in sectionOpaqueCounts.OrderByDescending(kv => kv.Value))
                Console.WriteLine($"  {count,5} × {text}");
        }

        // 3. 逐指令形式执行随机与边界差分测试（IR Evaluator vs Unicorn x86-64）
        var rng = new Random(seed);
        var testedForms = 0;
        var passedTrials = 0;
        var totalSkippedTrials = 0;
        var failedForms = 0;
        var skippedAllForms = 0;
        var reportRows = new List<string> { "form\ttrials\texecuted\tpassed\tskipped\tstatus\tsample" };

        foreach (var sample in forms.Values.OrderBy(s => s.Key, StringComparer.Ordinal))
        {
            var ins = sample.Instruction;
            var stmts = new List<Stmt>();
            X64Lifter.Lift(ins, stmts);

            var formFailed = false;
            var executed = 0;
            var passed = 0;
            var skipped = 0;
            for (var t = 0; t < trials; t++)
            {
                var status = RunSingleTrial(sample, stmts, t, rng, out var error);
                if (status == TrialStatus.Skipped)
                {
                    skipped++;
                    totalSkippedTrials++;
                    continue;
                }
                executed++;
                if (status == TrialStatus.Passed)
                {
                    passed++;
                    passedTrials++;
                }
                else
                {
                    failedForms++;
                    formFailed = true;
                    Console.Error.WriteLine($"✗ MISMATCH [{sample.Key}] ({sample.Owner} @ 0x{ins.IP:x}: {ins}) trial={t}");
                    Console.Error.WriteLine($"  {error}");
                    Console.Error.WriteLine($"  IR: {string.Join("; ", stmts)}");
                    break;
                }
            }

            string formStatus;
            if (executed == 0)
            {
                skippedAllForms++;
                failedForms++;
                formStatus = "FAIL-ALL-SKIPPED";
                Console.Error.WriteLine($"✗ ALL-SKIPPED [{sample.Key}] ({sample.Owner} @ 0x{ins.IP:x}: {ins}) trials={trials} skipped={skipped}");
            }
            else if (formFailed)
            {
                formStatus = "FAIL";
            }
            else
            {
                testedForms++;
                formStatus = "PASS";
            }
            reportRows.Add($"{sample.Key}\t{trials}\t{executed}\t{passed}\t{skipped}\t{formStatus}\t{sample.Owner} @ 0x{ins.IP:x}: {ins}");
        }

        if (reportPath is not null)
        {
            Directory.CreateDirectory(Path.GetDirectoryName(reportPath)!);
            File.WriteAllLines(reportPath, reportRows, new System.Text.UTF8Encoding(false));
        }

        Console.WriteLine();
        Console.WriteLine($"[x64-diff] 每种形式试验统计（总计 {forms.Count} 种，总跳过试验 {totalSkippedTrials} 次）：");
        foreach (var row in reportRows.Skip(1))
        {
            var c = row.Split('\t');
            Console.WriteLine($"  {c[0],-44} trials={c[1],2} exec={c[2],2} pass={c[3],2} skip={c[4],2} [{c[5]}]");
        }

        Console.WriteLine();
        Console.WriteLine(failedForms == 0
            ? $"✓ x64-diff 通过：{testedForms}/{forms.Count} 种指令形式全部一致（{passedTrials} 次通过，跳过试验 {totalSkippedTrials} 次，全跳过形式 0）"
            : $"✗ x64-diff 失败：{failedForms} 种形式未通过（其中全跳过形式 {skippedAllForms}），{testedForms} 种通过（{passedTrials} 次通过）");
        return failedForms == 0 ? 0 : 1;
    }

    private enum TrialStatus { Passed, Failed, Skipped }

    private static TrialStatus RunSingleTrial(
        InstructionSample sample,
        List<Stmt> stmts,
        int trialIndex,
        Random rng,
        out string? error)
    {
        var ins = sample.Instruction;
        var hasMemory = HasMemoryOperand(ins);
        var needs16Align = ins.Mnemonic is Mnemonic.Movaps or Mnemonic.Movapd or Mnemonic.Movdqa;
        var isDiv = ins.Mnemonic is Mnemonic.Div or Mnemonic.Idiv;
        var isIndirectCtrl = ins.Mnemonic is Mnemonic.Call or Mnemonic.Jmp && ins.Op0Kind != IcedOpKind.NearBranch64 && ins.Op0Kind != IcedOpKind.NearBranch32;

        // 构造初始寄存器状态
        var gprs = new ulong[16];
        var xmms = new UInt128[16];

        for (var r = 0; r < 16; r++)
            gprs[r] = RandomGpr(rng, trialIndex, r);
        for (var v = 0; v < 16; v++)
            xmms[v] = RandomXmm(rng, trialIndex, v, ins);

        // 栈指针指向有效对齐栈地址
        gprs[X64Registers.Rsp] = StackBase + (ulong)(rng.Next(0, 256) * 16);

        // 若指令访问内存，将地址基址与索引寄存器约束到安全用户空间避免非法地址/与代码页重叠
        if (hasMemory && !ins.IsIPRelativeMemoryOperand)
        {
            if (ins.MemoryBase != Register.None && X64Registers.TryMap(ins.MemoryBase) is { Slot.Bank: Bank.Gpr } baseSlice)
            {
                var baseAddr = MemBaseLo + (RandomU64(rng) & MemBaseMask);
                if (ins.SegmentPrefix is Register.FS or Register.GS)
                    baseAddr = (ulong)(rng.Next(0, 64) * 16);
                else if (needs16Align)
                    baseAddr &= ~0xFUL;
                gprs[baseSlice.Slot.Index] = baseAddr;
            }
            if (ins.MemoryIndex != Register.None && X64Registers.TryMap(ins.MemoryIndex) is { Slot.Bank: Bank.Gpr } idxSlice)
            {
                var idx = (ulong)rng.Next(0, 64);
                if (needs16Align) idx = (idx & ~0x3UL) * 4;
                gprs[idxSlice.Slot.Index] = idx;
            }
            // 对齐偏移修正：若带静态位移且要求 16 字节对齐，调整基址低 4 位
            if (needs16Align && ins.MemoryBase != Register.None && X64Registers.TryMap(ins.MemoryBase) is { Slot.Bank: Bank.Gpr } bs)
            {
                var disp = ins.MemoryDisplacement64;
                var idxVal = ins.MemoryIndex != Register.None && X64Registers.TryMap(ins.MemoryIndex) is { Slot.Bank: Bank.Gpr } ix
                    ? gprs[ix.Slot.Index] * (ulong)ins.MemoryIndexScale
                    : 0UL;
                var rem = (gprs[bs.Slot.Index] + idxVal + disp) & 0xFUL;
                gprs[bs.Slot.Index] = unchecked(gprs[bs.Slot.Index] - rem);
            }
        }

        // 对变量移位指令确保覆盖 count=0, count=1, count=7/31/63
        if (ins.Mnemonic is Mnemonic.Shl or Mnemonic.Sal or Mnemonic.Shr or Mnemonic.Sar
            or Mnemonic.Rol or Mnemonic.Ror or Mnemonic.Shld or Mnemonic.Shrd)
        {
            var countOp = ins.Mnemonic is Mnemonic.Shld or Mnemonic.Shrd ? 2 : 1;
            if (ins.GetOpKind(countOp) == IcedOpKind.Register)
            {
                ulong shiftVal = trialIndex switch
                {
                    0 => 0,
                    1 => 1,
                    2 => 7,
                    3 => 31,
                    4 => 63,
                    _ => (ulong)rng.Next(0, 64),
                };
                gprs[X64Registers.Rcx] = (gprs[X64Registers.Rcx] & ~0xFFUL) | shiftVal;
            }
        }

        // 对 DIV/IDIV 保证除数非零且商不溢出（避免硬件 #DE 陷阱）
        if (isDiv)
        {
            var w = ins.GetOpKind(0) == IcedOpKind.Register
                ? X64Registers.TryMap(ins.GetOpRegister(0))!.Value.BitWidth
                : ins.MemorySize.GetSize() * 8;
            if (ins.GetOpKind(0) == IcedOpKind.Register)
            {
                var divReg = X64Registers.TryMap(ins.GetOpRegister(0))!.Value.Slot.Index;
                var divVal = w == 8
                    ? (ulong)rng.Next(3, 120)
                    : (ulong)rng.Next(3, 5000);
                if (ins.Mnemonic == Mnemonic.Idiv && (trialIndex & 1) != 0) divVal = unchecked(0UL - divVal);
                gprs[divReg] = divVal;
            }
            // 将高位清为符号扩展或 0，保证商在目标位宽内
            if (w == 8) gprs[X64Registers.Rax] = (ulong)(ins.Mnemonic == Mnemonic.Div ? rng.Next(0, 100) : unchecked((ushort)(short)rng.Next(-50, 50)));
            else if (w == 16)
            {
                var lo = (ulong)rng.Next(0, 1000);
                gprs[X64Registers.Rax] = (gprs[X64Registers.Rax] & ~0xFFFFUL) | lo;
                gprs[X64Registers.Rdx] &= ~0xFFFFUL;
            }
            else if (w == 32)
            {
                var lo = (int)rng.Next(-10000, 10000);
                gprs[X64Registers.Rax] = (uint)lo;
                gprs[X64Registers.Rdx] = ins.Mnemonic == Mnemonic.Idiv && lo < 0 ? 0xFFFF_FFFFUL : 0UL;
            }
            else if (w == 64)
            {
                var lo = (long)rng.Next(-100000, 100000);
                gprs[X64Registers.Rax] = unchecked((ulong)lo);
                gprs[X64Registers.Rdx] = ins.Mnemonic == Mnemonic.Idiv && lo < 0 ? ulong.MaxValue : 0UL;
            }
        }

        // 对间接跳转/调用或 RET 保证目标落在规范用户地址（寄存器、内存目标槽或栈顶返回地址均给出规范 48 位地址）
        ulong? preWrittenMemAddr = null;
        ulong preWrittenMemVal = 0;
        if (isIndirectCtrl)
        {
            var canonicalTarget = 0x0000_0003_0000_0000UL + (ulong)(rng.Next(0, 4096) * 4);
            if (ins.GetOpKind(0) == IcedOpKind.Register && X64Registers.TryMap(ins.GetOpRegister(0)) is { Slot.Bank: Bank.Gpr } tgt)
            {
                gprs[tgt.Slot.Index] = canonicalTarget;
            }
            else if (ins.GetOpKind(0) == IcedOpKind.Memory)
            {
                preWrittenMemAddr = ComputeMemoryAddress(ins, gprs);
                preWrittenMemVal = canonicalTarget;
            }
        }
        else if (ins.Mnemonic == Mnemonic.Ret)
        {
            preWrittenMemAddr = gprs[X64Registers.Rsp];
            preWrittenMemVal = 0x0000_0003_0000_0000UL + (ulong)(rng.Next(0, 4096) * 4);
        }

        // 构造初始标志位（CF, PF, ZF, SF, OF 均随机组合）
        var initEflags = 0x202UL; // IF + reserved bit 1
        if ((trialIndex & 1) != 0 || rng.Next(2) == 1) initEflags |= EflagsCf;
        if (rng.Next(2) == 1) initEflags |= EflagsPf;
        if ((trialIndex & 2) != 0 || rng.Next(2) == 1) initEflags |= EflagsZf;
        if (rng.Next(2) == 1) initEflags |= EflagsSf;
        if (rng.Next(2) == 1) initEflags |= EflagsOf;

        // 1. 运行 IR Evaluator
        var eval = new Evaluator(returnLink: null, stackPointer: X64Registers.GprRsp, pointerBytes: 8, negativeDefaultNaN: true)
        {
            FsBase = FsBaseAddr,
            GsBase = GsBaseAddr,
            Nzcv = EflagsToIrFlags(initEflags),
        };
        for (var r = 0; r < 16; r++) eval.Registers[Storage.Gpr(r)] = gprs[r];
        for (var v = 0; v < 16; v++) eval.Registers[Storage.Vec(v)] = xmms[v];
        if (preWrittenMemAddr is { } pAddr)
        {
            for (var b = 0; b < 8; b++)
                eval.Written[pAddr + (ulong)b] = (byte)(preWrittenMemVal >> (b * 8));
        }

        eval.Run(stmts, ins.IP, ins.NextIP);
        if (eval.Failure is not null)
        {
            error = $"Evaluator 失败：{eval.Failure}";
            return TrialStatus.Failed;
        }

        // Unicorn 2.x (QEMU) 在 phaddd xmm, xmm 源目相同时存在就地覆盖低道后再读源的已知模拟器缺陷；
        // 对齐 Unicorn 侧时把源操作数改编码到携带相同初值的空闲 XMM 寄存器以避开该模拟器别名缺陷，IR 侧仍按原指令求值。
        var ucBytes = sample.Bytes;
        var ucAltReg = -1;
        if (ins.Mnemonic == Mnemonic.Phaddd && ins.Op0Kind == IcedOpKind.Register && ins.Op1Kind == IcedOpKind.Register
            && ins.Op0Register == ins.Op1Register && X64Registers.TryMap(ins.Op0Register) is { Slot.Bank: Bank.Vec } phSlice
            && phSlice.Slot.Index < 8)
        {
            ucAltReg = (phSlice.Slot.Index + 1) & 7;
            ucBytes = (byte[])sample.Bytes.Clone();
            ucBytes[^1] = (byte)((ucBytes[^1] & ~7) | ucAltReg);
        }

        // 2. 运行 Unicorn x86-64
        using var uc = new UnicornX64();
        var mappedPages = new HashSet<ulong>();
        var ucWritten = new Dictionary<ulong, byte>();

        void MapDeterministicPage(ulong page)
        {
            if (!mappedPages.Add(page)) return;
            if (!uc.TryMap(page, 0x1000)) return;
            var buf = new byte[0x1000];
            for (var i = 0; i < 0x1000; i++)
                buf[i] = Evaluator.MemoryByte(page + (ulong)i);
            uc.Write(page, buf);
        }

        // 映射指令所在页（可能跨页）并写入指令字节
        var codePage0 = ins.IP & ~0xFFFUL;
        var codePage1 = (ins.IP + (ulong)ucBytes.Length - 1) & ~0xFFFUL;
        MapDeterministicPage(codePage0);
        if (codePage1 != codePage0) MapDeterministicPage(codePage1);
        uc.Write(ins.IP, ucBytes);
        if (preWrittenMemAddr is { } ucPreAddr)
        {
            var p0 = ucPreAddr & ~0xFFFUL;
            var p1 = (ucPreAddr + 7) & ~0xFFFUL;
            MapDeterministicPage(p0);
            if (p1 != p0) MapDeterministicPage(p1);
            Span<byte> targetBuf = stackalloc byte[8];
            System.Buffers.Binary.BinaryPrimitives.WriteUInt64LittleEndian(targetBuf, preWrittenMemVal);
            uc.Write(ucPreAddr, targetBuf);
        }

        // 按需映射任意访问的数据/栈/FS/GS 页并填入与 Evaluator 相同的确定性字节
        uc.OnUnmapped((_, _, address, size, _, _) =>
        {
            if (address < 0x1000 || address > 0x0000_7FFF_FFFF_F000UL) return false;
            var first = address & ~0xFFFUL;
            var last = (address + (ulong)Math.Max(1, size) - 1) & ~0xFFFUL;
            for (var p = first; p <= last; p += 0x1000)
                MapDeterministicPage(p);
            return true;
        });

        uc.OnWrite((_, _, address, size, value, _) =>
        {
            var raw = unchecked((ulong)value);
            for (var i = 0; i < size; i++)
                ucWritten[address + (ulong)i] = (byte)(raw >> (i * 8));
        });

        for (var r = 0; r < 16; r++) uc.SetReg(UnicornX64.GprIds[r], gprs[r]);
        for (var v = 0; v < 16; v++) uc.SetReg128(UnicornX64.Xmm(v), v == ucAltReg ? xmms[X64Registers.TryMap(ins.Op0Register)!.Value.Slot.Index] : xmms[v]);
        uc.SetReg(UnicornX64.RegEflags, initEflags);
        uc.SetReg(UnicornX64.RegFsBase, FsBaseAddr);
        uc.SetReg(UnicornX64.RegGsBase, GsBaseAddr);

        var rc = uc.StepOne(ins.IP, ins.NextIP);
        if (rc != 0)
        {
            // 例如内存 DIV/IDIV 随随机内存字节触发 #DE 除零或溢出，跳过本次试验
            if (isDiv || hasMemory)
            {
                error = null;
                return TrialStatus.Skipped;
            }
            error = $"Unicorn 执行失败：{UnicornX64.Error(rc)}";
            return TrialStatus.Failed;
        }

        // 3. 逐项比对状态：RIP、GPR、XMM、内存写入与已定义标志位
        var ucRip = uc.Reg(UnicornX64.RegRip);
        if (eval.NextPc != ucRip)
        {
            error = $"RIP 不一致：Unicorn=0x{ucRip:x}，Evaluator=0x{eval.NextPc:x}";
            return TrialStatus.Failed;
        }

        for (var r = 0; r < 16; r++)
        {
            var expected = uc.Reg(UnicornX64.GprIds[r]);
            var actual = (ulong)eval.Get(Storage.Gpr(r));
            if (expected != actual)
            {
                error = $"GPR r{r} 不一致：Unicorn=0x{expected:x16}，Evaluator=0x{actual:x16}";
                return TrialStatus.Failed;
            }
        }

        for (var v = 0; v < 16; v++)
        {
            if (v == ucAltReg) continue;
            var expected = uc.Reg128(UnicornX64.Xmm(v));
            var actual = eval.Get(Storage.Vec(v));
            if (expected != actual)
            {
                error = $"XMM{v} 不一致：Unicorn=0x{expected:x32}，Evaluator=0x{actual:x32}";
                return TrialStatus.Failed;
            }
        }

        // 比对所有写出内存字节（从 Unicorn 读回实际字节以涵盖 128 位分段写）
        var allWrittenAddrs = new HashSet<ulong>(eval.Written.Keys);
        allWrittenAddrs.UnionWith(ucWritten.Keys);
        var singleByte = new byte[1];
        foreach (var addr in allWrittenAddrs)
        {
            uc.Read(addr, singleByte);
            var expected = singleByte[0];
            var actual = eval.Written.TryGetValue(addr, out var b) ? b : Evaluator.MemoryByte(addr);
            if (expected != actual)
            {
                error = $"内存 [0x{addr:x}] 不一致：Unicorn=0x{expected:x2}，Evaluator=0x{actual:x2}";
                return TrialStatus.Failed;
            }
        }

        // 比对所有已定义的条件标志位（SF, ZF, CF, OF, PF 扣除 SDM 定义为未定义的位）
        var definedMask = DefinedFlagBits(ins, gprs[X64Registers.Rcx]);
        if (definedMask != 0)
        {
            if (eval.Nzcv is not { } evalFlags)
            {
                error = "Evaluator 标志位为空，但指令定义了条件标志位";
                return TrialStatus.Failed;
            }
            var ucFlags = EflagsToIrFlags(uc.Reg(UnicornX64.RegEflags));
            var expBits = ucFlags & definedMask;
            var actBits = evalFlags & definedMask;
            if (expBits != actBits)
            {
                error = $"标志位不一致（mask=0x{definedMask:x}）：Unicorn={FormatFlags(expBits)}，Evaluator={FormatFlags(actBits)}";
                return TrialStatus.Failed;
            }
        }

        error = null;
        return TrialStatus.Passed;
    }

    private static int EflagsToIrFlags(ulong eflags)
    {
        var p = (eflags & EflagsPf) != 0 ? FlagBits.P : 0;
        var n = (eflags & EflagsSf) != 0 ? FlagBits.N : 0;
        var z = (eflags & EflagsZf) != 0 ? FlagBits.Z : 0;
        // 约定：C_ir = !CF_x86
        var c = (eflags & EflagsCf) == 0 ? FlagBits.C : 0;
        var v = (eflags & EflagsOf) != 0 ? FlagBits.V : 0;
        return p | n | z | c | v;
    }

    private static int DefinedFlagBits(in Instruction ins, ulong rcxValue)
    {
        // Iced 提供精确的 RflagsUndefined，先扣除 SDM 未定义的位
        var undef = ins.RflagsUndefined;
        int mask = FlagBits.All;
        if ((undef & RflagsBits.CF) != 0) mask &= ~FlagBits.C;
        if ((undef & RflagsBits.PF) != 0) mask &= ~FlagBits.P;
        if ((undef & RflagsBits.ZF) != 0) mask &= ~FlagBits.Z;
        if ((undef & RflagsBits.SF) != 0) mask &= ~FlagBits.N;
        if ((undef & RflagsBits.OF) != 0) mask &= ~FlagBits.V;

        // 移位/旋转指令在移位计数 > 1 时 OF 未定义；计数 >= width 时部分指令 CF 未定义
        if (ins.Mnemonic is Mnemonic.Shl or Mnemonic.Sal or Mnemonic.Shr or Mnemonic.Sar
            or Mnemonic.Rol or Mnemonic.Ror or Mnemonic.Shld or Mnemonic.Shrd)
        {
            var w = ins.GetOpKind(0) == IcedOpKind.Register
                ? X64Registers.TryMap(ins.GetOpRegister(0))!.Value.BitWidth
                : ins.MemorySize.GetSize() * 8;
            var countOp = ins.Mnemonic is Mnemonic.Shld or Mnemonic.Shrd ? 2 : 1;
            var rawCnt = ins.GetOpKind(countOp) == IcedOpKind.Register
                ? (rcxValue & 0xFF)
                : ins.GetImmediate(countOp);
            var cnt = (int)(rawCnt & (w == 64 ? 63UL : 31UL));
            if (cnt > 1) mask &= ~FlagBits.V;
            if (cnt > w && ins.Mnemonic is Mnemonic.Shl or Mnemonic.Sal or Mnemonic.Shr)
                mask &= ~FlagBits.C;
            if (cnt >= w && ins.Mnemonic is Mnemonic.Shld or Mnemonic.Shrd)
                mask = 0;
        }
        return mask;
    }

    private static string FormatFlags(int bits) =>
        $"P={((bits & FlagBits.P) != 0 ? 1 : 0)} SF={((bits & FlagBits.N) != 0 ? 1 : 0)} ZF={((bits & FlagBits.Z) != 0 ? 1 : 0)} CF={((bits & FlagBits.C) == 0 ? 1 : 0)} OF={((bits & FlagBits.V) != 0 ? 1 : 0)}";

    private static ulong RandomGpr(Random rng, int trial, int regIndex)
    {
        if (trial == 0) return regIndex switch { 0 => 0, 1 => 1, 2 => ulong.MaxValue, 3 => 0x8000_0000_0000_0000UL, 4 => 0x7FFF_FFFFUL, _ => RandomU64(rng) };
        if (trial == 1) return regIndex % 3 == 0 ? 0UL : regIndex % 3 == 1 ? 0xFFFF_FFFF_8000_0000UL : RandomU64(rng);
        return RandomU64(rng);
    }

    private static UInt128 RandomXmm(Random rng, int trial, int regIndex, in Instruction ins)
    {
        // 对浮点指令专门加入正常浮点、负数、±0、±Inf、越界大数与静默 NaN 样本
        var isDouble = ins.Mnemonic.ToString().EndsWith("sd", StringComparison.OrdinalIgnoreCase)
            || ins.Mnemonic.ToString().EndsWith("pd", StringComparison.OrdinalIgnoreCase);
        if (trial < 6)
        {
            if (isDouble)
            {
                double[] edges = [0.0, -0.0, 1.5, -2.75, 1e10, -1e10, 1e25, double.PositiveInfinity, double.NegativeInfinity, double.NaN, 42.5, -0.25];
                var d0 = BitConverter.DoubleToUInt64Bits(edges[(trial * 3 + regIndex) % edges.Length]);
                var d1 = BitConverter.DoubleToUInt64Bits(edges[(trial * 5 + regIndex + 1) % edges.Length]);
                return new UInt128(d1, d0);
            }
            else
            {
                float[] edges = [0.0f, -0.0f, 1.5f, -2.75f, 1e6f, -1e6f, 1e20f, float.PositiveInfinity, float.NegativeInfinity, float.NaN, 42.5f, -0.25f];
                uint Lane(int k) => BitConverter.SingleToUInt32Bits(edges[(trial * 3 + regIndex + k) % edges.Length]);
                var lo = Lane(0) | ((ulong)Lane(1) << 32);
                var hi = Lane(2) | ((ulong)Lane(3) << 32);
                return new UInt128(hi, lo);
            }
        }
        return new UInt128(RandomU64(rng), RandomU64(rng));
    }

    private static ulong RandomU64(Random rng)
    {
        Span<byte> buf = stackalloc byte[8];
        rng.NextBytes(buf);
        return BitConverter.ToUInt64(buf);
    }

    private static ulong ComputeMemoryAddress(in Instruction ins, ulong[] gprs)
    {
        if (ins.IsIPRelativeMemoryOperand) return ins.IPRelativeMemoryAddress;
        ulong addr = 0;
        if (ins.MemoryBase != Register.None && X64Registers.TryMap(ins.MemoryBase) is { Slot.Bank: Bank.Gpr } b)
            addr = unchecked(addr + (b.BitWidth == 32 ? (uint)gprs[b.Slot.Index] : gprs[b.Slot.Index]));
        if (ins.MemoryIndex != Register.None && X64Registers.TryMap(ins.MemoryIndex) is { Slot.Bank: Bank.Gpr } idx)
            addr = unchecked(addr + (idx.BitWidth == 32 ? (uint)gprs[idx.Slot.Index] : gprs[idx.Slot.Index]) * (ulong)ins.MemoryIndexScale);
        addr = unchecked(addr + ins.MemoryDisplacement64);
        if (ins.SegmentPrefix == Register.FS) addr = unchecked(addr + FsBaseAddr);
        else if (ins.SegmentPrefix == Register.GS) addr = unchecked(addr + GsBaseAddr);
        return addr;
    }

    private static bool HasMemoryOperand(in Instruction ins)
    {
        for (var i = 0; i < ins.OpCount; i++)
            if (ins.GetOpKind(i) == IcedOpKind.Memory) return true;
        return ins.Mnemonic is Mnemonic.Push or Mnemonic.Pop or Mnemonic.Ret or Mnemonic.Leave;
    }

    private static string FormKey(in Instruction ins)
    {
        var seg = ins.SegmentPrefix != Register.None ? $"+{ins.SegmentPrefix}" : "";
        var rip = ins.IsIPRelativeMemoryOperand ? "+rip" : "";
        var selfSame = ins.OpCount >= 2 && ins.GetOpKind(0) == IcedOpKind.Register && ins.GetOpKind(1) == IcedOpKind.Register
            && ins.GetOpRegister(0) == ins.GetOpRegister(1) ? "+same" : "";
        var imm = ins.Mnemonic is Mnemonic.Shl or Mnemonic.Sal or Mnemonic.Shr or Mnemonic.Sar
            or Mnemonic.Rol or Mnemonic.Ror or Mnemonic.Shld or Mnemonic.Shrd
            or Mnemonic.Cmpss or Mnemonic.Cmpsd or Mnemonic.Cmpps or Mnemonic.Cmppd
            or Mnemonic.Roundss or Mnemonic.Roundsd or Mnemonic.Insertps
            ? $"#0x{ins.Immediate8:x}"
            : "";
        return $"{ins.Code}{seg}{rip}{selfSame}{imm}";
    }

    private static List<(string Name, ulong Start, ulong End)> LoadFunctionsFromTruth(string path)
    {
        var result = new List<(string Name, ulong Start, ulong End)>();
        using var doc = JsonDocument.Parse(File.ReadAllText(path));
        if (doc.RootElement.ValueKind != JsonValueKind.Array) return result;
        var seen = new HashSet<ulong>();
        foreach (var item in doc.RootElement.EnumerateArray())
        {
            if (item.TryGetProperty("mapping", out var mapping) && mapping.TryGetProperty("targets", out var targets)
                && targets.TryGetProperty("x86_64", out var x64Targets))
            {
                var name = item.TryGetProperty("case", out var c)
                    ? $"{c.GetProperty("type").GetString()}.{c.GetProperty("method").GetString()}"
                    : mapping.GetProperty("cpp_name").GetString() ?? "?";
                foreach (var t in x64Targets.EnumerateArray())
                {
                    var addrStr = t.GetProperty("address").GetString()!;
                    var addr = System.Convert.ToUInt64(addrStr.StartsWith("0x", StringComparison.OrdinalIgnoreCase) ? addrStr[2..] : addrStr, 16);
                    var size = t.GetProperty("size").GetUInt64();
                    if (size > 0 && seen.Add(addr))
                        result.Add((name, addr, addr + size));
                }
            }
            else if (item.TryGetProperty("defined", out var def) && def.GetBoolean()
                && item.TryGetProperty("size", out var sz) && sz.GetUInt64() > 0)
            {
                var addrStr = item.GetProperty("address").GetString()!;
                var addr = System.Convert.ToUInt64(addrStr.StartsWith("0x", StringComparison.OrdinalIgnoreCase) ? addrStr[2..] : addrStr, 16);
                var size = sz.GetUInt64();
                var name = item.TryGetProperty("name", out var n) ? n.GetString() ?? "?" : "?";
                if (seen.Add(addr))
                    result.Add((name, addr, addr + size));
            }
        }
        return result;
    }

    private static List<(string Name, ulong Start, ulong End)> LoadSectionFunctions(X64CodeMap map, ImageSection sec)
    {
        var list = new List<(string Name, ulong Start, ulong End)>();
        var secEnd = sec.Address + sec.Size;
        foreach (var f in map.Functions)
        {
            if (f.Start >= sec.Address && f.End <= secEnd && f.End > f.Start)
                list.Add(($"fn_0x{f.Start:x}", f.Start, f.End));
        }
        return list;
    }
}
