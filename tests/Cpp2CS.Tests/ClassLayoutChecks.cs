using System.Buffers.Binary;
using Cpp2CS.Facts;
using Cpp2CS.Front.X64;
using Cpp2CS.Input;
using Cpp2CS.Ir;
using Cpp2CS.Machine.Flow;

namespace Cpp2CS.Tests;

/// <summary>按代码核对运行时结构布局：读出了哪些偏移、与哪张表相符，以及不支持的元数据在解析之前拒绝。</summary>
internal static class ClassLayoutChecks
{
    private const ulong Entry = 0x1000, Klass = 0x9000, Literal = 0x9008;

    /// <summary>两个内容相同的函数，前一个属于托管代码，后一个属于运行时；每个函数开头的指令取得指针。</summary>
    private sealed class Code(byte[] body, bool x64, params CodeRef[] references) : ICodeMap, ICodeScan, IMachine
    {
        private readonly byte[] bytes = [.. body, .. body];
        public ImageDocument Image { get; } = RuleCheckModel.Build(false).Model.Image;
        public IReadOnlyList<CodeFunction> Functions { get; } =
        [
            new(Entry, Entry + (ulong)body.Length, CodeRegion.Managed, default),
            new(Entry + (ulong)body.Length, Entry + 2 * (ulong)body.Length, CodeRegion.Runtime, default),
        ];
        public IReadOnlyList<(ImageSection Section, ReadOnlyMemory<byte> Bytes)> CodeSections => [];
        public IReadOnlyDictionary<ulong, ErratumPatch> Patches => new Dictionary<ulong, ErratumPatch>();
        public IReadOnlyList<CodeGap> Gaps => [];
        public IReadOnlyList<string> FdeSkipped => [];
        public IReadOnlyDictionary<ulong, string> ReferencedWithoutFde => new Dictionary<ulong, string>();
        public int IndexOf(ulong address) => -1;
        public CodeFunction? At(ulong address) => null;
        public bool IsEntry(ulong address) => false;
        public int EntryIndex(ulong address) => -1;
        public uint? Word(ulong pc) => null;
        public CodeRegion RegionOf(ulong address) => CodeRegion.Other;

        public ICodeMap Map => this;
        public IReadOnlyList<CodeRef> All => [];
        public IReadOnlyList<(ulong Site, ulong Target)> EscapingConditionals => [];
        public ReadOnlySpan<CodeRef> Of(int function) => references.Select(r => r with { Site = Functions[function].Start }).ToArray();
        public FunctionShape ShapeOf(int function) => new(0, 0, 1, 0);

        public Architecture Architecture => x64 ? Architecture.X64 : Architecture.Arm64;
        public CallingConvention Convention { get; } = Arm64Machine.CreateConvention();
        public IExceptionContract Exceptions { get; } = new StandardExceptionContract(new ExceptionEntryAbi(Storage.Gpr(0), null));
        public IStackGuardContract StackGuard => NullStackGuardContract.Instance;
        public bool HasGlobalDataReference(ulong start, ulong end) => false;
        public int Lift(ulong address, List<Stmt> output)
        {
            var rest = bytes.AsSpan((int)(address - Entry));
            if (x64) return X64Lifter.Lift(address, rest, output);
            Arm64Lifter.Lift(address, BinaryPrimitives.ReadUInt32LittleEndian(rest), output);
            return 4;
        }
    }

    public static void Run(Assertions check)
    {
        Reads(check);
        Tables(check);
        Metadata(check);
    }

    private static Dictionary<(long, int), int> Collect(byte[] body, bool x64, params CodeRef[] references) => new(Evidence(body, x64, references).Reads);

    private static ClassLayoutEvidence Evidence(byte[] body, bool x64, params CodeRef[] references)
    {
        var code = new Code(body, x64, references);
        UsageSlot Slot(ulong address, UsageKind kind) => new(address, new Usage(kind, 0, "test"), 1, 0);
        var usages = new UsageSlots
        {
            Slots = new Dictionary<ulong, UsageSlot> { [Klass] = Slot(Klass, UsageKind.TypeInfo), [Literal] = Slot(Literal, UsageKind.StringLiteral) },
            UnreferencedDecodable = new Dictionary<ulong, Usage>(), SlotAddressBeforeCall = new Dictionary<ulong, int>(),
        };
        return ClassLayoutEvidence.Collect(code, code, usages, code);
    }

    private static void Reads(Assertions check)
    {
        static uint Ldr(int t, int n, int offset) => 0xF9400000u | (uint)(offset / 8) << 10 | (uint)n << 5 | (uint)t;
        static uint LdrW(int t, int n, int offset) => 0xB9400000u | (uint)(offset / 4) << 10 | (uint)n << 5 | (uint)t;
        static uint LdrB(int t, int n, int offset) => 0x39400000u | (uint)offset << 10 | (uint)n << 5 | (uint)t;
        static uint Add(int d, int n, int offset) => 0x91000000u | (uint)offset << 10 | (uint)n << 5 | (uint)d;
        static uint Mov(int d, int m) => 0xAA0003E0u | (uint)m << 16 | (uint)d;
        const uint skipIfNonzero = 0x35000049, call = 0x94000001;
        var load = new CodeRef(0, Klass, RefKind.Load, 8);
        var address = new CodeRef(0, Klass, RefKind.Address, 0);
        void Arm(string name, CodeRef reference, uint[] words, params ((long, int) Read, int Count)[] expected)
        {
            var body = words.SelectMany(BitConverter.GetBytes).ToArray();
            var actual = Collect(body, false, reference);
            check.True(actual.Count == expected.Length && expected.All(e => actual.GetValueOrDefault(e.Read) == e.Count),
                $"ARM64 {name}：{string.Join("、", actual.Select(r => $"{r.Key}={r.Value}"))}");
        }
        Arm("类初始化检查只计托管代码的一处", load, [Ldr(0, 8, 0), LdrW(9, 0, 0xE0), skipIfNonzero, call], ((0xE0, 4), 1));
        Arm("不跳转的一侧继续看", load, [Ldr(0, 8, 0), LdrW(9, 0, 0xE0), skipIfNonzero, LdrB(10, 0, 0x130)], ((0xE0, 4), 1), ((0x130, 1), 1));
        Arm("先取得槽位地址再读出指针", address, [Add(21, 21, 0x10), Ldr(0, 21, 0), LdrW(8, 0, 0xE0)], ((0xE0, 4), 1));
        Arm("从槽位地址读相邻的槽位不是类指针", address, [Add(21, 21, 0x10), Ldr(0, 21, 8), LdrW(8, 0, 0xE0)]);
        Arm("先算出字段地址再读", load, [Ldr(0, 8, 0), Add(8, 0, 0x130), LdrB(9, 8, 0)], ((0x130, 1), 1));
        Arm("经寄存器复制读", load, [Ldr(0, 8, 0), Mov(19, 0), Mov(0, 1), Ldr(9, 19, 0xB8)], ((0xB8, 8), 1));
        Arm("寄存器改写之后不再是类指针", load, [Ldr(0, 8, 0), Mov(0, 1), LdrW(9, 0, 0xE0)]);
        Arm("调用之后不再跟踪", load, [Ldr(19, 8, 0), call, LdrW(9, 19, 0xE0)]);
        Arm("字符串槽位里不是类指针", load with { Target = Literal }, [Ldr(0, 8, 0), LdrW(9, 0, 0xE0)]);

        byte[] x64 =
        [
            0x48, 0x8B, 0x0D, 0, 0, 0, 0,                   // mov rcx, [rip+槽位]
            0x83, 0xB9, 0xE4, 0, 0, 0, 0,                   // cmp dword ptr [rcx+0E4h], 0
            0x75, 0x05,                                     // jne
            0x0F, 0xB6, 0x81, 0x30, 0x01, 0, 0,             // movzx eax, byte ptr [rcx+130h]
            0x48, 0x8B, 0x81, 0xB8, 0, 0, 0,                // mov rax, [rcx+0B8h]
            0xE8, 0, 0, 0, 0,                               // call
            0x48, 0x8B, 0x81, 0x40, 0, 0, 0,                // mov rax, [rcx+40h]
        ];
        var reads = Collect(x64, true, load);
        check.True(reads.Count == 3 && reads.GetValueOrDefault((0xE4, 4)) == 1 && reads.GetValueOrDefault((0x130, 1)) == 1 && reads.GetValueOrDefault((0xB8, 8)) == 1,
            $"x64 按宽度读出三个字段，调用之后停止：{string.Join("、", reads.Select(r => $"{r.Key}={r.Value}"))}");

        // 位域里的一位：直接测，或先扩展到整个寄存器再与。
        static uint TestBit(int t, int bit) => 0x36000000u | (uint)bit << 19 | 2u << 5 | (uint)t;
        static uint AndOne(int d, int n) => 0x12000000u | (uint)n << 5 | (uint)d;
        IReadOnlyDictionary<(long, int), int> Tested(params uint[] words) => Evidence(words.SelectMany(BitConverter.GetBytes).ToArray(), false, load).Bits ?? new Dictionary<(long, int), int>();
        check.True(Tested(Ldr(0, 8, 0), LdrB(9, 0, 0x133), AndOne(10, 9)) is { Count: 1 } one && one.GetValueOrDefault((0x133, 1)) == 1, "ARM64 与一个常量");
        check.True(Tested(Ldr(0, 8, 0), LdrB(9, 0, 0x133), TestBit(9, 2)).Keys.All(k => k == (0x133, 4)), "ARM64 测一位");
        check.Equal(0, Tested(Ldr(0, 8, 0), LdrB(9, 0, 0x133), Mov(9, 1), AndOne(10, 9)).Count, "寄存器改写之后不再是读出的字节");
    }

    private static void Tables(Assertions check)
    {
        static ClassLayoutEvidence Evidence(int finished, int depth, int statics = 0xB8) =>
            new(new Dictionary<(long, int), int> { [(finished, 4)] = 10, [(depth, 1)] = 10, [(statics, 8)] = 10 });
        foreach (var abi in new[] { TargetAbi.Itanium, TargetAbi.Msvc })
        {
            var older = RuntimeLayoutTable.Get("2021.3", abi);
            var current = RuntimeLayoutTable.Get("2022.3", abi);
            check.Equal(0, Evidence(0xE0, 0x12C).Conflicts(older).Count, $"{abi} 2021.3 的读取与自己的表相符");
            check.Equal(0, Evidence(0xE0, 0x130).Conflicts(current).Count, $"{abi} 2022.3 的读取与自己的表相符");
            check.True(Evidence(0xE0, 0x12C).Conflicts(current) is [var depth] && depth.Contains("typeHierarchyDepth（+0x130）") && depth.Contains("+0x12c（10 处）"),
                $"{abi} 注册表较新、类结构仍是旧布局时指出继承层数的位置");
            check.True(Evidence(0xE4, 0x130).Conflicts(current) is [var finished] && finished.Contains("cctor_finished_or_no_cctor（+0xe0）") && finished.Contains("+0xe4（10 处）"),
                $"{abi} 类初始化标志后移时指出它的位置");
            check.Equal(2, Evidence(0xE4, 0x130).Conflicts(older).Count, $"{abi} 两个字段都不符时都列出");
            check.Equal(1, Evidence(0xE0, 0x130, 0xC0).Conflicts(current).Count, $"{abi} 静态字段指针移位");
            check.Equal(3, new ClassLayoutEvidence(new Dictionary<(long, int), int>()).Conflicts(current).Count, $"{abi} 没有读取可以核对时不算相符");
        }
        var table = RuntimeLayoutTable.Get(TargetAbi.Itanium);
        ClassLayoutEvidence Mixed(int matched) => new(new Dictionary<(long, int), int>
            { [(0xE0, 4)] = matched, [(0xE4, 4)] = 10 - matched, [(0x130, 1)] = 10, [(0x40, 8)] = 10 });
        check.True(Mixed(6).Conflicts(table).Count == 0 && Mixed(5).Conflicts(table).Count == 1, "过半相符才算相符");

        // 较早的版本先看 has_cctor：只差这一位位置的几种布局由测试的掩码分开。
        var early = RuntimeLayoutTable.Get("2020.3.30f1", TargetAbi.Itanium);
        ClassLayoutEvidence Flagged(int mask) => new(new Dictionary<(long, int), int> { [(early.ClassCctorFinishedOrNoCctor, 4)] = 10, [(early.ClassHasCctor, 1)] = 10, [(0xB8, 8)] = 10 },
            new Dictionary<(long, int), int> { [(early.ClassHasCctor, mask)] = 10 });
        check.Equal(1, early.ClassInitTestsHasCctor, "2020.3 的类初始化检查先看 has_cctor");
        check.Equal(0, Flagged(early.ClassHasCctorMask).Conflicts(early).Count, "has_cctor 的位置与掩码都相符");
        check.True(Flagged(early.ClassHasCctorMask * 2).Conflicts(early) is [var bit] && bit.Contains("has_cctor"), "has_cctor 的掩码不符");
        check.True((Flagged(early.ClassHasCctorMask) with { Bits = null }).Conflicts(early) is [var untested] && untested.Contains("别处"), "没有测过这一位时不算相符");
    }

    private static void Metadata(Assertions check)
    {
        var path = Path.Combine(Path.GetTempPath(), "cpp2cs-metadata-" + Guid.NewGuid().ToString("N"));
        string? Refusal(uint magic, int version, int length = 0x100)
        {
            var bytes = new byte[Math.Max(length, 8)];
            BinaryPrimitives.WriteUInt32LittleEndian(bytes, magic);
            BinaryPrimitives.WriteInt32LittleEndian(bytes.AsSpan(4), version);
            File.WriteAllBytes(path, bytes[..length]);
            try { MetadataFile.Open(path); return null; }
            catch (NotSupportedException refusal) { return refusal.Message; }
            finally { File.Delete(path); }
        }
        foreach (var version in new[] { 24, 26, 28, 30, 38, 104, 106 })
            check.True(Refusal(0xFAB11BAF, version)?.Contains($"元数据版本 {version}，") == true, $"元数据版本 {version} 在解析之前拒绝");
        check.True(Refusal(0, 31)?.Contains("文件头") == true && Refusal(0xFAB11BAF, 31, 4)?.Contains("文件头") == true, "文件头不对时说明原因");
    }
}
