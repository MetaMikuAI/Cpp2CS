using System.Buffers.Binary;
using System.Text;
using Cpp2CS.Contracts;
using Cpp2CS.Facts;
using Cpp2CS.Front.X64;
using Cpp2CS.Idioms;
using Cpp2CS.Image;
using Cpp2CS.Ir;
using Cpp2CS.Machine.Flow;
using Cpp2CS.Machine.Lifting;
using Cpp2CS.Model;
using Cpp2CS.Runtime;

namespace Cpp2CS.Tests;

/// <summary>Windows x64 PE64 异常表解码、所有权隔离的 FH4 展开与栈 wrapper 抛出的正反例。</summary>
internal static partial class Win64ExceptionChecks
{
    private const ulong ImageBase = 0x180000000UL;
    private const uint TextRva = 0x1000;
    private const uint RdataRva = 0x2000;
    private const uint DataRva = 0x3000;
    private const uint PdataRva = 0x4000;
    private const int SectionFileStride = 0x1000;

    private sealed class StubCodeMap(ImageDocument image, params CodeFunction[] list) : ICodeMap
    {
        private readonly Dictionary<ulong, CodeFunction> byStart = list.ToDictionary(f => f.Start);
        public ImageDocument Image => image;
        public IReadOnlyList<CodeFunction> Functions => list;
        public IReadOnlyList<(ImageSection Section, ReadOnlyMemory<byte> Bytes)> CodeSections => [];
        public IReadOnlyDictionary<ulong, ErratumPatch> Patches => new Dictionary<ulong, ErratumPatch>();
        public IReadOnlyList<CodeGap> Gaps => [];
        public IReadOnlyList<string> FdeSkipped => [];
        public IReadOnlyDictionary<ulong, string> ReferencedWithoutFde => new Dictionary<ulong, string>();
        public int IndexOf(ulong address) => Array.FindIndex(list, f => f.Contains(address));
        public CodeFunction? At(ulong address) => list.FirstOrDefault(f => f.Contains(address));
        public bool IsEntry(ulong address) => byStart.ContainsKey(address);
        public int EntryIndex(ulong address) => Array.FindIndex(list, f => f.Start == address);
        public uint? Word(ulong pc) => null;
        public CodeRegion RegionOf(ulong address) => At(address)?.Region ?? CodeRegion.Other;
    }

    private sealed class StubFunctionFacts(ICodeMap code, IMachine machine) : IFunctionFacts
    {
        public ICodeMap Code => code;
        public IMachine Machine => machine;
        public ImageDocument Image => code.Image;
        public RuntimeStructLayout RuntimeLayout => RuntimeLayoutTable.Get(TargetAbi.Msvc);
        public IExceptionContract Exceptions => machine.Exceptions;
        public bool PromoteFrameSlots => false;
        public bool CheckForm => false;
        public CallSignature? ResolveSignature(ulong target) => null;
        public HelperKind HelperKindAt(ulong address) => HelperKind.Unknown;
        public int SharedFieldTemplateWidth(ulong address) => 0;
        public MethodDef[] InternalCallImplementationsAt(ulong address) => [];
        public bool IsInternalCallImplementation(ulong address) => false;
    }

    public static void Run(Assertions check)
    {
        NoReturnThroughCatch(check);
        CheckMethodInfoConsumer(check);
        CheckPeTableDecodeAndClassification(check);
        CheckUnwindPrologAllocContracts(check);
        CheckThrowInfoWrapperProof(check);
        CheckProgramThrowFacts(check);
        CheckUnsupportedReasons(check);
        CheckOwnerScopedFh4CloningAndIpSplit(check);
        CheckContinuationOverlap(check);
        CheckStackWrapperThrowNormalization(check);
    }

    private static void CheckPeTableDecodeAndClassification(Assertions check)
    {
        var pe = new SyntheticPeBuilder();

        // 导入表：__CxxFrameHandler4、__CxxFrameHandler3、__C_specific_handler、__GSHandlerCheck、UnknownHandler
        var fh4IatRva = pe.AddImport("VCRUNTIME140.dll", "__CxxFrameHandler4");
        var fh3IatRva = pe.AddImport("VCRUNTIME140.dll", "__CxxFrameHandler3");
        var sehIatRva = pe.AddImport("VCRUNTIME140.dll", "__C_specific_handler");
        var gsIatRva = pe.AddImport("VCRUNTIME140.dll", "__GSHandlerCheck");
        var unkIatRva = pe.AddImport("OTHER.dll", "CustomPersonality");

        // 外部跳转桩 jmp qword ptr [rip + disp32]
        uint EmitJmpStub(uint iatRva)
        {
            var rva = pe.AllocText(6);
            var disp = unchecked((int)(iatRva - (rva + 6)));
            pe.WriteText(rva, 0xFF, 0x25);
            pe.WriteTextI32(rva + 2, disp);
            return rva;
        }
        var fh4Stub = EmitJmpStub(fh4IatRva);
        var fh3Stub = EmitJmpStub(fh3IatRva);
        var sehStub = EmitJmpStub(sehIatRva);
        var gsStub = EmitJmpStub(gsIatRva);
        var unkStub = EmitJmpStub(unkIatRva);

        // RTTI TypeDescriptor for .?AUIl2CppExceptionWrapper@@
        var tdRva = pe.AddTypeDescriptor(".?AUIl2CppExceptionWrapper@@");

        // FH3 FuncInfo3 magic (0x19930522) 与 SEH SCOPE_TABLE 数据
        var fh3MagicRva = pe.AllocDataU32(0x19930522u);

        // 5 个函数用于验证分类和 StateFromIp
        var fNone = pe.AllocText(0x10);
        var uwNone = pe.AddUnwindInfo([0x04, 0x22], frameReg: 0, frameOff: 0); // sub rsp, 0x18
        pe.AddRuntimeFunction(fNone, fNone + 0x10, uwNone);

        var fGs = pe.AllocText(0x10);
        var uwGs = pe.AddUnwindInfo([0x04, 0x22], frameReg: 0, frameOff: 0, handlerRva: gsStub, handlerDataWords: [0x10u]);
        pe.AddRuntimeFunction(fGs, fGs + 0x10, uwGs);

        var fFh3 = pe.AllocText(0x10);
        var uwFh3 = pe.AddUnwindInfo([0x04, 0x22], handlerRva: fh3Stub, handlerDataWords: [fh3MagicRva]);
        pe.AddRuntimeFunction(fFh3, fFh3 + 0x10, uwFh3);

        var fSeh = pe.AllocText(0x10);
        var uwSeh = pe.AddUnwindInfo([0x04, 0x22], handlerRva: sehStub, handlerDataWords: [1u, fSeh, fSeh + 0x10, fSeh + 0x08, 0u]);
        pe.AddRuntimeFunction(fSeh, fSeh + 0x10, uwSeh);

        var fUnk = pe.AllocText(0x10);
        var uwUnk = pe.AddUnwindInfo([0x04, 0x22], handlerRva: unkStub, handlerDataWords: [0u]);
        pe.AddRuntimeFunction(fUnk, fUnk + 0x10, uwUnk);

        // FH4 函数：2 个状态（0=cleanup, 1=try），IpToState 在 +0x08 切到 0，在 +0x18 切到 1，在 +0x28 回到 -1
        var fFh4 = pe.AllocText(0x30);
        var cleanupAct = pe.AllocText(4);
        var catchEntry = pe.AllocText(4);
        var uwCleanup = pe.AddUnwindInfo([0x04, 0x12]);
        pe.AddRuntimeFunction(cleanupAct, cleanupAct + 4, uwCleanup);
        var uwCatch = pe.AddUnwindInfo([0x04, 0x12]);
        pe.AddRuntimeFunction(catchEntry, catchEntry + 4, uwCatch);

        var fh4InfoRva = pe.AddFh4FuncInfo(
            header: 0x38,
            unwindActions: [(nextState: -1, kind: 1, actRva: cleanupAct, objOffset: 0x20u), (nextState: 0, kind: 0, actRva: 0u, objOffset: 0u)],
            tries: [(low: 1, high: 1, catchHigh: 1, handlers: [(adj: 8u, typeRva: tdRva, catchObjOffset: 0x40u, entryRva: catchEntry, contOffs: [0x28u])])],
            ipStates: [(0x08u, 0), (0x10u, 1), (0x10u, -1)]);
        var uwFh4 = pe.AddUnwindInfo([0x04, 0x32], handlerRva: fh4Stub, handlerDataWords: [fh4InfoRva]); // sub rsp, 0x20
        pe.AddRuntimeFunction(fFh4, fFh4 + 0x30, uwFh4);

        var image = pe.Build();
        var table = WindowsExceptionTable.Read(image);

        check.Equal(WindowsHandlerKind.None, table.RootsByStart[ImageBase + fNone].HandlerKind, "PE 无处理器分类为 None");
        check.Equal(WindowsHandlerKind.GsCheckOnly, table.RootsByStart[ImageBase + fGs].HandlerKind, "PE __GSHandlerCheck 分类为 GsCheckOnly");
        check.Equal(WindowsHandlerKind.Fh3, table.RootsByStart[ImageBase + fFh3].HandlerKind, "PE __CxxFrameHandler3 分类为 Fh3");
        check.Equal(WindowsHandlerKind.Seh, table.RootsByStart[ImageBase + fSeh].HandlerKind, "PE __C_specific_handler 分类为 Seh");
        check.Equal(WindowsHandlerKind.Unknown, table.RootsByStart[ImageBase + fUnk].HandlerKind, "PE 未知处理器分类为 Unknown");

        var fh4Root = table.RootsByStart[ImageBase + fFh4];
        check.Equal(WindowsHandlerKind.Fh4, fh4Root.HandlerKind, "PE __CxxFrameHandler4 分类为 Fh4");
        check.True(fh4Root.Fh4 is not null && fh4Root.Fh4.Actions.Length == 2 && fh4Root.Fh4.Tries.Length == 1,
            "FH4 展开动作与 try 表项数量解码正确");
        var fh4 = fh4Root.Fh4!;
        check.Equal(-1, fh4.StateFromIp(ImageBase + fFh4 + 0x04, ImageBase + fFh4), "StateFromIp 首项之前返回 -1");
        check.Equal(0, fh4.StateFromIp(ImageBase + fFh4 + 0x08, ImageBase + fFh4), "StateFromIp 在边界处切到状态 0");
        check.Equal(1, fh4.StateFromIp(ImageBase + fFh4 + 0x18, ImageBase + fFh4), "StateFromIp 在第二项处切到状态 1");
        check.Equal(-1, fh4.StateFromIp(ImageBase + fFh4 + 0x28, ImageBase + fFh4), "StateFromIp 离开保护区后回到 -1");
        check.Equal(".?AUIl2CppExceptionWrapper@@", fh4.Tries[0].Handlers[0].TypeName, "FH4 catch 类型描述符名称解码正确");
    }

    private static void CheckUnwindPrologAllocContracts(Assertions check)
    {
        var valid = new WindowsUnwindInfo(
            0x180001000, 1, 0, 8, FrameRegister: 0, FrameOffset: 0,
            [
                new WindowsUnwindOp(2, 0, 3, 0),    // push rbx (+8)
                new WindowsUnwindOp(4, 2, 3, 32),   // UWOP_ALLOC_SMALL (+32)
                new WindowsUnwindOp(8, 1, 0, 64),   // UWOP_ALLOC_LARGE (+64)
            ],
            HasUnknownOp: false, null, null, null);
        check.True(valid.TryComputePrologAlloc(out var alloc, out var err) && err is null && alloc == 104,
            "正例：TryComputePrologAlloc 正确累加 push + alloc_small + alloc_large");

        var withUnknown = valid with { HasUnknownOp = true };
        check.True(!withUnknown.TryComputePrologAlloc(out _, out var unknownErr) && unknownErr is not null,
            "反例：存在未知 UNWIND_OP 时拒绝静态栈分配证明");

        var badFrameReg = valid with { FrameRegister = 3 };
        check.True(!badFrameReg.TryComputePrologAlloc(out _, out var regErr) && regErr is not null,
            "反例：非 RSP/RBP 帧寄存器时拒绝建立者帧证明");
    }

    private static void CheckThrowInfoWrapperProof(Assertions check)
    {
        var pe = new SyntheticPeBuilder();
        var wrapperTd = pe.AddTypeDescriptor(".?AUIl2CppExceptionWrapper@@");
        var otherTd = pe.AddTypeDescriptor(".?AVCustomNativeError@@");
        var dummyFunc = pe.AllocText(4);

        var goodThrowInfo = pe.AddThrowInfo(0, 0, 0, [(0u, wrapperTd, 8u, 0u)]);
        var withDtor = pe.AddThrowInfo(0, dummyFunc, 0, [(0u, wrapperTd, 8u, 0u)]);
        var withCopyCtor = pe.AddThrowInfo(0, 0, 0, [(0u, wrapperTd, 8u, dummyFunc)]);
        var nonWrapperRtti = pe.AddThrowInfo(0, 0, 0, [(0u, otherTd, 8u, 0u)]);
        var inCode = pe.AllocText(16);

        var image = pe.Build(copyToText: (goodThrowInfo, inCode, 16));
        check.True(WindowsExceptionTable.IsWrapperThrowInfo(image, ImageBase + goodThrowInfo),
            "正例：无析构器无拷贝构造的 wrapper ThrowInfo 通过证明");
        check.True(X64ExceptionFacts.IsWrapperTypeInfoPe64(image, ImageBase + goodThrowInfo),
            "正例：X64ExceptionFacts.IsWrapperTypeInfoPe64 接受合法 wrapper");
        check.True(!WindowsExceptionTable.IsWrapperThrowInfo(image, ImageBase + withDtor),
            "反例：含非空析构器的 ThrowInfo 被拒绝");
        check.True(!WindowsExceptionTable.IsWrapperThrowInfo(image, ImageBase + withCopyCtor),
            "反例：含非空拷贝构造函数的 CatchableType 被拒绝");
        check.True(!WindowsExceptionTable.IsWrapperThrowInfo(image, ImageBase + nonWrapperRtti),
            "反例：非 Il2CppExceptionWrapper 的 RTTI ThrowInfo 被拒绝");
        check.True(WindowsExceptionTable.HasNoDestructor(image, ImageBase + goodThrowInfo) && WindowsExceptionTable.HasNoDestructor(image, ImageBase + nonWrapperRtti),
            "正例：析构器为空的判断不依赖抛出对象的类型");
        check.True(!WindowsExceptionTable.HasNoDestructor(image, ImageBase + withDtor), "反例：析构器非空");
        check.True(WindowsExceptionTable.ReadThrowInfo(image, ImageBase + inCode) is { UnwindVa: null } && !WindowsExceptionTable.HasNoDestructor(image, ImageBase + inCode),
            "反例：内容合法但位于可执行节的 ThrowInfo");
    }

    /// <summary>托管函数中的 _CxxThrowException 调用逐点核验后，E1、E3 与由它们得出的事实。</summary>
    private static void CheckProgramThrowFacts(Assertions check)
    {
        // 每个抛出点：xor ecx, ecx（仅空再抛）；lea rdx, [ThrowInfo] 或 xor edx, edx；call。null 表示不设置 rdx。
        (bool Wrapper, bool NoDestructor, bool Fact) Verify(params string?[] sites)
        {
            var pe = new SyntheticPeBuilder();
            var wrapperTd = pe.AddTypeDescriptor(".?AUIl2CppExceptionWrapper@@");
            var otherTd = pe.AddTypeDescriptor(".?AVCustomNativeError@@");
            // jmp qword ptr [rip + iat]，其后以 int3 填满到下一个入口。
            uint Stub(string symbol)
            {
                var iat = pe.AddImport("VCRUNTIME140.dll", symbol);
                var rva = pe.AllocText(16);
                pe.WriteText(rva, [0xFF, 0x25, 0, 0, 0, 0, .. Enumerable.Repeat((byte)0xCC, 10)]);
                pe.WriteTextI32(rva + 2, unchecked((int)(iat - (rva + 6))));
                return rva;
            }
            var handlerStub = Stub("__CxxFrameHandler4");
            var callback = pe.AllocText(1);
            pe.WriteText(callback, 0xC3);
            var infos = new Dictionary<string, uint>
            {
                ["wrapper"] = pe.AddThrowInfo(0, 0, 0, [(0u, wrapperTd, 8u, 0u)]),
                ["other"] = pe.AddThrowInfo(0, 0, 0, [(0u, otherTd, 8u, 0u)]),
                ["destructor"] = pe.AddThrowInfo(0, callback, 0, [(0u, wrapperTd, 8u, 0u)]),
            };
            var throwStub = Stub("_CxxThrowException");
            var handler = pe.AllocText(1);
            pe.WriteText(handler, 0xC3);
            pe.AddRuntimeFunction(handler, handler + 1, pe.AddUnwindInfo([0x04, 0x12]));
            var size = (uint)sites.Length * 16 + 1;
            var start = pe.AllocText(size);
            var at = start;
            foreach (var site in sites)
            {
                if (site == "rethrow") { pe.WriteText(at, 0x33, 0xC9, 0x33, 0xD2); at += 4; }
                else if (site is not null)
                {
                    pe.WriteText(at, 0x48, 0x8D, 0x15);
                    pe.WriteTextI32(at + 3, unchecked((int)(infos[site] - (at + 7))));
                    at += 7;
                }
                pe.WriteText(at, 0xE8);
                pe.WriteTextI32(at + 1, unchecked((int)(throwStub - (at + 5))));
                at += 5;
            }
            while (at < start + size) pe.WriteText(at++, 0xCC);
            var info = pe.AddFh4FuncInfo(0x38, [(-1, 0, 0u, 0u)], [(0, 0, 0, [(0u, wrapperTd, 0u, handler, [])])], [(0u, 0)]);
            pe.AddRuntimeFunction(start, start + size, pe.AddUnwindInfo([0x04, 0x32], handlerRva: handlerStub, handlerDataWords: [info]));

            var map = X64CodeMap.Build(pe.Build(codeSection: "il2cpp"));
            var checks = new FactChecks();
            X64ExceptionFacts.CheckPe64(checks, map, X64CodeScan.Run(map), HelperDirectory.Empty);
            bool Passed(string name) => checks.All.Single(c => c.Name == name).Passed;
            check.True(Passed(ThrowFacts.SelectorWrapperCheck), "合成的托管函数只捕获 wrapper");
            return (Passed(ThrowFacts.ThrowWrapperCheck), Passed(ThrowFacts.ThrowDestructorCheck), ThrowFacts.WrapperWithoutDestructor(checks));
        }

        check.Equal((true, true, true), Verify("wrapper", "rethrow"), "抛出 wrapper 与空再抛都满足 E1、E3");
        check.Equal((false, true, true), Verify("wrapper", "other"), "一处抛出其他类型但没有析构函数，只影响 E1");
        check.Equal((false, false, false), Verify("wrapper", "destructor"), "一处 ThrowInfo 带析构函数，事实不成立");
        check.Equal((false, false, false), Verify("wrapper", null), "一处 ThrowInfo 未知，事实不成立");
        check.Equal((false, false, false), Verify("other"), "没有一处确认抛出 wrapper 时，得不出 wrapper 没有析构函数");
        check.Equal((false, false, false), Verify(), "没有任何抛出见证时事实不成立");
    }

    private static void CheckUnsupportedReasons(Assertions check)
    {
        var pe = new SyntheticPeBuilder();
        var fh4Iat = pe.AddImport("VCRUNTIME140.dll", "__CxxFrameHandler4");
        var fh3Iat = pe.AddImport("VCRUNTIME140.dll", "__CxxFrameHandler3");
        uint Stub(uint iat)
        {
            var r = pe.AllocText(6);
            pe.WriteText(r, 0xFF, 0x25);
            pe.WriteTextI32(r + 2, unchecked((int)(iat - (r + 6))));
            return r;
        }
        var fh4Stub = Stub(fh4Iat);
        var fh3Stub = Stub(fh3Iat);
        var wrapperTd = pe.AddTypeDescriptor(".?AUIl2CppExceptionWrapper@@");
        var nativeTd = pe.AddTypeDescriptor(".?AVNativeException@@");
        var handlerCode = pe.AllocText(4);
        pe.AddRuntimeFunction(handlerCode, handlerCode + 4, pe.AddUnwindInfo([0x04, 0x12]));

        // 1. 支持的 FH4
        var okFn = pe.AllocText(0x20);
        var okInfo = pe.AddFh4FuncInfo(0x38, [(-1, 0, 0u, 0u)],
            [(0, 0, 0, [(8u, wrapperTd, 0x20u, handlerCode, [0x10u])])], [(0x04u, 0)]);
        pe.AddRuntimeFunction(okFn, okFn + 0x20, pe.AddUnwindInfo([0x04, 0x22], handlerRva: fh4Stub, handlerDataWords: [okInfo]));

        // 2. catch(...)
        var catchAllFn = pe.AllocText(0x20);
        var catchAllInfo = pe.AddFh4FuncInfo(0x38, [(-1, 0, 0u, 0u)],
            [(0, 0, 0, [(0u, null, 0u, handlerCode, [0x10u])])], [(0x04u, 0)]);
        pe.AddRuntimeFunction(catchAllFn, catchAllFn + 0x20, pe.AddUnwindInfo([0x04, 0x22], handlerRva: fh4Stub, handlerDataWords: [catchAllInfo]));

        // 3. 非 wrapper 类型
        var nativeTypeFn = pe.AllocText(0x20);
        var nativeTypeInfo = pe.AddFh4FuncInfo(0x38, [(-1, 0, 0u, 0u)],
            [(0, 0, 0, [(8u, nativeTd, 0x20u, handlerCode, [0x10u])])], [(0x04u, 0)]);
        pe.AddRuntimeFunction(nativeTypeFn, nativeTypeFn + 0x20, pe.AddUnwindInfo([0x04, 0x22], handlerRva: fh4Stub, handlerDataWords: [nativeTypeInfo]));

        // 4. 嵌套 catch funclet (header & 1 != 0)
        var funcletFn = pe.AllocText(0x20);
        var funcletInfo = pe.AddFh4FuncInfo(0x39, [], [], []);
        pe.AddRuntimeFunction(funcletFn, funcletFn + 0x20, pe.AddUnwindInfo([0x04, 0x22], handlerRva: fh4Stub, handlerDataWords: [funcletInfo]));

        // 5. FH3 函数
        var fh3Fn = pe.AllocText(0x20);
        var fh3Magic = pe.AllocDataU32(0x19930522u);
        pe.AddRuntimeFunction(fh3Fn, fh3Fn + 0x20, pe.AddUnwindInfo([0x04, 0x22], handlerRva: fh3Stub, handlerDataWords: [fh3Magic]));

        var image = pe.Build();
        var table = WindowsExceptionTable.Read(image);
        var contract = new PeExceptionContract(table, image, X64Machine.CreateWin64Convention());

        check.True(contract.UnsupportedReason(new(ImageBase + okFn, ImageBase + okFn + 0x20, CodeRegion.Managed, BoundaryEvidence.Reference)) is null,
            "正例：标准 wrapper FH4 函数通过 UnsupportedReason");
        check.True(contract.UnsupportedReason(new(ImageBase + catchAllFn, ImageBase + catchAllFn + 0x20, CodeRegion.Managed, BoundaryEvidence.Reference)) is not null,
            "反例：FH4 catch(...) 被拒绝");
        check.True(contract.UnsupportedReason(new(ImageBase + nativeTypeFn, ImageBase + nativeTypeFn + 0x20, CodeRegion.Managed, BoundaryEvidence.Reference)) is not null,
            "反例：FH4 非托管异常类型被拒绝");
        check.True(contract.UnsupportedReason(new(ImageBase + funcletFn, ImageBase + funcletFn + 0x20, CodeRegion.Managed, BoundaryEvidence.Reference)) is not null,
            "反例：FH4 catch funclet 根入口被拒绝");
        check.True(contract.UnsupportedReason(new(ImageBase + fh3Fn, ImageBase + fh3Fn + 0x20, CodeRegion.Managed, BoundaryEvidence.Reference)) is not null,
            "反例：FH3 函数被拒绝");
    }

    /// <summary>被调方把栈实参当作 MethodInfo 使用：只在目标是函数入口时提升它来看；跳到别的函数中间时没有自己的实参，也不能因此整个方法失败。</summary>
    private static void CheckMethodInfoConsumer(Assertions check)
    {
        var layout = RuntimeLayoutTable.Get(TargetAbi.Msvc);
        var pe = new SyntheticPeBuilder();
        // mov rax, [rsp+28h]；mov rax, [rax+klass]；mov [rcx], rax；ret
        var fn = pe.AllocText(16);
        pe.WriteText(fn, 0x48, 0x8B, 0x44, 0x24, 0x28, 0x48, 0x8B, 0x40, (byte)layout.MethodKlass, 0x48, 0x89, 0x01, 0xC3);
        var map = new StubCodeMap(pe.Build(), new CodeFunction(ImageBase + fn, ImageBase + fn + 13, CodeRegion.Managed, BoundaryEvidence.Reference));
        var model = new Cpp2CS.Model.ProgramModel
        {
            Image = map.Image, MetadataVersion = 31, Assemblies = [], Types = [], Methods = [], Fields = [], RuntimeTypes = [], MethodSpecs = [], FieldRefs = [], StringLiterals = [],
            Code = new Dictionary<ulong, IReadOnlyList<Cpp2CS.Model.CodeOwner>>(),
        };
        var facts = new Cpp2CS.Facts.ProgramFacts(new Cpp2CS.Facts.BaseFacts
        {
            Model = model, Code = map, Machine = new X64Machine(map), RuntimeLayout = layout, Abi = new Win64ManagedAbi(new FieldLayouts(model)), Helpers = HelperDirectory.Empty,
            Registrations = new Registrations
            {
                CodeRegistration = 0, MetadataRegistration = 0, Entries = [], ByAddress = new Dictionary<ulong, CodeEntry[]>(), Rgctx = new Dictionary<(string, uint), RgctxEntry[]>(),
                MetadataUsageSlots = [], TypePointers = new Dictionary<ulong, int>(), InvokerOf = new Dictionary<MethodDef, int>(),
            },
        });
        var effects = new Cpp2CS.Recovery.Calls.CallMemoryEffects(_ => throw new InvalidOperationException("没有调用"), facts.Abi);
        bool Consumes(ulong entry, int offset) => new Cpp2CS.Kernel.Callees.NativeCalleeFacts(facts, false).ConsumesMethodInfo(entry, offset, effects);
        check.True(Consumes(ImageBase + fn, 0x20) && !Consumes(ImageBase + fn, 0x28), "函数入口：第五个实参的位置被当作 MethodInfo 使用");
        check.True(!Consumes(ImageBase + fn + 5, 0x20) && !Consumes(ImageBase + fn + 0x100, 0x20), "反例：目标在别的函数中间，或不在任何函数里");
    }

    /// <summary>catch 返回后的接续路径走进父图已有的代码：只有指令边界对齐时才接到父图原块，同一段代码不恢复成两份。</summary>
    private static void CheckContinuationOverlap(Assertions check)
    {
        // 父函数：保护区内调用一次，跳到 tail；接续地址在 tail 之前，父图没有探索过。
        (MachineFunction Function, ulong Continuation, ulong Tail, ulong Callee) Lift(byte[] between, int tailOffset, byte[]? tail = null)
        {
            var pe = new SyntheticPeBuilder();
            var iat = pe.AddImport("VCRUNTIME140.dll", "__CxxFrameHandler4");
            var stub = pe.AllocText(6);
            pe.WriteText(stub, 0xFF, 0x25);
            pe.WriteTextI32(stub + 2, unchecked((int)(iat - (stub + 6))));
            var wrapper = pe.AddTypeDescriptor(".?AUIl2CppExceptionWrapper@@");
            var callee = pe.AllocText(4);
            pe.WriteText(callee, 0x31, 0xC0, 0xC3, 0x90);
            pe.AddRuntimeFunction(callee, callee + 4, pe.AddUnwindInfo([0x01, 0x02]));
            var funclet = pe.AllocText(8);
            pe.WriteText(funclet, 0x48, 0x89, 0xD5, 0x31, 0xC0, 0xC3);
            pe.AddRuntimeFunction(funclet, funclet + 6, pe.AddUnwindInfo([0x01, 0x02]));
            // sub rsp, 28h；call callee；jmp tail；接续：between；call callee；add rsp, 28h；ret
            var fn = pe.AllocText(0x40);
            pe.WriteText(fn, 0x48, 0x83, 0xEC, 0x28, 0xE8);
            pe.WriteTextI32(fn + 5, unchecked((int)(callee - (fn + 9))));
            pe.WriteText(fn + 9, 0xEB, (byte)tailOffset);
            pe.WriteText(fn + 11, between);
            var at = fn + 11 + (uint)between.Length;
            pe.WriteText(at, 0xE8);
            pe.WriteTextI32(at + 1, unchecked((int)(callee - (at + 5))));
            byte[] rest = tail ?? [0x48, 0x83, 0xC4, 0x28, 0xC3];
            pe.WriteText(at + 5, rest);
            var size = at + 5 + (uint)rest.Length - fn;
            var info = pe.AddFh4FuncInfo(0x38, [(-1, 0, 0u, 0u)], [(0, 0, 0, [(8u, wrapper, 0x20u, funclet, [11u])])], [(0x04u, 0), (0x05u, -1)]);
            pe.AddRuntimeFunction(fn, fn + size, pe.AddUnwindInfo([0x04, 0x42], handlerRva: stub, handlerDataWords: [info]));
            var map = new StubCodeMap(pe.Build(),
                new CodeFunction(ImageBase + fn, ImageBase + fn + size, CodeRegion.Managed, BoundaryEvidence.Reference),
                new CodeFunction(ImageBase + callee, ImageBase + callee + 4, CodeRegion.Managed, BoundaryEvidence.Reference),
                new CodeFunction(ImageBase + funclet, ImageBase + funclet + 6, CodeRegion.Managed, BoundaryEvidence.Reference));
            var lifted = new FunctionLifter(new StubFunctionFacts(map, new X64Machine(map))) { InlinesClosures = true }
                .Lift(ImageBase + fn, null, null, simplify: false, promoteFrameSlots: false);
            check.True(lifted.Succeeded, $"接续路径提升成功（{string.Join("; ", lifted.Errors)}）");
            return (lifted.Function, ImageBase + fn + 11, ImageBase + fn + 11 + (uint)tailOffset, ImageBase + callee);
        }
        int Calls(MachineFunction function, ulong callee) => function.Blocks.SelectMany(b => b.Statements).OfType<Call>().Count(c => c.Target is Const { Value: var to } && to == callee);

        // between 是 xor ecx, ecx，父图从它之后的 call 开始。
        var (merged, continuation, head, target) = Lift([0x31, 0xC9], 2);
        check.Equal(2, Calls(merged, target), "接续路径走到父图已有的块首时接到原块：保护区内与其后各一次调用");
        check.True(merged.Blocks.FirstOrDefault(b => b.Start == continuation) is { } front && front.End == head && front.NormalSuccessors.Any(s => s.Start == head),
            "接续块止于父图的块首，后继是父图原块");
        // between 是 mov eax, imm32，父图跳进立即数里，从中解码出 xor ecx, ecx；nop；nop。两边指令边界不同，不是同一段代码。
        var (separate, _, inner, shared) = Lift([0xB8, 0x31, 0xC9, 0x90, 0x90], 1);
        check.Equal(3, Calls(separate, shared), "反例：父图块首不在接续路径的指令边界上，各自保留");
        check.True(!separate.Blocks.Any(b => b.NormalSuccessors.Any(s => s.Start == inner) && b.Start == inner - 1), "反例：接续块不接到指令中间的块首");
    }

    private static void CheckOwnerScopedFh4CloningAndIpSplit(Assertions check)
    {
        var pe = new SyntheticPeBuilder();
        var fh4Iat = pe.AddImport("VCRUNTIME140.dll", "__CxxFrameHandler4");
        var fh4Stub = pe.AllocText(6);
        pe.WriteText(fh4Stub, 0xFF, 0x25);
        pe.WriteTextI32(fh4Stub + 2, unchecked((int)(fh4Iat - (fh4Stub + 6))));
        var wrapperTd = pe.AddTypeDescriptor(".?AUIl2CppExceptionWrapper@@");

        // 两个无返回/普通被调与共享 cleanup dtor 动作：
        // dtor(rcx): xor eax, eax; ret
        var dtorRva = pe.AllocText(4);
        pe.WriteText(dtorRva, 0x31, 0xC0, 0xC3, 0x90);
        pe.AddRuntimeFunction(dtorRva, dtorRva + 4, pe.AddUnwindInfo([0x01, 0x02]));

        var calleeRva = pe.AllocText(4);
        pe.WriteText(calleeRva, 0x31, 0xC0, 0xC3, 0x90);
        pe.AddRuntimeFunction(calleeRva, calleeRva + 4, pe.AddUnwindInfo([0x01, 0x02]));

        // Owner 1: 48 83 EC 28 (sub rsp, 0x28)
        // +0x04: call callee (state = -1，在 try 之前)
        // +0x09: nop (state = 0，切入 cleanup 保护区)
        // +0x0a: call callee (state = 0)
        // +0x0f: xor eax, eax; add rsp, 0x28; ret
        var fn1 = pe.AllocText(0x20);
        pe.WriteText(fn1, 0x48, 0x83, 0xEC, 0x28);
        pe.WriteText(fn1 + 4, 0xE8);
        pe.WriteTextI32(fn1 + 5, unchecked((int)(calleeRva - (fn1 + 9))));
        pe.WriteText(fn1 + 9, 0x90);
        pe.WriteText(fn1 + 10, 0xE8);
        pe.WriteTextI32(fn1 + 11, unchecked((int)(calleeRva - (fn1 + 15))));
        pe.WriteText(fn1 + 15, 0x31, 0xC0, 0x48, 0x83, 0xC4, 0x28, 0xC3);
        var info1 = pe.AddFh4FuncInfo(
            header: 0x38,
            unwindActions: [(-1, 1, dtorRva, 0x10u)],
            tries: [],
            ipStates: [(0x09u, 0), (0x06u, -1)]); // 0x09..0x0e -> state 0 (涵盖 +0x0a call), +0x0f -> -1
        pe.AddRuntimeFunction(fn1, fn1 + 0x18, pe.AddUnwindInfo([0x04, 0x42], handlerRva: fh4Stub, handlerDataWords: [info1])); // sub rsp, 0x28

        // Owner 2: 同样共享 dtorRva 的第二个函数，且含 catch 处理体（只读 RBP=RDX 并返回接续点）
        // catchFunclet: 48 89 D5 (mov rbp, rdx); 31 C0 (xor eax, eax); C3 (ret)
        var catchFunclet = pe.AllocText(8);
        pe.WriteText(catchFunclet, 0x48, 0x89, 0xD5, 0x31, 0xC0, 0xC3);
        pe.AddRuntimeFunction(catchFunclet, catchFunclet + 6, pe.AddUnwindInfo([0x01, 0x02]));

        // fn2: sub rsp, 0x28; call callee (state=1); add rsp, 0x28; ret; cont: xor eax, eax; add rsp, 0x28; ret
        var fn2 = pe.AllocText(0x20);
        pe.WriteText(fn2, 0x48, 0x83, 0xEC, 0x28);
        pe.WriteText(fn2 + 4, 0xE8);
        pe.WriteTextI32(fn2 + 5, unchecked((int)(calleeRva - (fn2 + 9))));
        pe.WriteText(fn2 + 9, 0x48, 0x83, 0xC4, 0x28, 0xC3);
        pe.WriteText(fn2 + 14, 0x31, 0xC0, 0x48, 0x83, 0xC4, 0x28, 0xC3);
        var info2 = pe.AddFh4FuncInfo(
            header: 0x38,
            unwindActions: [(-1, 1, dtorRva, 0x10u), (0, 0, 0u, 0u)],
            tries: [(1, 1, 1, [(8u, wrapperTd, 0x20u, catchFunclet, [14u])])],
            ipStates: [(0x04u, 1), (0x05u, -1)]);
        pe.AddRuntimeFunction(fn2, fn2 + 0x16, pe.AddUnwindInfo([0x04, 0x42], handlerRva: fh4Stub, handlerDataWords: [info2]));

        var image = pe.Build();
        var cf1 = new CodeFunction(ImageBase + fn1, ImageBase + fn1 + 0x18, CodeRegion.Managed, BoundaryEvidence.Reference);
        var cf2 = new CodeFunction(ImageBase + fn2, ImageBase + fn2 + 0x16, CodeRegion.Managed, BoundaryEvidence.Reference);
        var cfCallee = new CodeFunction(ImageBase + calleeRva, ImageBase + calleeRva + 4, CodeRegion.Managed, BoundaryEvidence.Reference);
        var cfDtor = new CodeFunction(ImageBase + dtorRva, ImageBase + dtorRva + 4, CodeRegion.Managed, BoundaryEvidence.Reference);
        var cfCatch = new CodeFunction(ImageBase + catchFunclet, ImageBase + catchFunclet + 6, CodeRegion.Managed, BoundaryEvidence.Reference);

        var codeMap = new StubCodeMap(image, cf1, cf2, cfCallee, cfDtor, cfCatch);
        var machine = new X64Machine(codeMap);
        var facts = new StubFunctionFacts(codeMap, machine);
        var lifter = new FunctionLifter(facts) { InlinesClosures = true };

        var lifted1 = lifter.Lift(cf1.Start, null, null, simplify: true, promoteFrameSlots: false);
        var lifted2 = lifter.Lift(cf2.Start, null, null, simplify: true, promoteFrameSlots: false);

        check.True(lifted1.Succeeded, $"Owner1 FH4 提升成功（{string.Join("; ", lifted1.Errors)}）");
        check.True(lifted2.Succeeded, $"Owner2 FH4 提升成功（{string.Join("; ", lifted2.Errors)}）");

        var f1Blocks = lifted1.Function.Blocks;
        var beforeTryBlock = f1Blocks.FirstOrDefault(b => b.Statements.OfType<Call>().Any(c => c.Address == ImageBase + fn1 + 4));
        var inTryBlock = f1Blocks.FirstOrDefault(b => b.Statements.OfType<Call>().Any(c => c.Address == ImageBase + fn1 + 10));
        check.True(beforeTryBlock is not null && beforeTryBlock.Handler is null,
            "IpToState 边界拆分：try 之前的调用不挂 Handler");
        check.True(inTryBlock is not null && inTryBlock.Handler is not null,
            "IpToState 边界拆分：try 内的调用挂接清理落地块");
        check.True(f1Blocks.Any(b => b.Statements.OfType<Call>().Any(c => c.Op?.Kind == OpKind.ResumeUnwind)),
            "Owner1 cleanup 落地块生成 ResumeUnwind");

        var f2Blocks = lifted2.Function.Blocks;
        check.True(f2Blocks.Any(b => b.Statements.OfType<Call>().Any(c => c.Op?.Kind == OpKind.BeginCatch)),
            "Owner2 catch 落地块生成 BeginCatch");
        // 验证两个所有者各自拥有完全独立的克隆块集合（无共享可变块实例）
        check.True(!f1Blocks.Intersect(f2Blocks).Any(),
            "按所有者克隆：两个共享同一 cleanup 动作的父函数不共享任何基本块实例");
    }

    private static void CheckStackWrapperThrowNormalization(Assertions check)
    {
        var pe = new SyntheticPeBuilder();
        var wrapperTd = pe.AddTypeDescriptor(".?AUIl2CppExceptionWrapper@@");
        var otherTd = pe.AddTypeDescriptor(".?AVNotWrapper@@");
        var goodInfo = pe.AddThrowInfo(0, 0, 0, [(0u, wrapperTd, 8u, 0u)]);
        var badInfo = pe.AddThrowInfo(0, 0, 0, [(0u, otherTd, 8u, 0u)]);
        var image = pe.Build();

        var throwAddr = ImageBase + TextRva + 0x10;
        var model = new ProgramModel
        {
            Image = image,
            MetadataVersion = 31,
            Assemblies = [],
            Types = [],
            Methods = [],
            Fields = [],
            RuntimeTypes = [],
            MethodSpecs = [],
            FieldRefs = [],
            StringLiterals = [],
            Code = new Dictionary<ulong, IReadOnlyList<CodeOwner>>(),
        };
        var helpers = new HelperDirectory(new Dictionary<ulong, RuntimeHelper>
        {
            [throwAddr] = new(throwAddr, HelperKind.Import, "_CxxThrowException", "test", 1),
        });
        var code = new StubCodeMap(image);
        var machine = new X64Machine(code);
        var layout = RuntimeLayoutTable.Get(TargetAbi.Msvc);
        var facts = new ProgramFacts(new BaseFacts
        {
            Model = model,
            Code = code,
            Scan = new StubScan(code),
            Machine = machine,
            Exceptions = machine.Exceptions,
            Registrations = new Registrations
            {
                CodeRegistration = 0, MetadataRegistration = 0, Entries = [], ByAddress = new Dictionary<ulong, CodeEntry[]>(),
                Rgctx = new Dictionary<(string Image, uint Token), RgctxEntry[]>(), MetadataUsageSlots = [],
                TypePointers = new Dictionary<ulong, int>(), InvokerOf = new Dictionary<MethodDef, int>(),
            },
            Usages = new UsageSlots
            {
                Slots = new Dictionary<ulong, UsageSlot>(),
                UnreferencedDecodable = new Dictionary<ulong, Usage>(),
                SlotAddressBeforeCall = new Dictionary<ulong, int>(),
            },
            Helpers = helpers,
            PInvokeCaches = PInvokeCacheSlots.Empty,
            Layouts = new FieldLayouts(model),
            Abi = new ManagedAbi(new StubLayouts(), layout),
            RuntimeLayout = layout,
            Checks = new FactChecks(),
            Timings = new Dictionary<string, double>(),
        });

        // 正例：栈上写入 8 字节异常指针后直接调用 _CxxThrowException(&frame-20, goodInfo)
        MachineFunction BuildThrowCfg(ulong throwInfoRva, bool interleaveCall)
        {
            var range = new CodeFunction(ImageBase + TextRva, ImageBase + TextRva + 0x40, CodeRegion.Managed, BoundaryEvidence.Reference);
            var block = new Block(ImageBase + TextRva) { End = ImageBase + TextRva + 0x40 };
            var fn = new MachineFunction { Entry = ImageBase + TextRva, Range = range, Blocks = [block] };
            var exVar = new Variable(Storage.Temp(1), 1);
            block.Statements.Add(new Define(ImageBase + TextRva, exVar, new Read(X64Registers.GprRcx, 64)));
            block.Statements.Add(new Store(ImageBase + TextRva + 2, new FrameAddress(-0x20), new Use(exVar, 64)));
            if (interleaveCall)
            {
                block.Statements.Add(new Call(ImageBase + TextRva + 6, CallKind.Direct, new Const(ImageBase + TextRva + 0x100, 64)));
            }
            block.Statements.Add(new Call(ImageBase + TextRva + 0x10, CallKind.Direct, new Const(throwAddr, 64))
            {
                Op = new(OpKind.Import, "_CxxThrowException"),
                Arguments = [new FrameAddress(-0x20), new Const(ImageBase + throwInfoRva, 64)],
                DoesNotReturn = true,
            });
            return fn;
        }

        var posFn = BuildThrowCfg(goodInfo, interleaveCall: false);
        var posMatches = ManagedThrowNormalizer.Analyze(facts, posFn);
        check.True(posMatches is [{ Proven: true, IsEmptyRethrow: false }],
            "正例：Win64 栈上 8 字节 wrapper 写入与 _CxxThrowException 配对成功");
        var report = new IdiomResult();
        check.True(ManagedThrowNormalizer.Run(facts, posFn, report)
            && posFn.Blocks[0].Statements.OfType<Call>().Any(c => c.Op?.Kind == OpKind.ThrowManaged),
            "正例：ManagedThrowNormalizer.Run 将栈 wrapper 改写为 ThrowManaged");

        var negBadRtti = BuildThrowCfg(badInfo, interleaveCall: false);
        check.True(ManagedThrowNormalizer.Analyze(facts, negBadRtti) is [{ Proven: false }],
            "反例：非 wrapper ThrowInfo 的栈抛出不得归一为 ThrowManaged");

        var negInterleaved = BuildThrowCfg(goodInfo, interleaveCall: true);
        check.True(ManagedThrowNormalizer.Analyze(facts, negInterleaved) is [{ Proven: false }],
            "反例：写入与 _CxxThrowException 之间插入其他调用时拒绝配对");
    }

    private sealed class StubLayouts : ITypeLayouts
    {
        public TypeLayout? Of(DefinitionRef type) => null;
        public (int Size, int Alignment) SizeAndAlignment(TypeRef type) => (8, 8);
        public (int Size, int Alignment)? TrySizeAndAlignment(TypeRef type) => (8, 8);
    }

    private sealed class StubScan(ICodeMap map) : ICodeScan
    {
        public ICodeMap Map => map;
        public IReadOnlyList<CodeRef> All => [];
        public IReadOnlyList<(ulong Site, ulong Target)> EscapingConditionals => [];
        public ReadOnlySpan<CodeRef> Of(int function) => [];
        public FunctionShape ShapeOf(int function) => new(0, 0, 1, 0);
    }

    /// <summary>生成最小有效 PE32+（.text/.rdata/.data/.pdata）映像字节，供白盒测试构建合成用例。</summary>
    internal sealed class SyntheticPeBuilder
    {
        private readonly byte[] text = new byte[SectionFileStride];
        private readonly byte[] rdata = new byte[SectionFileStride];
        private readonly byte[] data = new byte[SectionFileStride];
        private readonly byte[] pdata = new byte[SectionFileStride];
        private uint textPos;
        private uint rdataPos = 0x100;
        private uint dataPos;
        private uint pdataPos;
        private readonly List<(string Dll, string Name, uint IatSlotRva)> imports = [];

        public uint AllocText(uint size)
        {
            textPos = (textPos + 15u) & ~15u;
            var rva = TextRva + textPos;
            textPos += size;
            return rva;
        }

        public void WriteText(uint rva, params byte[] bytes) => bytes.CopyTo(text, (int)(rva - TextRva));
        public void WriteTextI32(uint rva, int value) => BinaryPrimitives.WriteInt32LittleEndian(text.AsSpan((int)(rva - TextRva), 4), value);

        private uint AllocRdata(int size, int align = 4)
        {
            rdataPos = (uint)((rdataPos + align - 1) & ~(align - 1));
            var rva = RdataRva + rdataPos;
            rdataPos += (uint)size;
            return rva;
        }

        private uint AllocData(int size, int align = 8)
        {
            dataPos = (uint)((dataPos + align - 1) & ~(align - 1));
            var rva = DataRva + dataPos;
            dataPos += (uint)size;
            return rva;
        }

        public uint AddImport(string dll, string symbol)
        {
            var slotRva = AllocRdata(16, 8);
            imports.Add((dll, symbol, slotRva));
            return slotRva;
        }

        public uint AddTypeDescriptor(string mangledName)
        {
            var nameBytes = Encoding.ASCII.GetBytes(mangledName + "\0");
            var rva = AllocData(16 + nameBytes.Length, 8);
            nameBytes.CopyTo(data, (int)(rva - DataRva + 16));
            return rva;
        }

        public uint AddThrowInfo(uint attrs, uint unwindRva, uint fwdRva, (uint Props, uint TdRva, uint Size, uint CopyRva)[] catchables)
        {
            var ctRvas = new uint[catchables.Length];
            for (var i = 0; i < catchables.Length; i++)
            {
                var c = catchables[i];
                var ctRva = AllocRdata(28, 4);
                var s = rdata.AsSpan((int)(ctRva - RdataRva), 28);
                BinaryPrimitives.WriteUInt32LittleEndian(s.Slice(0, 4), c.Props);
                BinaryPrimitives.WriteUInt32LittleEndian(s.Slice(4, 4), c.TdRva);
                BinaryPrimitives.WriteInt32LittleEndian(s.Slice(8, 4), 0);
                BinaryPrimitives.WriteInt32LittleEndian(s.Slice(12, 4), -1);
                BinaryPrimitives.WriteInt32LittleEndian(s.Slice(16, 4), 0);
                BinaryPrimitives.WriteUInt32LittleEndian(s.Slice(20, 4), c.Size);
                BinaryPrimitives.WriteUInt32LittleEndian(s.Slice(24, 4), c.CopyRva);
                ctRvas[i] = ctRva;
            }
            var ctaRva = AllocRdata(4 + catchables.Length * 4, 4);
            BinaryPrimitives.WriteUInt32LittleEndian(rdata.AsSpan((int)(ctaRva - RdataRva), 4), (uint)catchables.Length);
            for (var i = 0; i < ctRvas.Length; i++)
                BinaryPrimitives.WriteUInt32LittleEndian(rdata.AsSpan((int)(ctaRva - RdataRva + 4 + i * 4), 4), ctRvas[i]);

            var tiRva = AllocRdata(16, 4);
            var ts = rdata.AsSpan((int)(tiRva - RdataRva), 16);
            BinaryPrimitives.WriteUInt32LittleEndian(ts.Slice(0, 4), attrs);
            BinaryPrimitives.WriteUInt32LittleEndian(ts.Slice(4, 4), unwindRva);
            BinaryPrimitives.WriteUInt32LittleEndian(ts.Slice(8, 4), fwdRva);
            BinaryPrimitives.WriteUInt32LittleEndian(ts.Slice(12, 4), ctaRva);
            return tiRva;
        }

        public uint AllocDataU32(uint value)
        {
            var rva = AllocRdata(4, 4);
            BinaryPrimitives.WriteUInt32LittleEndian(rdata.AsSpan((int)(rva - RdataRva), 4), value);
            return rva;
        }

        public uint AddUnwindInfo(byte[] codePairs, byte frameReg = 0, byte frameOff = 0, uint? handlerRva = null, uint[]? handlerDataWords = null)
        {
            var codeSlots = codePairs.Length / 2;
            var alignedSlots = (codeSlots + 1) & ~1;
            var dataBytes = handlerDataWords?.Length * 4 ?? 0;
            var extraBytes = handlerRva is not null ? 4 + dataBytes : 0;
            var rva = AllocRdata(4 + alignedSlots * 2 + extraBytes, 4);
            var off = (int)(rva - RdataRva);
            byte flags = handlerRva is not null ? (byte)0x01 : (byte)0x00;
            rdata[off] = (byte)(1 | (flags << 3));
            rdata[off + 1] = 4;
            rdata[off + 2] = (byte)codeSlots;
            rdata[off + 3] = (byte)((frameReg & 0x0F) | ((frameOff & 0x0F) << 4));
            codePairs.CopyTo(rdata, off + 4);
            if (handlerRva is { } h)
            {
                BinaryPrimitives.WriteUInt32LittleEndian(rdata.AsSpan(off + 4 + alignedSlots * 2, 4), h);
                if (handlerDataWords is not null)
                    for (var i = 0; i < handlerDataWords.Length; i++)
                        BinaryPrimitives.WriteUInt32LittleEndian(rdata.AsSpan(off + 8 + alignedSlots * 2 + i * 4, 4), handlerDataWords[i]);
            }
            return rva;
        }

        public uint AddFh4FuncInfo(
            byte header,
            (int nextState, byte kind, uint actRva, uint objOffset)[] unwindActions,
            (uint low, uint high, uint catchHigh, (uint adj, uint? typeRva, uint catchObjOffset, uint entryRva, uint[] contOffs)[] handlers)[] tries,
            (uint delta, int state)[] ipStates)
        {
            var buf = new List<byte>();
            void WriteUInt(uint v)
            {
                if (v <= 0x7F) buf.Add((byte)(v << 1));
                else if (v <= 0x3FFF) { uint e = (v << 2) | 1; buf.Add((byte)e); buf.Add((byte)(e >> 8)); }
                else { buf.Add(0x0F); buf.AddRange(BitConverter.GetBytes(v)); }
            }
            void WriteI32(int v) => buf.AddRange(BitConverter.GetBytes(v));

            uint uwRva = 0;
            if (unwindActions.Length > 0)
            {
                buf.Clear();
                WriteUInt((uint)unwindActions.Length);
                var statePos = new Dictionary<int, int> { [-1] = buf.Count - 1 };
                for (var state = 0; state < unwindActions.Length; state++)
                {
                    var a = unwindActions[state];
                    var entryPos = buf.Count;
                    var back = (uint)(entryPos - statePos[a.nextState]);
                    WriteUInt((back << 2) | (a.kind & 3u));
                    if (a.kind is 1 or 2) { WriteI32((int)a.actRva); WriteUInt(a.objOffset); }
                    else if (a.kind == 3) { WriteUInt(a.objOffset); }
                    statePos[state] = entryPos;
                }
                uwRva = AllocRdata(buf.Count, 4);
                buf.ToArray().CopyTo(rdata, (int)(uwRva - RdataRva));
            }

            uint tbRva = 0;
            if (tries.Length > 0)
            {
                var hmRvas = new uint[tries.Length];
                for (var ti = 0; ti < tries.Length; ti++)
                {
                    buf.Clear();
                    var hs = tries[ti].handlers;
                    WriteUInt((uint)hs.Length);
                    foreach (var h in hs)
                    {
                        byte f = 0;
                        if (h.adj != 0) f |= 0x01;
                        if (h.typeRva is not null) f |= 0x02;
                        if (h.catchObjOffset != 0) f |= 0x04;
                        f |= (byte)((h.contOffs.Length & 0x03) << 4);
                        buf.Add(f);
                        if (h.adj != 0) WriteUInt(h.adj);
                        if (h.typeRva is { } tr) WriteI32((int)tr);
                        if (h.catchObjOffset != 0) WriteUInt(h.catchObjOffset);
                        WriteI32((int)h.entryRva);
                        foreach (var c in h.contOffs) WriteUInt(c);
                    }
                    hmRvas[ti] = AllocRdata(buf.Count, 4);
                    buf.ToArray().CopyTo(rdata, (int)(hmRvas[ti] - RdataRva));
                }
                buf.Clear();
                WriteUInt((uint)tries.Length);
                for (var ti = 0; ti < tries.Length; ti++)
                {
                    var t = tries[ti];
                    WriteUInt(t.low);
                    WriteUInt(t.high);
                    WriteUInt(t.catchHigh);
                    WriteI32((int)hmRvas[ti]);
                }
                tbRva = AllocRdata(buf.Count, 4);
                buf.ToArray().CopyTo(rdata, (int)(tbRva - RdataRva));
            }

            uint ipRva = 0;
            if (ipStates.Length > 0)
            {
                buf.Clear();
                WriteUInt((uint)ipStates.Length);
                foreach (var (d, s) in ipStates)
                {
                    WriteUInt(d);
                    WriteUInt((uint)(s + 1));
                }
                ipRva = AllocRdata(buf.Count, 4);
                buf.ToArray().CopyTo(rdata, (int)(ipRva - RdataRva));
            }

            buf.Clear();
            buf.Add(header);
            if ((header & 0x08) != 0) WriteI32((int)uwRva);
            if ((header & 0x10) != 0) WriteI32((int)tbRva);
            if ((header & 0x20) != 0) WriteI32((int)ipRva);
            var infoRva = AllocRdata(buf.Count, 4);
            buf.ToArray().CopyTo(rdata, (int)(infoRva - RdataRva));
            return infoRva;
        }

        public void AddRuntimeFunction(uint beginRva, uint endRva, uint unwindRva)
        {
            var s = pdata.AsSpan((int)pdataPos, 12);
            BinaryPrimitives.WriteUInt32LittleEndian(s.Slice(0, 4), beginRva);
            BinaryPrimitives.WriteUInt32LittleEndian(s.Slice(4, 4), endRva);
            BinaryPrimitives.WriteUInt32LittleEndian(s.Slice(8, 4), unwindRva);
            pdataPos += 12;
        }

        /// <summary>codeSection 为代码节的名称；copyToText 把一段只读数据原样复制到代码节，用来构造内容合法但位置不对的数据。</summary>
        public ImageDocument Build(string codeSection = ".text", (uint FromRva, uint ToRva, int Size)? copyToText = null)
        {
            if (copyToText is { } copy) rdata.AsSpan((int)(copy.FromRva - RdataRva), copy.Size).CopyTo(text.AsSpan((int)(copy.ToRva - TextRva)));
            // 构建导入目录 (.idata 放在 .rdata 内)
            uint importDirRva = 0, importDirSize = 0;
            if (imports.Count > 0)
            {
                var descs = new List<(uint iltRva, uint dllNameRva, uint iatRva)>();
                foreach (var (dll, symbol, slotRva) in imports)
                {
                    var dllBytes = Encoding.ASCII.GetBytes(dll + "\0");
                    var dllNameRva = AllocRdata(dllBytes.Length, 1);
                    dllBytes.CopyTo(rdata, (int)(dllNameRva - RdataRva));

                    var iltRva = AllocRdata(16, 8);
                    var symBytes = Encoding.ASCII.GetBytes(symbol + "\0");
                    var hintNameRva = AllocRdata(2 + symBytes.Length, 2);
                    symBytes.CopyTo(rdata, (int)(hintNameRva - RdataRva + 2));
                    BinaryPrimitives.WriteUInt64LittleEndian(rdata.AsSpan((int)(iltRva - RdataRva), 8), hintNameRva);
                    BinaryPrimitives.WriteUInt64LittleEndian(rdata.AsSpan((int)(slotRva - RdataRva), 8), hintNameRva);
                    descs.Add((iltRva, dllNameRva, slotRva));
                }
                importDirSize = (uint)((descs.Count + 1) * 20);
                importDirRva = AllocRdata((int)importDirSize, 4);
                for (var i = 0; i < descs.Count; i++)
                {
                    var d = rdata.AsSpan((int)(importDirRva - RdataRva + i * 20), 20);
                    BinaryPrimitives.WriteUInt32LittleEndian(d.Slice(0, 4), descs[i].iltRva);
                    BinaryPrimitives.WriteUInt32LittleEndian(d.Slice(12, 4), descs[i].dllNameRva);
                    BinaryPrimitives.WriteUInt32LittleEndian(d.Slice(16, 4), descs[i].iatRva);
                }
            }

            const int peOffset = 0x80;
            const int optOffset = peOffset + 24;
            const int dirCount = 16;
            const int optSize = 112 + dirCount * 8;
            const int secOffset = optOffset + optSize;
            const int headerSize = 0x400;
            var image = new byte[headerSize + 4 * SectionFileStride];

            image[0] = (byte)'M'; image[1] = (byte)'Z';
            BinaryPrimitives.WriteUInt32LittleEndian(image.AsSpan(0x3C, 4), peOffset);
            image[peOffset] = (byte)'P'; image[peOffset + 1] = (byte)'E';
            BinaryPrimitives.WriteUInt16LittleEndian(image.AsSpan(peOffset + 4, 2), 0x8664); // AMD64
            BinaryPrimitives.WriteUInt16LittleEndian(image.AsSpan(peOffset + 6, 2), 4);      // 4 sections
            BinaryPrimitives.WriteUInt16LittleEndian(image.AsSpan(peOffset + 20, 2), optSize);
            BinaryPrimitives.WriteUInt16LittleEndian(image.AsSpan(peOffset + 22, 2), 0x2022);

            BinaryPrimitives.WriteUInt16LittleEndian(image.AsSpan(optOffset, 2), 0x020B); // PE32+
            BinaryPrimitives.WriteUInt64LittleEndian(image.AsSpan(optOffset + 24, 8), ImageBase);
            BinaryPrimitives.WriteUInt32LittleEndian(image.AsSpan(optOffset + 32, 4), 0x1000); // SectionAlignment
            BinaryPrimitives.WriteUInt32LittleEndian(image.AsSpan(optOffset + 36, 4), 0x0200); // FileAlignment
            BinaryPrimitives.WriteUInt32LittleEndian(image.AsSpan(optOffset + 56, 4), 0x5000); // SizeOfImage
            BinaryPrimitives.WriteUInt32LittleEndian(image.AsSpan(optOffset + 60, 4), headerSize);
            BinaryPrimitives.WriteUInt32LittleEndian(image.AsSpan(optOffset + 108, 4), dirCount);

            if (importDirRva != 0)
            {
                BinaryPrimitives.WriteUInt32LittleEndian(image.AsSpan(optOffset + 112 + 1 * 8, 4), importDirRva);
                BinaryPrimitives.WriteUInt32LittleEndian(image.AsSpan(optOffset + 116 + 1 * 8, 4), importDirSize);
            }
            if (pdataPos != 0)
            {
                BinaryPrimitives.WriteUInt32LittleEndian(image.AsSpan(optOffset + 112 + 3 * 8, 4), PdataRva);
                BinaryPrimitives.WriteUInt32LittleEndian(image.AsSpan(optOffset + 116 + 3 * 8, 4), pdataPos);
            }

            void WriteSection(int idx, string name, uint rva, uint fileOff, byte[] content, uint chars)
            {
                var s = image.AsSpan(secOffset + idx * 40, 40);
                Encoding.ASCII.GetBytes(name).CopyTo(s);
                BinaryPrimitives.WriteUInt32LittleEndian(s.Slice(8, 4), (uint)content.Length);
                BinaryPrimitives.WriteUInt32LittleEndian(s.Slice(12, 4), rva);
                BinaryPrimitives.WriteUInt32LittleEndian(s.Slice(16, 4), (uint)content.Length);
                BinaryPrimitives.WriteUInt32LittleEndian(s.Slice(20, 4), fileOff);
                BinaryPrimitives.WriteUInt32LittleEndian(s.Slice(36, 4), chars);
                content.CopyTo(image, (int)fileOff);
            }

            WriteSection(0, codeSection, TextRva, headerSize + 0 * SectionFileStride, text, 0x60000020);
            WriteSection(1, ".rdata", RdataRva, headerSize + 1 * SectionFileStride, rdata, 0x40000040);
            WriteSection(2, ".data", DataRva, headerSize + 2 * SectionFileStride, data, 0xC0000040);
            WriteSection(3, ".pdata", PdataRva, headerSize + 3 * SectionFileStride, pdata, 0x40000040);

            return ImageDocument.Parse(image);
        }
    }
}
