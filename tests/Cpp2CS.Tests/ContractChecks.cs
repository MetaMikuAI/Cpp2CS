using System.Reflection;
using Cpp2CS.Facts;
using Cpp2CS.Idioms;
using Cpp2CS.Ir;
using Cpp2CS.Machine.Flow;
using Cpp2CS.Machine.Storage;
using Cpp2CS.Recovery;
using Cpp2CS.Recovery.Memory;
using Cpp2CS.Recovery.Values;

namespace Cpp2CS.Tests;

/// <summary>平台合同自检：目标数据布局、ARM64 调用约定与 C 原型签名槽位分配。</summary>
internal static class ContractChecks
{
    private sealed class EmptyCodeMap : ICodeMap
    {
        public ImageDocument Image => null!;
        public IReadOnlyList<CodeFunction> Functions => [];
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
    }

    internal sealed class ConventionMachine(Architecture architecture, CallingConvention convention) : IMachine
    {
        public Architecture Architecture => architecture;
        public ImageDocument Image => null!;
        public CallingConvention Convention => convention;
        public IExceptionContract Exceptions { get; } = new StandardExceptionContract(new ExceptionEntryAbi(convention.IntegerResults[0], convention.IntegerResults.Length > 1 ? convention.IntegerResults[1] : null));
        public IStackGuardContract StackGuard => NullStackGuardContract.Instance;
        public bool HasGlobalDataReference(ulong start, ulong end) => false;
        public int Lift(ulong address, List<Stmt> output) => 0;
    }

    private sealed class EmptyLayouts : ITypeLayouts
    {
        public TypeLayout? Of(DefinitionRef type) => null;
        public (int Size, int Alignment) SizeAndAlignment(TypeRef type) => (0, 1);
        public (int Size, int Alignment)? TrySizeAndAlignment(TypeRef type) => null;
    }

    public static int Run()
    {
        var check = new Assertions();
        CheckDataLayouts(check);
        CheckArm64Convention(check);
        CheckSignatures(check);
        CheckManagedAbi(check);
        CheckHelperContracts(check);
        CheckExceptionContract(check);
        CheckNativeContracts(check);
        CheckStackArgumentOffsets(check);
        CheckResultBufferReturnedInIntegerResult(check);
        CheckPrivateHomeSpacePromotion(check);
        CheckZeroPhiWidth(check);
        CheckSymAlgebraAndWideDivision(check);
        CheckStackPassedIndirectArgument(check);
        CheckPrivateSpills(check);
        CheckPartialOverwriteEscape(check);
        CheckRetainedRegisters(check);
        CheckShadowSpace(check);
        CheckStackPointers(check);
        CheckJumpTableIndexTyping(check);
        ArrayAddressChecks.Run(check);
        ArrayLengthChecks.Run(check);
        MovingAddressChecks.Run(check);
        LinearFormChecks.Run(check);
        LocationChecks.Run(check);
        LeafPhiChecks.Run(check);
        UncheckedArrayChecks.Run(check);
        PointerEmissionChecks.Run(check);
        InstanceDefinitionChecks.Run(check);
        EscapedBufferChecks.Run(check);
        PlaceholderChecks.Run(check);
        NarrowSelectChecks.Run(check);
        NarrowAccessChecks.Run(check);
        CheckUnboxGuardAcrossFrameStore(check);
        CheckPromotedConstructorGuard(check);
        FlowChecks.Run(check);
        ValueTypeCallChecks.Run(check);
        ReferenceConversionChecks.Run(check);
        ClassInitializationChecks.Run(check);
        ClassLayoutChecks.Run(check);
        FormatChecks.Run(check);
        SharedComputationChecks.Run(check);
        BorrowedZeroChecks.Run(check);
        AddressEmissionChecks.Run(check);
        InternalCallAndHelperChecks.Run(check);
        ExternCallChecks.Run(check);
        FlowEntryChecks.Run(check);
        ReinterpretChecks.Run(check);
        CallFactsChecks.Run(check);
        ConditionalDefinitionChecks.Run(check);
        LoweringChecks.Run(check);
        ReadonlyAccessChecks.Run(check);
        InlineCandidateChecks.Run(check);
        InlineRulesChecks.Run(check);
        InterfaceProtectionChecks.Run(check);
        IndirectCallChecks.Run(check);
        DelegateCallChecks.Run(check);
        InterfaceDispatchChecks.Run(check);
        ConstrainedCallChecks.Run(check);
        ConstrainedReceiverChecks.Run(check);
        FoldedCallChecks.Run(check);
        WholeAccessChecks.Run(check);
        Arm64ExceptionChecks.Run(check);
        WaistChecks.Run(check);
        CanonicalFormChecks.Run(check);
        RegionChecks.Run(check);
        FlagConditionChecks.Run(check);
        PairedCodeChecks.Run(check);
        ExceptionStackChecks.Run(check);
        FrameModelChecks.Run(check);
        FrameReachChecks.Run(check);
        CallOperandChecks.Run(check);
        OutgoingSlotChecks.Run(check);
        AssemblyReachChecks.Run(check);
        FrameEscapeChecks.Run(check);
        ExceptionTopChecks.Run(check);
        FoldedResultContentChecks.Run(check);
        CopyLoopChecks.Run(check);
        NormalizedShapeChecks.Run(check);
        RuntimeCalleeChecks.Run(check);
        StaticMathChecks.Run(check);
        Win64ExceptionChecks.Run(check);
        SemanticHelperProviderChecks.Run(check);
        SourceProjectLegalityChecks.Run(check);
        ReadabilityChecks.Run(check);
        UnregisteredObservationChecks.Run(check);
        MethodGuardChecks.Run(check);
        SharedSubtermChecks.Run(check);
        PlatformReportChecks.Run(check);
        AccessReportChecks.Run(check);
        ConditionalAddressChecks.Run(check);
        FloatSignBitChecks.Run(check);
        ScalarJoinChecks.Run(check);
        SharedEntryChecks.Run(check);
        MergedPathChecks.Run(check);
        CallTargetChecks.Run(check);
        SplitWriteChecks.Run(check);
        StackSharingChecks.Run(check);
        InlinedCheckChecks.Run(check);
        CallChoiceChecks.Run(check);
        return check.Finish("平台合同");
    }

    private static void CheckDataLayouts(Assertions check)
    {
        var arm64 = TargetDataLayout.ElfArm64;
        check.True(arm64.Architecture == Architecture.Arm64 && arm64.TargetAbi == TargetAbi.Itanium, "ElfArm64 架构与 ABI");
        check.Equal(8, arm64.PointerSize, "ElfArm64 指针宽度");
        check.Equal(64, arm64.PointerBits, "ElfArm64 指针位数");
        check.Equal(16, arm64.ObjectHeaderSize, "ElfArm64 对象头大小");
        check.Equal(0x10, arm64.ArrayBoundsOffset, "ElfArm64 数组 bounds 偏移");
        check.Equal(0x18, arm64.ArrayLengthOffset, "ElfArm64 数组长度偏移");
        check.Equal(0x20, arm64.ArrayDataOffset, "ElfArm64 数组数据偏移");
        check.Equal(0x10, arm64.ArrayBoundSize, "ElfArm64 数组维界大小");
        check.True(arm64.IsArrayLength(0x18, 32) && arm64.IsArrayLength(0x18, 64) && !arm64.IsArrayLength(0x18, 16),
            "ElfArm64 数组长度只接受 32 位或指针宽度");
        check.Equal(0x10, arm64.StringLengthOffset, "ElfArm64 字符串长度偏移");
        check.Equal(0x14, arm64.StringCharsOffset, "ElfArm64 字符串字符偏移");
        check.True(arm64.IsStringLength(0x10, 32) && !arm64.IsStringLength(0x10, 64), "ElfArm64 字符串长度宽度");
        check.Equal(0x1000UL, arm64.PointerSlotStart(0x1007), "ElfArm64 指针槽起始地址");

        var elfX64 = TargetDataLayout.ElfX64;
        check.True(elfX64.Architecture == Architecture.X64 && elfX64.TargetAbi == TargetAbi.Itanium, "ElfX64 架构与 ABI");
        check.Equal(8, elfX64.PointerSize, "ElfX64 指针宽度");
        check.True(elfX64.IsLittleEndian && elfX64.ReusesBaseTailPadding, "ElfX64 字节序与基类尾部填充复用");
        var peX64 = TargetDataLayout.PeX64;
        check.True(peX64.Architecture == Architecture.X64 && peX64.TargetAbi == TargetAbi.Msvc, "PeX64 架构与 ABI");
        check.Equal(8, peX64.PointerSize, "PeX64 指针宽度");
        check.True(peX64.IsLittleEndian && !peX64.ReusesBaseTailPadding, "PeX64 字节序与基类尾部填充复用");
        check.True(arm64.IsLittleEndian, "ElfArm64 为小端");

        check.True(ReferenceEquals(arm64, TargetDataLayout.For(Architecture.Arm64, TargetAbi.Itanium)), "For 返回 ElfArm64 预设");
        check.True(ReferenceEquals(elfX64, TargetDataLayout.For(Architecture.X64, TargetAbi.Itanium)), "For 返回 ElfX64 预设");
        check.True(ReferenceEquals(peX64, TargetDataLayout.For(Architecture.X64, TargetAbi.Msvc)), "For 返回 PeX64 预设");
        check.True(Throws(() => TargetDataLayout.For(Architecture.Arm64, TargetAbi.Msvc)), "不支持的目标组合抛出");

        check.True(ReferenceEquals(RuntimeLayoutTable.Get(arm64), RuntimeLayoutTable.Get(TargetAbi.Itanium)), "布局表按数据布局查询 Itanium");
        check.True(ReferenceEquals(RuntimeLayoutTable.Get(peX64), RuntimeLayoutTable.Get(TargetAbi.Msvc)), "布局表按数据布局查询 MSVC");
        check.True(ReferenceEquals(RuntimeLayoutTable.Get(peX64, "2022.3"), RuntimeLayoutTable.Get(peX64)), "布局表数据布局重载接受版本系列");
        check.True(Throws(() => RuntimeLayoutTable.Get(peX64, "未登记")), "布局表未登记版本系列抛出");
    }

    private static void CheckArm64Convention(Assertions check)
    {
        var machine = new Arm64Machine(new EmptyCodeMap());
        var convention = machine.Convention;
        var layout = TargetDataLayout.ElfArm64;
        check.Equal(Architecture.Arm64, machine.Architecture, "ARM64 机器架构");
        check.Equal(Storage.Gpr(31), convention.StackPointer, "ARM64 StackPointer");
        check.True(convention.FramePointer == Storage.Gpr(29), "ARM64 FramePointer");
        check.True(convention.ReturnLink == Storage.Gpr(30), "ARM64 ReturnLink");
        check.True(!convention.ReturnAddressOnStack, "ARM64 返回地址不在栈上");
        check.Equal(0, convention.IncomingStackArgumentOffset(layout), "ARM64 入口栈实参偏移");
        check.Equal(0, convention.CallStackArgumentOffset(layout, false), "ARM64 调用栈实参偏移");
        check.Equal(0, convention.CallStackArgumentOffset(layout, true), "ARM64 尾调用栈实参偏移");
        check.Equal(0, convention.HomeSpaceStart(layout), "ARM64 归位空间起点");
        check.True(convention.IncomingStackParametersPrivate, "ARM64 入口栈实参归被调方私有");
        check.True(convention.ByValueCopyPrivate, "ARM64 按值副本归被调方私有");
        check.Equal(0, convention.RedZoneSize, "ARM64 红区");
        check.Equal(0, convention.ShadowSpaceSize, "ARM64 影子空间");
        check.True(!convention.PositionalSlots, "ARM64 整数与浮点实参分槽");
        check.Equal(NarrowIntegerExtension.None, convention.NarrowArgumentExtension, "ARM64 窄实参扩展");
        check.Equal(NarrowIntegerExtension.None, convention.NarrowReturnExtension, "ARM64 窄返回值扩展");
        check.True(!convention.ResultBufferReturnedInIntegerResult, "ARM64 返回缓冲区不写入整数结果");
        check.True(convention.PreservedIntegers.SequenceEqual(Enumerable.Range(19, 11).Select(Storage.Gpr)), "ARM64 保留通用寄存器");
        check.Equal(0, convention.PreservedVectors.Count, "ARM64 保留向量寄存器");
        check.True(convention.IntegerArguments.SequenceEqual(Enumerable.Range(0, 8).Select(Storage.Gpr)), "ARM64 整数实参寄存器");
        check.True(convention.FloatArguments.SequenceEqual(Enumerable.Range(0, 8).Select(Storage.Vec)), "ARM64 浮点实参寄存器");
        check.True(convention.UnboundReceiver is { Width: 64, Offset: 0 } unbound && unbound.Register == Storage.Gpr(0) && unbound.Register == convention.IntegerArguments[0],
            "ARM64 未绑定接收者位置");
        check.True(convention.GeneralRegisters.Count == 31 && convention.GeneralRegisters.All(r => r.Bank == Bank.Gpr)
            && convention.GeneralRegisters.Select(r => r.Index).SequenceEqual(Enumerable.Range(0, 31)), "ARM64 通用寄存器为 x0..x30 共 31 个");
        check.True(convention.IndirectResult == Storage.Gpr(8), "ARM64 返回缓冲区寄存器");
        check.True(convention.IntegerResults.SequenceEqual([Storage.Gpr(0), Storage.Gpr(1)]), "ARM64 整数结果寄存器");
        check.True(convention.FloatResults.SequenceEqual(Enumerable.Range(0, 4).Select(Storage.Vec)), "ARM64 浮点结果寄存器");
        Storage[] clobbered =
        [
            .. Enumerable.Range(0, 19).Select(Storage.Gpr),
            Storage.Gpr(30),
            .. Enumerable.Range(0, 8).Select(Storage.Vec),
            .. Enumerable.Range(16, 16).Select(Storage.Vec),
            Storage.Flags,
        ];
        check.True(convention.Clobbered.SequenceEqual(clobbered), "ARM64 破坏寄存器");
        check.True(convention.LowHalfPreserved.SequenceEqual(Enumerable.Range(8, 8).Select(Storage.Vec)), "ARM64 低半保留向量寄存器");
    }

    private static void CheckSignatures(Assertions check)
    {
        var arm64 = new Arm64Machine(new EmptyCodeMap()).Convention;
        var mixed = arm64.CCallSignature([CArgKind.Integer, CArgKind.Float, CArgKind.Float, CArgKind.Integer], CArgKind.Integer, "mixed");
        check.True(mixed.Reads.SequenceEqual([Storage.Gpr(0), Storage.Vec(0), Storage.Vec(1), Storage.Gpr(1)]), "分槽整数与浮点各自递增");
        check.True(mixed.Results.SequenceEqual([Storage.Gpr(0)]), "整数返回值取首个整数结果寄存器");
        check.Equal("mixed", mixed.Source, "签名保留来源");
        check.True(new CallSignature([], [], "x") { MethodInfo = Storage.Gpr(2) }.MethodInfo == Storage.Gpr(2), "签名保留 MethodInfo 寄存器");

        var floats = arm64.CCallSignature([CArgKind.Float, CArgKind.Float], CArgKind.Float, "floats");
        check.True(floats.Reads.SequenceEqual([Storage.Vec(0), Storage.Vec(1)]) && floats.Results.SequenceEqual([Storage.Vec(0)]),
            "浮点返回值取首个浮点结果寄存器");
        var none = arm64.CCallSignature([], CArgKind.Void, "void");
        check.True(none.Reads.Length == 0 && none.Results.Length == 0 && none.Source == "void", "无实参与无返回值");

        var overflow = arm64.CCallSignature(
            [CArgKind.Integer, CArgKind.Integer, CArgKind.Integer, CArgKind.Integer, CArgKind.Integer,
             CArgKind.Integer, CArgKind.Integer, CArgKind.Integer, CArgKind.Integer, CArgKind.Float],
            CArgKind.Void, "overflow");
        check.True(overflow.Reads.SequenceEqual([.. Enumerable.Range(0, 8).Select(Storage.Gpr), Storage.Slot(0), Storage.Vec(0)]),
            "分槽超出整数寄存器槽的实参走栈，浮点计数不受影响");
        var floatOverflow = arm64.CCallSignature(
            [CArgKind.Float, CArgKind.Float, CArgKind.Float, CArgKind.Float, CArgKind.Float, CArgKind.Float,
             CArgKind.Float, CArgKind.Float, CArgKind.Float, CArgKind.Integer],
            CArgKind.Void, "float-overflow");
        check.True(floatOverflow.Reads.SequenceEqual([.. Enumerable.Range(0, 8).Select(Storage.Vec), Storage.Slot(0), Storage.Gpr(0)]),
            "分槽超出浮点寄存器槽的实参走栈，整数计数不受影响");

        var positional = PositionalConvention();
        var shared = positional.CCallSignature([CArgKind.Integer, CArgKind.Integer, CArgKind.Float, CArgKind.Float], CArgKind.Integer, "shared");
        check.True(shared.Reads.SequenceEqual([Storage.Gpr(0), Storage.Gpr(1), Storage.Vec(2), Storage.Vec(3)]),
            "按位置共享槽时整数与浮点按实参序号取寄存器");
        check.True(shared.Results.SequenceEqual([Storage.Gpr(0)]), "按位置共享槽的整数返回值");
        var truncated = positional.CCallSignature(
            [CArgKind.Float, CArgKind.Integer, CArgKind.Float, CArgKind.Integer, CArgKind.Integer],
            CArgKind.Float, "positional-overflow");
        check.True(truncated.Reads.SequenceEqual([Storage.Vec(0), Storage.Gpr(1), Storage.Vec(2), Storage.Gpr(3), Storage.Slot(positional.ShadowSpaceSize)]),
            "按位置共享槽时超出槽位的实参走栈");
        check.True(truncated.Results.SequenceEqual([Storage.Vec(0)]), "按位置共享槽的浮点返回值");

        check.True(positional.ReturnAddressOnStack, "栈返回地址约定");
        check.Equal(8, positional.IncomingStackArgumentOffset(TargetDataLayout.PeX64), "栈返回地址入口栈实参偏移");
        check.Equal(0, positional.CallStackArgumentOffset(TargetDataLayout.PeX64, false), "普通调用栈实参偏移");
        check.Equal(8, positional.CallStackArgumentOffset(TargetDataLayout.PeX64, true), "尾调用栈实参偏移");
        check.Equal(8, positional.HomeSpaceStart(TargetDataLayout.PeX64), "影子空间的归位空间起点");
        check.True(positional.NarrowArgumentExtension == NarrowIntegerExtension.ExtendedTo32
            && positional.NarrowReturnExtension == NarrowIntegerExtension.ExtendedTo32
            && positional.ResultBufferReturnedInIntegerResult, "窄整数扩展与返回缓冲区事实保留");
        check.True(positional.PreservedIntegers.SequenceEqual([Storage.Gpr(6), Storage.Gpr(7), Storage.Gpr(8), Storage.Gpr(9)])
            && positional.PreservedVectors.SequenceEqual([Storage.Vec(6), Storage.Vec(7), Storage.Vec(8), Storage.Vec(9)]),
            "保留寄存器事实保留");
    }

    private static void CheckManagedAbi(Assertions check)
    {
        var machine = new Arm64Machine(new EmptyCodeMap());
        var layout = TargetDataLayout.ElfArm64;
        var runtimeLayout = RuntimeLayoutTable.Get(layout);
        var abi = new ManagedAbi(new EmptyLayouts(), runtimeLayout, layout, machine.Convention);
        check.True(abi is IManagedAbi, "ManagedAbi 实现 IManagedAbi");
        check.True(ReferenceEquals(abi.DataLayout, layout), "ManagedAbi 暴露目标数据布局");
        check.True(ReferenceEquals(abi.Convention, machine.Convention), "ManagedAbi 暴露调用约定");
        IManagedAbi contract = abi;
        check.Equal(ValueKind.Void, contract.Kind(new PrimitiveRef("void")), "IManagedAbi.Kind 识别 void");
        check.Equal(ValueKind.Integer, contract.Kind(new ByRefRef(new PrimitiveRef("void"))), "IManagedAbi.Kind 识别引用类别");
        check.Equal(-1, contract.Size(new PrimitiveRef("void")), "IManagedAbi.Size 无布局时为 -1");
        check.True(contract.ClassifyReturn(new PrimitiveRef("void"), out var problem) is null && problem is null, "IManagedAbi.ClassifyReturn 识别 void");
        var defaults = new ManagedAbi(new EmptyLayouts(), runtimeLayout);
        check.True(ReferenceEquals(defaults.DataLayout, TargetDataLayout.ElfArm64) && defaults.Convention.StackPointer == Storage.Gpr(31),
            "ManagedAbi 默认布局与 ARM64 调用约定");
    }

    private sealed class FixedProvider(string name, IReadOnlyDictionary<ulong, RuntimeHelper> helpers) : IHelperIdentityProvider
    {
        public string Name => name;
        public IReadOnlyDictionary<ulong, RuntimeHelper> Identify(IReadOnlyDictionary<ulong, int> callSites) => helpers;
    }

    private sealed class FixedDirectoryProvider(
        string name,
        IReadOnlyDictionary<ulong, RuntimeHelper> helpers,
        IReadOnlyDictionary<ulong, RuntimeHelper> internalCalls) : IHelperIdentityProvider, IHelperDirectory
    {
        public string Name => name;
        public IReadOnlyDictionary<ulong, RuntimeHelper> Helpers => helpers;
        public RuntimeHelper? At(ulong address) => helpers.GetValueOrDefault(address);
        public RuntimeHelper? FrozenAt(ulong address) => helpers.GetValueOrDefault(address);
        public RuntimeHelper? InternalCall(ulong address) => internalCalls.GetValueOrDefault(address);
        public IReadOnlyDictionary<ulong, RuntimeHelper> Identify(IReadOnlyDictionary<ulong, int> callSites) => helpers;
    }

    private static void CheckHelperContracts(Assertions check)
    {
        var initRgctx = HelperPrototypes.Fixed(HelperKind.InitMethodRgctx);
        check.True(initRgctx == new HelperPrototype(OpKind.InitMethodRgctx, 1, true), "HelperPrototypes.Fixed 识别 InitMethodRgctx");
        check.True(HelperPrototypes.Fixed(HelperKind.InitMetadata, returnsInitializedMetadata: true)
            == new HelperPrototype(OpKind.InitializeRuntimeMetadata, 1, true), "HelperPrototypes.Fixed 保留 InitMetadata 的返回值标志");
        check.True(HelperPrototypes.Fixed(HelperKind.UnwindResume) == new HelperPrototype(OpKind.ResumeUnwind, 1, false, "libunwind"),
            "HelperPrototypes.Fixed 识别 UnwindResume");
        check.True(HelperPrototypes.Fixed(HelperKind.Unknown) is null, "HelperPrototypes.Fixed 未登记种类为 null");
        check.True(HelperPrototypes.IsNoReturn(HelperKind.Throw) && !HelperPrototypes.IsNoReturn(HelperKind.ObjectNew),
            "HelperPrototypes.IsNoReturn 区分子返回与可返回种类");

        var arm64 = new Arm64Machine(new EmptyCodeMap()).Convention;
        var signature = arm64.PrototypeSignature(initRgctx!);
        check.True(signature.Reads.SequenceEqual([Storage.Gpr(0)]) && signature.Results.SequenceEqual([Storage.Gpr(0)])
            && ReferenceEquals(signature.HelperPrototype, initRgctx), "PrototypeSignature 按 helper 原型取整数实参与结果寄存器");
        var voidSignature = arm64.PrototypeSignature(HelperPrototypes.Fixed(HelperKind.ClassInit)!);
        check.True(voidSignature.Reads.SequenceEqual([Storage.Gpr(0)]) && voidSignature.Results.Length == 0,
            "PrototypeSignature 无返回值不写结果");
        check.True(new CallSignature([], [], "x") { HelperPrototype = initRgctx }.HelperPrototype == initRgctx,
            "CallSignature 保留 HelperPrototype");

        var sites = new Dictionary<ulong, int> { [0x10] = 3, [0x20] = 5, [0x30] = 2 };
        var first = new FixedProvider("first", new Dictionary<ulong, RuntimeHelper>
        {
            [0x10] = new(0x10, HelperKind.Throw, "System.NullReferenceException", "first", 3),
            [0x20] = new(0x20, HelperKind.Unknown, null, "first-unknown", 5),
            [0x30] = new(0x30, HelperKind.Unknown, null, "first-unknown", 2),
        });
        var second = new FixedProvider("second", new Dictionary<ulong, RuntimeHelper>
        {
            [0x10] = new(0x10, HelperKind.Box, null, "second", 3),
            [0x20] = new(0x20, HelperKind.ClassInit, null, "second", 5),
            [0x30] = new(0x30, HelperKind.Unknown, null, "second-unknown", 2),
        });
        var directory = HelperDirectory.Merge(sites, first, second);
        check.Equal(3, directory.Helpers.Count, "HelperDirectory 合并覆盖全部调用目标");
        check.Equal(HelperKind.Throw, directory.At(0x10)?.Kind, "前序提供者已识别时优先");
        check.Equal("first", directory.At(0x10)?.Evidence, "优先结果保留前序提供者依据");
        check.Equal(HelperKind.ClassInit, directory.At(0x20)?.Kind, "前序提供者 Unknown 时回退下一个");
        check.Equal(HelperKind.Unknown, directory.At(0x30)?.Kind, "全部提供者 Unknown 时保留 Unknown");
        check.True(ReferenceEquals(directory.FrozenAt(0x20), directory.At(0x20)), "FrozenAt 与 At 查询同一冻结目录");

        var primary = new FixedDirectoryProvider("primary", new Dictionary<ulong, RuntimeHelper>(),
            new Dictionary<ulong, RuntimeHelper>
            {
                [0x40] = new(0x40, HelperKind.ClassInit, null, "primary", 0),
                [0x50] = new(0x50, HelperKind.Unknown, null, "primary-unknown", 0),
            });
        var fallback = new FixedDirectoryProvider("fallback", new Dictionary<ulong, RuntimeHelper>(),
            new Dictionary<ulong, RuntimeHelper>
            {
                [0x40] = new(0x40, HelperKind.Box, null, "fallback", 0),
                [0x50] = new(0x50, HelperKind.NewArray, null, "fallback", 0),
            });
        var merged = HelperDirectory.Merge(new Dictionary<ulong, int>(), primary, fallback);
        check.Equal(HelperKind.ClassInit, merged.InternalCall(0x40)?.Kind, "InternalCall 按提供者优先级");
        check.Equal(HelperKind.NewArray, merged.InternalCall(0x50)?.Kind, "InternalCall 前序 Unknown 时回退下一个");
        check.True(ReferenceEquals(merged.InternalCall(0x40), merged.InternalCall(0x40)), "InternalCall 复用私有缓存");
    }

    private static void CheckExceptionContract(Assertions check)
    {
        var machine = new Arm64Machine(new EmptyCodeMap());
        var contract = machine.Exceptions;
        check.True(contract is StandardExceptionContract && ReferenceEquals(machine.Exceptions, contract), "Arm64Machine 暴露异常合同");
        check.True(contract.EntryAbi.ExceptionRegister == Storage.Gpr(0) && contract.EntryAbi.SelectorRegister == Storage.Gpr(1),
            "异常入口 ABI 为 x0/x1");
        var factory = Arm64Machine.CreateExceptionContract();
        check.True(factory.EntryAbi.ExceptionRegister == Storage.Gpr(0) && factory.EntryAbi.SelectorRegister == Storage.Gpr(1),
            "静态工厂生成 ARM64 异常合同");

        (string? Name, ExceptionCallRole Role)[] imports =
        [
            ("__cxa_begin_catch", ExceptionCallRole.BeginCatch),
            ("__cxa_end_catch", ExceptionCallRole.EndCatch),
            ("_Unwind_Resume", ExceptionCallRole.ResumeUnwind),
            ("__cxa_rethrow", ExceptionCallRole.RethrowActive),
            ("__cxa_allocate_exception", ExceptionCallRole.AllocateWrapper),
            ("__cxa_throw", ExceptionCallRole.ThrowWrapper),
            ("_ZSt9terminatev", ExceptionCallRole.Terminate),
            ("terminate", ExceptionCallRole.Terminate),
            ("memcpy", ExceptionCallRole.None),
            (null, ExceptionCallRole.None),
        ];
        foreach (var (name, role) in imports)
            check.Equal(role, contract.ClassifyImport(name), $"ClassifyImport({name ?? "null"})");

        RuntimeHelper Helper(HelperKind kind, string? detail = null) => new(0x10, kind, detail, "test", 1);
        (RuntimeHelper? Helper, ExceptionCallRole Role)[] calls =
        [
            (Helper(HelperKind.Terminate), ExceptionCallRole.Terminate),
            (Helper(HelperKind.UnwindResume), ExceptionCallRole.ResumeUnwind),
            (Helper(HelperKind.Rethrow), ExceptionCallRole.RethrowManaged),
            (Helper(HelperKind.Import, "__cxa_begin_catch"), ExceptionCallRole.BeginCatch),
            (Helper(HelperKind.Import, "__cxa_end_catch"), ExceptionCallRole.EndCatch),
            (Helper(HelperKind.Import, "_Unwind_Resume"), ExceptionCallRole.ResumeUnwind),
            (Helper(HelperKind.Import, "__cxa_rethrow"), ExceptionCallRole.RethrowActive),
            (Helper(HelperKind.Import, "__cxa_allocate_exception"), ExceptionCallRole.AllocateWrapper),
            (Helper(HelperKind.Import, "__cxa_throw"), ExceptionCallRole.ThrowWrapper),
            (Helper(HelperKind.Import, "_ZSt9terminatev"), ExceptionCallRole.Terminate),
            (Helper(HelperKind.Import, "memcpy"), ExceptionCallRole.None),
            (Helper(HelperKind.ObjectNew), ExceptionCallRole.None),
            (null, ExceptionCallRole.None),
        ];
        foreach (var (helper, role) in calls)
            check.Equal(role, contract.ClassifyCall(helper), $"ClassifyCall({helper?.ToString() ?? "null"})");

        var withCatch = new CodeFunction(0x10, 0x100, CodeRegion.Managed, BoundaryEvidence.EhFrame)
        {
            ExceptionRegions =
            [
                new ExceptionRegion(0x10, 0x20, 0x40)
                {
                    Actions =
                    [
                        new ExceptionAction(0x50, 0, 0, null, "cleanup"),
                        new ExceptionAction(0x60, 1, 0, 0x80, "typed-catch"),
                    ],
                },
                new ExceptionRegion(0x20, 0x30, 0x48)
                {
                    Actions = [new ExceptionAction(0x70, 2, 0, 0x88, "typed-catch")],
                },
            ],
        };
        var cleanupOnly = new CodeFunction(0x10, 0x100, CodeRegion.Managed, BoundaryEvidence.EhFrame)
        {
            ExceptionRegions =
            [
                new ExceptionRegion(0x10, 0x20, 0x40)
                {
                    Actions = [new ExceptionAction(0x50, 0, 0, null, "cleanup")],
                },
            ],
        };
        check.Equal(1L, contract.SelectorFilterAt(withCatch, 0x40), "SelectorFilterAt 取落地块首个 typed-catch 的 filter");
        check.Equal(2L, contract.SelectorFilterAt(withCatch, 0x48), "SelectorFilterAt 按落地块匹配区域");
        check.Equal(0L, contract.SelectorFilterAt(withCatch, 0x90), "SelectorFilterAt 无匹配落地块返回 0");
        check.Equal(0L, contract.SelectorFilterAt(cleanupOnly, 0x40), "SelectorFilterAt 仅 cleanup 返回 0");

        var standard = new StandardExceptionContract(new ExceptionEntryAbi(Storage.Gpr(4), null));
        check.Equal(1L, standard.SelectorFilterAt(withCatch, 0x40), "标准合同默认取首个 typed-catch 的 filter");
        check.Equal(0L, standard.SelectorFilterAt(cleanupOnly, 0x40), "标准合同默认仅 cleanup 返回 0");
        check.True(standard.EntryAbi.ExceptionRegister == Storage.Gpr(4) && standard.EntryAbi.SelectorRegister is null
            && standard.UnsupportedReason(withCatch) is null && !standard.IsWrapperTypeInfo(null!, 0)
            && standard.ClassifyCall(Helper(HelperKind.Terminate)) == ExceptionCallRole.None
            && standard.ClassifyImport("__cxa_throw") == ExceptionCallRole.None
            && ReferenceEquals(standard.RegionsOf(withCatch), withCatch.ExceptionRegions),
            "标准合同未提供委托时取默认实现");

        foreach (var (name, role) in imports)
        {
            check.Equal(role, Cpp2CS.Front.X64.X64Machine.ClassifyElfImport(name), $"X64 ClassifyElfImport({name ?? "null"})");
            if (name is not null)
                check.Equal(role, Cpp2CS.Front.X64.X64Machine.ClassifyElfImport(name + "@CXXABI_1.3"), $"X64 ClassifyElfImport({name}@CXXABI_1.3)");
        }
        foreach (var (helper, role) in calls)
            check.Equal(role, Cpp2CS.Front.X64.X64Machine.ClassifyElfExceptionCall(helper), $"X64 ClassifyElfExceptionCall({helper?.ToString() ?? "null"})");
        check.Equal(ExceptionCallRole.ThrowWrapper,
            Cpp2CS.Front.X64.X64Machine.ClassifyElfExceptionCall(Helper(HelperKind.Import, "__cxa_throw@CXXABI_1.3")),
            "X64 ClassifyElfExceptionCall 剥离 ELF 版本后缀");
    }

    private static CallingConvention PositionalConvention() => new()
    {
        StackPointer = Storage.Gpr(4),
        FramePointer = Storage.Gpr(5),
        ReturnLink = null,
        ShadowSpaceSize = 32,
        PositionalSlots = true,
        NarrowArgumentExtension = NarrowIntegerExtension.ExtendedTo32,
        NarrowReturnExtension = NarrowIntegerExtension.ExtendedTo32,
        ResultBufferReturnedInIntegerResult = true,
        PreservedIntegers = Enumerable.Range(6, 4).Select(Storage.Gpr).ToArray(),
        PreservedVectors = Enumerable.Range(6, 4).Select(Storage.Vec).ToArray(),
        IntegerArguments = Enumerable.Range(0, 4).Select(Storage.Gpr).ToArray(),
        FloatArguments = Enumerable.Range(0, 4).Select(Storage.Vec).ToArray(),
        IndirectResult = null,
        IntegerResults = [Storage.Gpr(0)],
        FloatResults = [Storage.Vec(0)],
        Clobbered = [Storage.Gpr(0)],
        LowHalfPreserved = [],
    };

    private static bool Throws(Action action)
    {
        try
        {
            action();
            return false;
        }
        catch (NotSupportedException)
        {
            return true;
        }
    }

    private static void CheckNativeContracts(Assertions check)
    {
        var guard = new Arm64StackGuard();
        Expr ThreadPointer() => new Intrinsic("sysreg_tpidr_el0", [], 64);
        Expr GuardLoad(ulong offset) => new Load(new Binary(BinOp.Add, ThreadPointer(), Expr.C(offset, 64), 64), 64);
        check.True(guard.IsThreadPointer(ThreadPointer()), "Arm64StackGuard 识别线程指针");
        check.True(guard.IsGuardLoad(GuardLoad(40)) && !guard.IsGuardLoad(GuardLoad(48)), "Arm64StackGuard 只接受保护槽读取");
        check.True(!guard.IsGuardLoad(new Load(ThreadPointer(), 64)), "Arm64StackGuard 拒绝直接读取线程指针");
        check.True(guard.IsFailureImport("__stack_chk_fail") && !guard.IsFailureImport("abort"), "Arm64StackGuard 只认栈校验失败符号");
        var machine = new Arm64Machine(new EmptyCodeMap());
        check.True(machine.StackGuard is Arm64StackGuard, "Arm64Machine 暴露栈保护合同");

        var codeMap = new EmptyCodeMap();
        check.True(codeMap is ICodeMap interfaceMap && !interfaceMap.IsEntry(0) && interfaceMap.EntryIndex(0) == -1 && interfaceMap.IndexOf(0) == -1,
            "ICodeMap 只读查询面完整");
        check.True(typeof(ICodeScan).IsAssignableFrom(typeof(CodeScan)) && typeof(ICodeMap).IsAssignableFrom(typeof(CodeMap)),
            "代码地图与扫描实现合同接口");

        var function = new CodeFunction(0, 4, CodeRegion.Managed, BoundaryEvidence.EhFrame);
        var patterns = NullNativeCodePatterns.Instance;
        check.True(patterns.SharedFieldTemplateWidth(0) == 0 && !patterns.IsThreadStaticLookup(0) && patterns.AdjustorThunkTarget(0) is null
            && !patterns.IsDirectTrampolineTo(0, 0) && !patterns.AreIdenticalBodies(function, function), "空原生代码模式不识别任何模式");
        var shape = NullNativeShapeEvidence.Instance;
        var key = new NativeShapeKey("h", new HashSet<ulong>(), new Dictionary<ulong, ulong>(), new HashSet<ulong>());
        check.True(shape.TryBuildKey(function, out var description) is null && description.Length == 0 && shape.Verify(0, key),
            "空形状证据不建立键也不拒绝");
        var none = NullStackGuardContract.Instance;
        check.True(!none.IsThreadPointer(ThreadPointer()) && !none.IsGuardLoad(GuardLoad(40)) && !none.IsFailureImport("__stack_chk_fail"),
            "空栈保护合同不识别任何形式");

        var defaults = new BaseFacts();
        check.True(defaults.Patterns is NullNativeCodePatterns && defaults.ShapeEvidence is NullNativeShapeEvidence && defaults.Exceptions is StandardExceptionContract,
            "事实默认使用空前端合同与标准异常合同");
        var x64Patterns = new Cpp2CS.Front.X64.X64CodePatterns(defaults);
        var x64Shape = new Cpp2CS.Front.X64.X64ShapeEvidence(defaults);
        check.True(x64Patterns.SharedFieldTemplateWidth(0) == 0 && !x64Patterns.IsThreadStaticLookup(0)
            && x64Patterns.AdjustorThunkTarget(0) is null && !x64Patterns.IsDirectTrampolineTo(0, 0)
            && x64Shape.TryBuildKey(new CodeFunction(0, 0, CodeRegion.Managed, BoundaryEvidence.EhFrame), out _) is null
            && x64Shape.Verify(0, key),
            "x64 代码模式与形状证据实现前端合同");
    }

    private sealed class StackTestLayouts : ITypeLayouts
    {
        private readonly Dictionary<TypeDef, TypeLayout> layouts = [];
        private readonly Dictionary<TypeDef, (int Size, int Alignment)> primitives = [];
        public void Primitive(TypeDef type, int size) => primitives[type] = (size, Math.Min(size, 8));
        public void Struct(TypeDef owner, int size, int alignment, params FieldSlot[] fields) =>
            layouts[owner] = new TypeLayout
            {
                Type = new DefinitionRef(owner, []),
                InstanceSize = TypeLayout.ObjectHeaderSize + size,
                ActualSize = TypeLayout.ObjectHeaderSize + size,
                MinimumAlignment = alignment,
                HasReferences = false,
                Fields = fields,
                Statics = [],
                StaticSize = 0,
                ThreadStatics = [],
                FromMetadata = true,
            };
        public TypeLayout? Of(DefinitionRef type) => layouts.GetValueOrDefault(type.Definition);
        public (int Size, int Alignment) SizeAndAlignment(TypeRef type) =>
            TrySizeAndAlignment(type) ?? (8, 8);
        public (int Size, int Alignment)? TrySizeAndAlignment(TypeRef type) => type switch
        {
            ByRefRef or PointerRef => (8, 8),
            DefinitionRef d when primitives.TryGetValue(d.Definition, out var p) => p,
            DefinitionRef d when layouts.TryGetValue(d.Definition, out var l) => (l.ActualSize - TypeLayout.ObjectHeaderSize, l.MinimumAlignment),
            _ => null,
        };
    }

    /// <summary>每个指针实参都是只写的缓冲区。</summary>
    private sealed class BufferCallEffects(int size) : IFrameCallEffects
    {
        public ArgumentUse Argument(Call call, int index) => new(size, MemoryAccess.Write, false);
        public bool WritesEscaped(Call call) => true;
        public int? StackRead(Call call) => 0;
    }

    private sealed class TailStackCallEffects(int offset, int? size) : IFrameCallEffects
    {
        public ArgumentUse Argument(Call call, int index) => ArgumentUse.Unknown;
        public bool WritesEscaped(Call call) => true;
        public int? StackRead(Call call) => size;
        public int StackReadOffset(Call call) => offset;
    }

    private static void CheckStackArgumentOffsets(Assertions check)
    {
        var int64Type = new TypeDef
        {
            Index = 1, Assembly = "mscorlib.dll", Namespace = "System", Name = "Int64", Token = 0,
            Attributes = TypeAttributes.Public | TypeAttributes.Sealed, IsValueType = true, IsEnum = false,
        };
        var bigStructType = new TypeDef
        {
            Index = 2, Assembly = "Tests.dll", Namespace = "Tests", Name = "ThreeLongs", Token = 0,
            Attributes = TypeAttributes.Public | TypeAttributes.SequentialLayout | TypeAttributes.Sealed, IsValueType = true, IsEnum = false,
        };
        var layouts = new StackTestLayouts();
        layouts.Primitive(int64Type, 8);
        layouts.Struct(bigStructType, 24, 8);

        var abi = new Cpp2CS.Front.X64.SysVManagedAbi(layouts, TargetDataLayout.ElfX64, Cpp2CS.Front.X64.X64Machine.CreateSysVConvention());
        var bigRef = new DefinitionRef(bigStructType, []);
        var int64Ref = new DefinitionRef(int64Type, []);
        var sig = new AbiSignature(null, [new AbiValue(bigRef, Passing.Stack, [])], null, new AbiValue(int64Ref, Passing.Registers, []));

        // 1. StackInputNormalizer 扣除 IncomingStackArgumentOffset(8)：[Frame+8..+32) 映射到 stk_0/8/10，[Frame+0] 返回地址槽不提升。
        var fn = new MachineFunction
        {
            Entry = 0, Range = new(0, 0x20, CodeRegion.Managed, default),
            Blocks = [new Block(0)
            {
                End = 0x20,
                Statements =
                [
                    new Define(0, new Variable(Storage.Gpr(0), 1), new Load(new FrameAddress(8), 64)),
                    new Define(4, new Variable(Storage.Gpr(1), 1), new Load(new FrameAddress(16), 64)),
                    new Define(8, new Variable(Storage.Gpr(2), 1), new Load(new FrameAddress(24), 64)),
                    new Define(12, new Variable(Storage.Gpr(3), 1), new Load(new FrameAddress(0), 64)),
                    new Return(16),
                ],
            }],
        };
        var promoted = StackInputNormalizer.Run(fn, abi, [sig], out _);
        var defines = fn.Blocks[0].Statements.OfType<Define>().ToArray();
        check.True(promoted
            && defines[0].Value is Use { Variable.Storage: var s0 } && s0 == Storage.Slot(0)
            && defines[1].Value is Use { Variable.Storage: var s1 } && s1 == Storage.Slot(8)
            && defines[2].Value is Use { Variable.Storage: var s2 } && s2 == Storage.Slot(16)
            && defines[3].Value is Load { Address: FrameAddress { Offset: 0 } },
            "StackInputNormalizer 扣除返回地址偏移 8 映射栈参数并拒绝提升返回地址槽");

        // 2. MethodEnvironment.ResolveFrame 把逃逸的栈值大结构体帧区间映射为 LocalSpace.Copy(param.Index)。
        var machineSig = new MachineSignature(
            [new MachineValue(0, bigRef, Transfer.Value, [new(Storage.Slot(0), 64, 0), new(Storage.Slot(8), 64, 8), new(Storage.Slot(16), 64, 16)], 24, MemoryAccess.Read)],
            new MachineValue(MachineSignature.ReturnIndex, int64Ref, Transfer.Value, [new(Storage.Gpr(0), 64, 0)], 8, MemoryAccess.Write),
            null,
            24);
        check.Equal((LocalSpace.Copy(0), 0L), MethodEnvironment.ResolveFrame(machineSig, abi, 8), "栈传值大结构体起点映射到 Copy(0)+0");
        check.Equal((LocalSpace.Copy(0), 16L), MethodEnvironment.ResolveFrame(machineSig, abi, 24), "栈传值大结构体末片映射到 Copy(0)+16");
        check.Equal((LocalSpace.Frame, 0L), MethodEnvironment.ResolveFrame(machineSig, abi, 0), "返回地址槽不映射到参数副本");
        check.Equal((LocalSpace.Frame, 32L), MethodEnvironment.ResolveFrame(machineSig, abi, 32), "越过参数范围的帧偏移保持 Frame");

        // 3. FrameModel.Unobserved 按 StackReadOffset + StackRead 判断尾调用栈读区间：保护 [sp+8..+16) 不被误判为未观察，不误保 [sp+0..+8)。
        var tailFn = new MachineFunction
        {
            Entry = 0, Range = new(0, 0x20, CodeRegion.Managed, default),
            Blocks = [new Block(0)
            {
                End = 0x20,
                Statements =
                [
                    new Store(0, new FrameAddress(8), Expr.C(42, 64)),
                    new Call(4, CallKind.Tail, Expr.C(0x1000, 64)) { StackPointer = new FrameAddress(0) },
                ],
            }],
        };
        var tailModel = new FrameModel(tailFn, new TailStackCallEffects(offset: 8, size: 8));
        check.True(!tailModel.Unobserved(8, 8) && tailModel.Unobserved(0, 8),
            "FrameModel 按尾调用 StackReadOffset 识别 [sp+8..+16) 被读取而不误保返回地址槽 [sp+0..+8)");

        // 4. 同槽既被直接读取（如内联桩转发前）又被已知栈签名调用读取时，FrameForwarding 不得删去该调用的栈实参写入。
        var sharedSlotFn = (int stackReadSize) => new MachineFunction
        {
            Entry = 0, Range = new(0, 0x30, CodeRegion.Managed, default),
            Blocks = [new Block(0)
            {
                End = 0x30,
                Statements =
                [
                    new Store(0, new FrameAddress(-16), Expr.C(77, 64)),
                    new Assign(4, Storage.Gpr(0), new Load(new FrameAddress(-16), 64)),
                    new Call(8, CallKind.Direct, Expr.C(0x2000, 64)) { StackPointer = new FrameAddress(-24) },
                ],
            }],
        };
        var keptArgFn = sharedSlotFn(16);
        FrameForwarding.Run(keptArgFn, new TailStackCallEffects(offset: 0, size: 16));
        check.True(keptArgFn.Blocks[0].Statements.Any(s => s is Store),
            "已知栈签名调用读取同槽时，FrameForwarding 保留栈实参写入");
        var removedSpillFn = sharedSlotFn(0);
        FrameForwarding.Run(removedSpillFn, new TailStackCallEffects(offset: 0, size: 0));
        check.True(removedSpillFn.Blocks[0].Statements.All(s => s is not Store),
            "反例：调用不读该栈槽时，FrameForwarding 仍删去已转发的栈槽写入");

        // 5. 未知栈大小调用前同槽先被加载再覆写时，未转发的新写入不得被当作私有保存删去。
        var unknownCallArgFn = new MachineFunction
        {
            Entry = 0, Range = new(0, 0x30, CodeRegion.Managed, default),
            Blocks = [new Block(0)
            {
                End = 0x30,
                Statements =
                [
                    new Store(0, new FrameAddress(-16), Expr.C(1, 64)),
                    new Assign(4, Storage.Gpr(0), new Load(new FrameAddress(-16), 64)),
                    new Store(8, new FrameAddress(-16), Expr.C(2, 64)),
                    new Call(12, CallKind.Indirect, Expr.C(0x3000, 64)) { StackPointer = new FrameAddress(-24) },
                ],
            }],
        };
        FrameForwarding.Run(unknownCallArgFn, new TailStackCallEffects(offset: 0, size: null));
        check.Equal(1, unknownCallArgFn.Blocks[0].Statements.OfType<Store>().Count(),
            "未知栈大小调用前覆写同槽时，保留未被读取的新栈实参写入");
        check.True(unknownCallArgFn.Blocks[0].Statements.OfType<Store>().Single().Value is Const { Value: 2 },
            "反例：已转发的旧写入被删去，保留后续送往未知调用的新写入");
    }

    private static void CheckResultBufferReturnedInIntegerResult(Assertions check)
    {
        var bigStructType = new TypeDef
        {
            Index = 1, Assembly = "Tests.dll", Namespace = "Tests", Name = "BigResult", Token = 0,
            Attributes = TypeAttributes.Public | TypeAttributes.SequentialLayout | TypeAttributes.Sealed, IsValueType = true, IsEnum = false,
        };
        var owner = new TypeDef
        {
            Index = 2, Assembly = "Tests.dll", Namespace = "Tests", Name = "Owner", Token = 0,
            Attributes = TypeAttributes.Public, IsValueType = false, IsEnum = false,
        };
        var layouts = new StackTestLayouts();
        layouts.Struct(bigStructType, 24, 8);
        var bigRef = new DefinitionRef(bigStructType, []);
        var calleeDef = new MethodDef
        {
            Index = 0, Owner = owner, Name = "Make", Token = 0x06000001,
            Attributes = MethodAttributes.Public | MethodAttributes.Static, ImplAttributes = MethodImplAttributes.IL,
            Slot = -1, ReturnType = bigRef, Address = 0x5000,
        };
        var calleeRef = new MethodRef(calleeDef, [], []);
        var model = new ProgramModel
        {
            Image = null!, MetadataVersion = 31, Assemblies = [], Types = [bigStructType, owner], Methods = [calleeDef],
            Fields = [], RuntimeTypes = [], MethodSpecs = [], FieldRefs = [], StringLiterals = [],
            Code = new Dictionary<ulong, IReadOnlyList<CodeOwner>>(),
        };
        var regs = new Registrations
        {
            CodeRegistration = 0, MetadataRegistration = 0,
            Entries = [new CodeEntry(0x5000, EntryKind.Method, calleeRef, 0, null)],
            ByAddress = new Dictionary<ulong, CodeEntry[]> { [0x5000] = [new CodeEntry(0x5000, EntryKind.Method, calleeRef, 0, null)] },
            Rgctx = new Dictionary<(string, uint), RgctxEntry[]>(), MetadataUsageSlots = [],
            TypePointers = new Dictionary<ulong, int>(), InvokerOf = new Dictionary<MethodDef, int>(),
        };

        (Sym? Primary, Sym? Secondary, Storage[] SigResults) Probe(IManagedAbi abi, IMachine machine, RuntimeStructLayout runtimeLayout, Storage bufReg, Storage primaryRes, Storage secondaryRes)
        {
            var basis = new BaseFacts
            {
                Model = model, Code = new EmptyCodeMap(), Machine = machine, Abi = abi,
                Helpers = HelperDirectory.Empty, Registrations = regs, RuntimeLayout = runtimeLayout,
            };
            var facts = new ProgramFacts(basis);
            var sigResults = ((ICallFacts)facts).ResolveSignature(0x5000)?.Results ?? [];
            var callerSig = abi.Machine(calleeRef, out _)!;
            var shapes = new Cpp2CS.Recovery.Calls.CallShapes(facts, abi, (_, _) => false);
            var env = new MethodEnvironment(calleeRef, callerSig, shapes);
            var syms = new SymTable();
            var bufSym = syms.Local(LocalSpace.Frame, -32);
            var call = new Call(0x100, CallKind.Direct, Expr.C(0x5000, 64))
            {
                Arguments = [new FrameAddress(-32)],
                Sources = [bufReg],
                Results = [primaryRes, secondaryRes],
            };
            return (env.CallResult(syms, call, 0, [bufSym]), env.CallResult(syms, call, 1, [bufSym]), sigResults);
        }

        var winAbi = new Cpp2CS.Front.X64.Win64ManagedAbi(layouts, TargetDataLayout.PeX64, Cpp2CS.Front.X64.X64Machine.CreateWin64Convention());
        var winMachine = new ConventionMachine(Architecture.X64, winAbi.Convention);
        var win = Probe(winAbi, winMachine, RuntimeLayoutTable.Get(TargetAbi.Msvc), winAbi.Convention.IntegerArguments[0], winAbi.Convention.IntegerResults[0], winAbi.Convention.IntegerArguments[1]);
        check.True(win.SigResults.SequenceEqual([winAbi.Convention.IntegerResults[0]])
            && win.Primary is LocalSym { Space.Kind: LocalKind.Frame, Offset: -32 }
            && win.Secondary is null,
            "ResultBufferReturnedInIntegerResult 为真时调用签名与 CallResult 沿首个整数结果返回缓冲指针");

        var armAbi = new ManagedAbi(layouts, RuntimeLayoutTable.Get(TargetAbi.Itanium));
        var armMachine = new Arm64Machine(new EmptyCodeMap());
        var arm = Probe(armAbi, armMachine, RuntimeLayoutTable.Get(TargetAbi.Itanium), armAbi.Convention.IndirectResult!.Value, armAbi.Convention.IntegerResults[0], armAbi.Convention.IntegerResults[1]);
        check.True(arm.SigResults.Length == 0 && arm.Primary is null && arm.Secondary is null,
            "反例：ResultBufferReturnedInIntegerResult 为假时不把整数结果当作结果缓冲指针");
    }

    private static void CheckPrivateHomeSpacePromotion(Assertions check)
    {
        var winHome = Cpp2CS.Front.X64.X64Machine.CreateWin64Convention().PrivateHomeRange(TargetDataLayout.PeX64);
        var sysvHome = Cpp2CS.Front.X64.X64Machine.CreateSysVConvention().PrivateHomeRange(TargetDataLayout.ElfX64);
        var armHome = Arm64Machine.CreateConvention().PrivateHomeRange(TargetDataLayout.ElfArm64);
        check.True(winHome == (8L, 40L) && sysvHome is null && armHome is null,
            "PrivateHomeRange 仅在有私有影子空间时给出 [8, 40)");

        MachineFunction MakeSlotFn(long offset, bool readFirst)
        {
            var slot = new FrameAddress(offset);
            var tmp = new Variable(Storage.Gpr(0), 1);
            var s0 = new Store(0, slot, Expr.C(99, 64));
            var r0 = new Define(4, tmp, new Load(slot, 64));
            var stmts = readFirst ? new List<Stmt> { r0, s0 } : new List<Stmt> { s0, r0 };
            stmts.Add(new Return(8) { Pieces = [new(0, new Use(tmp, 64))] });
            return new MachineFunction
            {
                Entry = 0,
                Range = new(0, 12, CodeRegion.Managed, default),
                Blocks = [new(0) { End = 12, Statements = stmts }],
            };
        }

        check.Equal(1, Cpp2CS.Machine.Ssa.FrameSlotPromotion.Run(MakeSlotFn(16, readFirst: false), privateHome: winHome),
            "私有影子空间内先写后读的槽可被 FrameSlotPromotion 提升");
        check.Equal(0, Cpp2CS.Machine.Ssa.FrameSlotPromotion.Run(MakeSlotFn(16, readFirst: false), privateHome: null),
            "反例：未提供私有影子空间时不提升正偏移槽");
        check.Equal(0, Cpp2CS.Machine.Ssa.FrameSlotPromotion.Run(MakeSlotFn(40, readFirst: false), privateHome: winHome),
            "反例：超出私有影子空间上界（入栈实参区）的槽不提升");
        check.Equal(0, Cpp2CS.Machine.Ssa.FrameSlotPromotion.Run(MakeSlotFn(16, readFirst: true), privateHome: winHome),
            "反例：私有影子空间内先读后写时不提升");

        MachineFunction MakeDeadHomeStore(long offset) => new()
        {
            Entry = 0,
            Range = new(0, 8, CodeRegion.Managed, default),
            Blocks = [new(0) { End = 8, Statements = [new Store(0, new FrameAddress(offset), Expr.C(7, 64)), new Return(4)] }],
        };
        var effects = new TailStackCallEffects(0, 0);
        var deadInHome = MakeDeadHomeStore(16);
        check.True(FrameForwarding.Run(deadInHome, effects, winHome) && deadInHome.Blocks[0].Statements.All(s => s is not Store),
            "FrameForwarding 按私有影子空间删除未观察写入");
        var deadOutHome = MakeDeadHomeStore(40);
        check.True(!FrameForwarding.Run(deadOutHome, effects, winHome) && deadOutHome.Blocks[0].Statements.Any(s => s is Store),
            "反例：FrameForwarding 不删除私有影子空间之外的正偏移写入");
    }

    private static void CheckZeroPhiWidth(Assertions check)
    {
        var facts = GuardFacts(RuleCheckModel.Build(false));
        (bool Changed, Expr Source) Rewrite(Storage storage)
        {
            var input = new Variable(storage, 1);
            var alternate = new Variable(storage, 2);
            var merged = new Variable(storage, 3);
            var entry = new Block(0)
            {
                Statements =
                [
                    new Define(0, input, storage.Width == 64 ? new Load(new FrameAddress(-8), 64)
                        : new Insert(Expr.C(0, 128), Expr.C(7, 16), 96)),
                    new Branch(1, new Compare(Cond.Eq, new Use(input, 64), Expr.C(0, 64)), 4, 2),
                ],
            };
            var other = new Block(2) { Statements = [new Define(2, alternate, Expr.C(1, storage.Width)), new Jump(3, 4)] };
            var join = new Block(4) { Statements = [new Phi(4, merged, [input, alternate])] };
            var fn = new MachineFunction { Entry = 0, Range = new(0, 6, CodeRegion.Managed, default), Blocks = [entry, other, join] };
            MachineFunction.AddEdge(entry, join);
            MachineFunction.AddEdge(entry, other);
            MachineFunction.AddEdge(other, join);
            fn.Renumber();
            var changed = new IdiomState(new IdiomRewriter(facts), fn).ZeroPhiSources();
            var source = join.Statements.OfType<Phi>().Single().Sources[0];
            return (changed, entry.Statements.OfType<Define>().Single(d => d.Target == source).Value);
        }
        check.True(Rewrite(Storage.Gpr(0)) is (true, Const { Value: 0, Width: 64 }), "整值判零的入边可传播同宽零值");
        check.True(Rewrite(Storage.Vec(0)) is (false, Insert { Width: 128, Low: 96, Value: Const { Value: 7 } }),
            "反例：只比较向量低半时保留高位非零的完整来源");
    }

    private static void CheckSymAlgebraAndWideDivision(Assertions check)
    {
        var syms = new SymTable();
        var a = syms.Arg(0, 64);
        var b = syms.Arg(1, 64);
        var c = syms.Arg(2, 64);

        var cancelled = syms.Binary(BinOp.Add,
            syms.Binary(BinOp.Sub, b, a, 64),
            syms.Binary(BinOp.Add, syms.Binary(BinOp.Add, a, syms.Const(0x20, 64), 64), c, 64),
            64);
        check.True(cancelled is OpSym { Op: { Kind: OperatorKind.Binary, Binary: BinOp.Add }, Args: [OpSym { Op.Binary: BinOp.Add, Args: [var left0, var right0] }, ConstSym { Value: 0x20 }] }
            && ReferenceEquals(left0, b) && ReferenceEquals(right0, c),
            "SymTable 加减展平抵消指针差值诱导变量中的相反符号项");

        var constCancelled = syms.Binary(BinOp.Sub,
            syms.Binary(BinOp.Add, a, syms.Const(0x14, 64), 64),
            syms.Binary(BinOp.Add, b, syms.Const(0x14, 64), 64),
            64);
        check.True(constCancelled is OpSym { Op: { Kind: OperatorKind.Binary, Binary: BinOp.Sub }, Args: [var l1, var r1] }
            && ReferenceEquals(l1, a) && ReferenceEquals(r1, b),
            "SymTable 加减抵消两侧相等偏移常量");

        var a32 = syms.Arg(0, 32);
        var wrap32 = syms.Binary(BinOp.Sub,
            syms.Binary(BinOp.Add, a32, syms.Const(0x10, 32), 32),
            syms.Binary(BinOp.Add, a32, syms.Const(0x20, 32), 32),
            32);
        check.True(wrap32 is ConstSym { Width: 32, Value: 0xfffffff0 },
            "SymTable 抵消 32 位模算数下的同名项与常量差");

        var sdiv128 = syms.Binary(BinOp.SDiv,
            syms.Concat(a, syms.Convert(ConvKind.SignExtend, syms.Slice(a, 63, 1), 64)),
            syms.Concat(syms.Const(0xc92a69c000, 64), syms.Zero(64)),
            128);
        var sdiv64 = syms.Slice(sdiv128, 0, 64);
        check.True(sdiv64 is OpSym { Width: 64, Op: { Kind: OperatorKind.Binary, Binary: BinOp.SDiv }, Args: [var sdivL, ConstSym { Value: 0xc92a69c000 }] }
            && ReferenceEquals(sdivL, a),
            "SymTable 将 cqo+idiv 构造的 128 位有符号除法约简为 64 位 SDiv");

        var scaled = syms.Concat(syms.Slice(a, 0, 62), syms.Zero(2));
        var udiv128 = syms.Binary(BinOp.UDiv,
            syms.Concat(scaled, syms.Zero(64)),
            syms.Concat(syms.Const(0xc92a69c000, 64), syms.Zero(64)),
            128);
        var udiv64 = syms.Slice(udiv128, 0, 64);
        check.True(udiv64 is OpSym { Width: 64, Op: { Kind: OperatorKind.Binary, Binary: BinOp.UDiv }, Args: [var udivL, ConstSym { Value: 0xc92a69c000 }] }
            && ReferenceEquals(udivL, scaled),
            "SymTable 将三段零扩展拼接的 128 位无符号除法约简为 64 位 UDiv");

        var negExt = syms.Convert(ConvKind.SignExtend, syms.Const(unchecked((ulong)-2L), 64), 128);
        check.True(syms.Slice(negExt, 64, 64) is ConstSym { Value: ulong.MaxValue, Width: 64 },
            "SignExtend 64 位负常量到 128 位时高 64 位保持全 1");

        var nonZeroHigh = syms.Binary(BinOp.UDiv,
            syms.Concat(a, syms.Const(1, 64)),
            syms.Concat(syms.Const(3, 64), syms.Zero(64)),
            128);
        check.True(nonZeroHigh is OpSym { Width: 128, Op: { Kind: OperatorKind.Binary, Binary: BinOp.UDiv } },
            "反例：高 64 位非零的 128 位 UDiv 不误约简为 64 位");

        var badSignHigh = syms.Binary(BinOp.SDiv,
            syms.Concat(syms.Const(unchecked((ulong)-5L), 64), syms.Zero(64)),
            syms.Concat(syms.Const(2, 64), syms.Zero(64)),
            128);
        check.True(badSignHigh is OpSym { Width: 128, Op: { Kind: OperatorKind.Binary, Binary: BinOp.SDiv } },
            "反例：高位全零的 64 位负值在 128 位 SDiv 中表示大正数，不误约简为 64 位有符号除法");
    }

    private static void CheckStackPassedIndirectArgument(Assertions check)
    {
        var int32Type = new TypeDef
        {
            Index = 0, Assembly = "mscorlib.dll", Namespace = "System", Name = "Int32", Token = 0,
            Attributes = TypeAttributes.Public | TypeAttributes.Sealed, IsValueType = true, IsEnum = false,
        };
        var owner = new TypeDef
        {
            Index = 1, Assembly = "Tests.dll", Namespace = "Tests", Name = "Owner", Token = 0,
            Attributes = TypeAttributes.Public, IsValueType = false, IsEnum = false,
        };
        var layouts = new StackTestLayouts();
        layouts.Primitive(int32Type, 4);
        var int32Ref = new DefinitionRef(int32Type, []);
        var byRefInt = new ByRefRef(int32Ref);
        var calleeDef = new MethodDef
        {
            Index = 0, Owner = owner, Name = "Callee", Token = 0x06000001,
            Attributes = MethodAttributes.Public | MethodAttributes.Static, ImplAttributes = MethodImplAttributes.IL,
            Slot = -1, ReturnType = new PrimitiveRef("void"), Address = 0x6000,
            Parameters =
            [
                new ParameterDef("a", int32Ref, ParameterAttributes.None, null, false),
                new ParameterDef("b", int32Ref, ParameterAttributes.None, null, false),
                new ParameterDef("c", int32Ref, ParameterAttributes.None, null, false),
                new ParameterDef("d", int32Ref, ParameterAttributes.None, null, false),
                new ParameterDef("r", byRefInt, ParameterAttributes.None, null, false),
            ],
        };
        var callerDef = new MethodDef
        {
            Index = 1, Owner = owner, Name = "Caller", Token = 0x06000002,
            Attributes = MethodAttributes.Public | MethodAttributes.Static, ImplAttributes = MethodImplAttributes.IL,
            Slot = -1, ReturnType = int32Ref, Address = 0x6100,
        };
        var calleeRef = new MethodRef(calleeDef, [], []);
        var callerRef = new MethodRef(callerDef, [], []);
        var model = new ProgramModel
        {
            Image = null!, MetadataVersion = 31, Assemblies = [], Types = [int32Type, owner], Methods = [calleeDef, callerDef],
            Fields = [], RuntimeTypes = [], MethodSpecs = [], FieldRefs = [], StringLiterals = [],
            Code = new Dictionary<ulong, IReadOnlyList<CodeOwner>>(),
        };
        var regs = new Registrations
        {
            CodeRegistration = 0, MetadataRegistration = 0,
            Entries = [new CodeEntry(0x6000, EntryKind.Method, calleeRef, 0, null)],
            ByAddress = new Dictionary<ulong, CodeEntry[]> { [0x6000] = [new CodeEntry(0x6000, EntryKind.Method, calleeRef, 0, null)] },
            Rgctx = new Dictionary<(string, uint), RgctxEntry[]>(), MetadataUsageSlots = [],
            TypePointers = new Dictionary<ulong, int>(), InvokerOf = new Dictionary<MethodDef, int>(),
        };
        var winAbi = new Cpp2CS.Front.X64.Win64ManagedAbi(layouts, TargetDataLayout.PeX64, Cpp2CS.Front.X64.X64Machine.CreateWin64Convention());
        var basis = new BaseFacts
        {
            Model = model, Code = new EmptyCodeMap(), Machine = new ConventionMachine(Architecture.X64, winAbi.Convention),
            Abi = winAbi, Helpers = HelperDirectory.Empty, Registrations = regs, RuntimeLayout = RuntimeLayoutTable.Get(TargetAbi.Msvc),
        };
        var facts = new ProgramFacts(basis);
        var shapes = new Cpp2CS.Recovery.Calls.CallShapes(facts, winAbi, (_, _) => false);
        var callerSig = winAbi.Machine(callerRef, out _)!;

        MachineFunction MakeCaller(bool leakSlot)
        {
            var statements = new List<Stmt>
            {
                new Store(0, new FrameAddress(-16), Expr.C(12, 32)),
                new Store(4, new FrameAddress(-48), new FrameAddress(-16)),
                new Call(8, CallKind.Direct, Expr.C(0x6000, 64))
                {
                    StackPointer = new FrameAddress(-80),
                    Arguments = [Expr.C(1, 64), Expr.C(2, 64), Expr.C(3, 64), Expr.C(4, 64)],
                    Sources = [winAbi.Convention.IntegerArguments[0], winAbi.Convention.IntegerArguments[1], winAbi.Convention.IntegerArguments[2], winAbi.Convention.IntegerArguments[3]],
                },
            };
            if (leakSlot) statements.Add(new Store(10, new Use(new Variable(Storage.Gpr(0), 0), 64), new FrameAddress(-48)));
            statements.Add(new Return(12) { Value = new Load(new FrameAddress(-16), 32) });
            return new MachineFunction
            {
                Entry = 0x6100,
                Range = new(0x6100, 0x6120, CodeRegion.Managed, default),
                Blocks = [new(0x6100) { End = 0x6120, Statements = statements }],
            };
        }

        var callModel = new Cpp2CS.Machine.Lifting.FactsCallModel(facts, winAbi.Convention);
        var fn = MakeCaller(leakSlot: false);
        var promoted = MemoryPromotion.Run(fn, callerSig, shapes.Of, winAbi, callModel, winAbi.Convention.StackPointer);
        check.True(promoted.TryGet(out var layout, out _), "栈传递 ref 实参的 MemoryPromotion 成功");
        var targetCell = layout!.Find(LocalSpace.Frame, -16, 4);
        var callAfter = fn.Blocks[0].Statements.OfType<Call>().Single();
        var env = new MethodEnvironment(callerRef, callerSig, shapes) { Layout = layout };
        var values = ValueModel.Build(fn, env);
        var stackRefArg = shapes.Of(callAfter).Signature!.Arguments.Single(a => a.Index == 4);
        var content = values.ArgumentContent(callAfter, stackRefArg, values.Arguments(callAfter));
        check.True(targetCell is { Promoted: true }
            && callAfter.ArgumentIndex(stackRefArg.Pieces[0].Register) == 4 && callAfter.StackPointer is null
            && callAfter.Memory.Any(m => m.Value == 4 && m.Write)
            && SymTable.Resolve(content) is LocalSym { Space.Kind: LocalKind.Frame, Offset: -16 },
            "栈传递的 ref 实参与寄存器实参一样列为操作数，内容是所指局部单元的地址");

        bool PrivateArgument(long slot)
        {
            var test = MakeCaller(leakSlot: false);
            var statements = test.EntryBlock.Statements;
            var pointer = winAbi.Convention.IntegerArguments[0];
            var copy = new MachineValue(0, int32Ref, Transfer.Copy, [new(pointer, 64, 0)], 4, MemoryAccess.Read);
            statements[1] = new Store(4, new FrameAddress(slot), new Entry(pointer));
            statements[2] = ((Call)statements[2]) with { StackPointer = new FrameAddress(slot - winAbi.Convention.ShadowSpaceSize) };
            var result = MemoryPromotion.Run(test, callerSig with { Arguments = [copy] }, shapes.Of, winAbi, callModel, winAbi.Convention.StackPointer);
            return result.TryGet(out var cells, out _) && cells.Find(LocalSpace.Copy(0), 0, 4) is { Promoted: true };
        }
        var home = winAbi.Convention.PrivateHomeRange(winAbi.DataLayout)!.Value;
        check.True(PrivateArgument(home.Start), "私有归位区内的指针槽可承接已知间接实参");
        check.True(!PrivateArgument(home.End - 4) && !PrivateArgument(0), "反例：跨过私有区边界或覆盖返回地址的槽不作为私有指针槽");

        // 第二次调用的隐藏参数复用第一次调用的指针槽。
        bool Reused(int overwrite, bool readViaRegister = false, bool after = false)
        {
            var reused = MakeCaller(leakSlot: false);
            var statements = reused.EntryBlock.Statements;
            var first = statements.OfType<Call>().Single();
            var reg = winAbi.Convention.IntegerArguments[0];
            var reader = new MachineSignature(
                [new MachineValue(0, new ByRefRef(new PointerRef(int32Ref)), Transfer.Reference, [new(reg, 64, 0)], 8, MemoryAccess.Read)],
                null, null, 0);
            if (overwrite > 0) statements.Insert(statements.Count - 1, new Store(9, new FrameAddress(-48), Expr.C(0, overwrite)));
            if (readViaRegister)
                statements.Insert(after ? statements.Count - 1 : statements.IndexOf(first) + 1,
                    new Call(9, CallKind.Direct, Expr.C(0x6200, 64)) { Sources = [reg], Arguments = [new FrameAddress(-48)] });
            statements.Insert(statements.Count - 1, new Store(10, new FrameAddress(-56), new FrameAddress(-24)));
            statements.Insert(statements.Count - 1, first.Duplicate() with { Address = 11, StackPointer = new FrameAddress(-88) });
            var result = MemoryPromotion.Run(reused, callerSig, c => c.Address == 9 ? new(c, [], reader) : shapes.Of(c),
                winAbi, callModel, winAbi.Convention.StackPointer);
            return result.TryGet(out var cells, out _) && cells.Find(LocalSpace.Frame, -16, 4) is { Promoted: true };
        }
        check.True(Reused(64), "指针栈实参槽在另一次调用前被完整覆盖，原指针不逃逸");
        check.True(Reused(0) && !Reused(32), "没有重新写入的 MethodInfo 位置留着旧指针，它不是实参，与寄存器里的残值相同；反例：只覆盖低半时保留逃逸");
        check.True(!Reused(64, readViaRegister: true), "经寄存器间接读到栈槽中的旧指针时保留逃逸");
        check.True(Reused(64, readViaRegister: true, after: true), "完整覆盖后的间接读不能观察旧指针");

        // 第二次调用在同一栈槽只传一个窄值：写入和读取都窄于指针。
        bool Narrowed(int overwrite, int read)
        {
            var reused = MakeCaller(leakSlot: false);
            var statements = reused.EntryBlock.Statements;
            var narrow = new MachineSignature(
                [new MachineValue(0, int32Ref, Transfer.Value, [new(Storage.Slot(40, read), read, 0)], read / 8, MemoryAccess.Read)], null, null, 48);
            if (overwrite > 0) statements.Insert(statements.Count - 1, new Store(9, new FrameAddress(-48), Expr.C(0, overwrite)));
            statements.Insert(statements.Count - 1, new Call(11, CallKind.Direct, Expr.C(0x6200, 64)) { StackPointer = new FrameAddress(-88) });
            var result = MemoryPromotion.Run(reused, callerSig, c => c.Address == 11 ? new(c, [], narrow) : shapes.Of(c),
                winAbi, callModel, winAbi.Convention.StackPointer);
            return result.TryGet(out var cells, out _) && cells.Find(LocalSpace.Frame, -16, 4) is { Promoted: true };
        }
        check.True(Narrowed(8, 8) && Narrowed(32, 8) && Narrowed(32, 32), "同一栈槽另传窄值：读到的字节都已覆盖，原指针不逃逸");
        check.True(!Narrowed(8, 32) && !Narrowed(0, 8), "反例：窄值的读取超出覆盖的字节，或没有覆盖时保留逃逸");

        var leaked = MakeCaller(leakSlot: true);
        var leakedResult = MemoryPromotion.Run(leaked, callerSig, shapes.Of, winAbi, callModel, winAbi.Convention.StackPointer);
        check.True(leakedResult.TryGet(out var leakedLayout, out _) && leakedLayout!.Find(LocalSpace.Frame, -16, 4) is { Promoted: false },
            "反例：指针槽本身逃逸时不跳过写入逃逸检查");

        // 提升之后实参末尾附加单元实参，运行时操作仍按原来的实参个数识别自己的指针效果。
        Cpp2CS.Recovery.Runtime.PointerEffect[] Boxed(bool promotedCells)
        {
            var box = new Call(0, CallKind.Direct, Expr.C(0, 64))
            {
                Op = new(OpKind.Box, new DefinitionRef(int32Type, [])),
                Arguments = [Expr.C(0, 64), new FrameAddress(-16), .. promotedCells ? new Expr[] { new Use(new Variable(Storage.Local(0, 32), 1), 32) } : []],
                Sources = promotedCells ? [Storage.Local(0, 32)] : [],
            };
            return [.. Cpp2CS.Recovery.Runtime.RuntimeOps.Of(OpKind.Box)!.PointerEffects!(box, winAbi)];
        }
        check.True(Boxed(false) is [{ Argument: 1 }] && Boxed(true) is [{ Argument: 1 }], "附加单元实参不改变装箱读取的对象");
    }

    private static void CheckRetainedRegisters(Assertions check)
    {
        var fixture = RuleCheckModel.Build(false);
        var abi = GuardFacts(fixture).Abi;
        var first = abi.Convention.IntegerArguments[0];
        var second = abi.Convention.IntegerArguments[1];
        var signature = new MachineSignature([], null, new AbiPiece(first, 64, 0), 0);
        MachineSignature Taking(int width) => signature with { Arguments = [new(0, fixture.Types.Int32, Transfer.Value, [new(second, width, 0)], width / 8, MemoryAccess.None)] };
        // 局部写 5、调用、再读局部。held 是调用时第二个实参寄存器里的内容；joined 时它经另一条路径合流到调用。shared 是共用入口的各个候选。返回读到的是否就是写入的值。
        bool Private(MachineSignature? callee, Expr held, bool joined = false, params MachineSignature?[] shared)
        {
            Variable T(int id) => new(Storage.Temp(id), 1);
            Block[] blocks = [.. Enumerable.Range(0, joined ? 3 : 1).Select(i => new Block((ulong)i * 0x40) { End = (ulong)i * 0x40 + 0x40 })];
            blocks[0].Statements.Add(new Store(0, new FrameAddress(-24), Expr.C(5, 32)));
            if (joined)
            {
                blocks[0].Statements.AddRange([new Define(1, T(1), held), new Define(2, T(2), Expr.C(0, 64)), new Branch(8, new Compare(Cond.Ne, new Entry(first), Expr.C(0, 64)), 0x40, 0x80)]);
                blocks[1].Statements.Add(new Jump(0x48, 0x80));
                blocks[2].Statements.Add(new Phi(0x80, T(3), [T(1), T(2)]));
                foreach (var (from, to) in new[] { (0, 2), (0, 1), (1, 2) }) MachineFunction.AddEdge(blocks[from], blocks[to]);
            }
            blocks[^1].Statements.AddRange([new Call(0x90, CallKind.Direct, Expr.C(1, 64)) { Sources = [first, second], Arguments = [Expr.C(0, 64), joined ? new Use(T(3), 64) : held] },
                new Return(0x98) { Value = new Load(new FrameAddress(-24), 32) }]);
            var function = new MachineFunction { Entry = 0, Range = new(0, 0xc0, CodeRegion.Managed, default), Blocks = [.. blocks] };
            function.Renumber();
            MemoryPromotion.Run(function, new([], null, null, 0), c => new(c, [], callee) { IsFolded = shared.Length > 0, CandidateForms = [.. shared.Select(s => (new MethodRef(fixture.Read, [], []), s, (string?)null))] }, abi, new Cpp2CS.Machine.Ssa.ConservativeCallModel(abi.Convention), abi.Convention.StackPointer);
            return function.Blocks[^1].Statements.OfType<Return>().Single().Value is Const { Value: 5 };
        }
        var address = new FrameAddress(-24);
        check.True(Private(signature, address) && Private(signature, address, joined: true), "完整签名以外的寄存器残值不导致帧地址逃逸，经合流到达也一样");
        check.True(!Private(null, address) && !Private(null, address, joined: true), "反例：签名未知的调用可能读任何一个实参寄存器");
        var low = Fold.Insert(address, Expr.C(1, 8), 0);
        check.True(Private(Taking(8), low) && !Private(Taking(64), low) && !Private(Taking(64), address), "实参只占低 8 位时，高位里留下的地址不算传出；反例：读整个寄存器");
        // 空方法体与几千个签名各异的方法共用入口：选定了无参的那个，机器码就不读别的寄存器，别的候选读多少、签名明不明都一样。
        check.True(new[] { signature, Taking(64), null }.All(other => Private(signature, address, joined: true, shared: [signature, other])) && !Private(Taking(64), address, shared: [signature, Taking(64)]),
            "共用入口选定了候选：它的签名不读的寄存器是残值，与别的候选无关；反例：选定的那个读");
        check.True(Private(null, address, shared: [signature, signature]) && !Private(null, address, shared: [signature, Taking(64)]) && !Private(null, address, shared: [signature, null]),
            "共用入口还没有选定：候选都不读那个寄存器才算残值；反例：有一个候选读，或签名不明");

        // 结果写进调用方给的缓冲区，它的地址还留在寄存器里。
        bool Returned(MachineSignature? callee)
        {
            var function = new MachineFunction { Entry = 0, Range = new(0, 0x40, CodeRegion.Managed, default), Blocks = [new(0) { End = 0x40, Statements = [
                new Store(0, new Use(new Variable(second, 0), 64), Expr.C(5, 32)),
                new Call(4, CallKind.Direct, Expr.C(1, 64)) { Sources = [first, second], Arguments = [Expr.C(0, 64), new Use(new Variable(second, 0), 64)] }, new Return(8)] }] };
            function.Renumber();
            var caller = new MachineSignature([], new(MachineSignature.ReturnIndex, fixture.Types.Int32, Transfer.ResultBuffer, [new(second, 64, 0)], 4, MemoryAccess.Write), null, 0);
            return MemoryPromotion.Run(function, caller, c => new(c, [], callee), abi, new Cpp2CS.Machine.Ssa.ConservativeCallModel(abi.Convention), abi.Convention.StackPointer).TryGet(out _, out _);
        }
        check.True(Returned(signature) && !Returned(null), "结果缓冲区的地址留在不传参的寄存器里也不算流出；反例：签名未知");
    }

    /// <summary>
    /// 影子空间属于被调方：它不会读取调用方留在那里的内容。外提的小函数把寄存器存进调用方预留的影子空间，展开后就是对 [sp] 的写入。
    /// </summary>
    private static void CheckShadowSpace(Assertions check)
    {
        var fixture = RuleCheckModel.Build(false);
        var facts = GuardFacts(fixture);
        var abi = facts.Abi;
        // 五个整数实参：第五个在 [sp+32]，栈长度从槽 0 算起，含影子空间。
        var five = new MachineSignature([new(4, fixture.Types.Int32, Transfer.Value, [new(Storage.Slot(32), 32, 0)], 4, MemoryAccess.None)], null, null, 40);
        (FrameModel Frame, Block Block) Model(long slot, Expr stored, Cpp2CS.Recovery.Calls.CallShape? shape = null, CallKind kind = CallKind.Direct, long sp = -64)
        {
            var call = new Call(4, kind, Expr.C(1, 64)) { StackPointer = new FrameAddress(sp) };
            var block = new Block(0) { Statements = [new Store(0, new FrameAddress(slot), stored), call, new Return(8)] };
            var function = new MachineFunction { Entry = 0, Range = new(0, 16, CodeRegion.Managed, default), Blocks = [block] };
            Cpp2CS.Recovery.Calls.CallShape Shape(Call c) => shape ?? new(c, [], five);
            Cpp2CS.Recovery.Calls.CallInputs.Complete(function, Shape, abi);
            return (new(function, new Cpp2CS.Recovery.Calls.CallMemoryEffects(Shape, abi, settled: true)), block);
        }
        bool Leaks(long slot, Cpp2CS.Recovery.Calls.CallShape? shape = null, CallKind kind = CallKind.Direct, long sp = -64) => Model(slot, new FrameAddress(-8), shape, kind, sp).Frame.Escaped(-8, 8);
        check.True(!Leaks(-64) && !Leaks(-40), "存进影子空间的帧地址不因带栈实参的调用而逃逸");
        check.True(Leaks(-32), "反例：影子空间之后的第一个栈实参仍被读取");
        check.True(!Leaks(-24), "实参之后的槽不被读取");
        check.True(!Leaks(8, null, CallKind.Tail, 0) && !Leaks(32, null, CallKind.Tail, 0) && Leaks(40, null, CallKind.Tail, 0), "尾调用的栈实参在返回地址与影子空间之后");
        var pending = new Cpp2CS.Recovery.Calls.CallShape(new Call(4, CallKind.Direct, Expr.C(1, 64)), [], null) { IsFolded = true, CandidateForms = [(null!, five, null), (null!, new MachineSignature([], null, null, 0), null)] };
        check.True(!Leaks(-64, pending) && Leaks(-32, pending) && !Leaks(-24, pending), "候选未定的调用读取各候选列出的栈实参，同样不含影子空间");
        check.True(!Leaks(-32, pending with { ReadsStack = _ => false }) && Leaks(-32, pending with { ReadsStack = slot => slot == Storage.Slot(32) }),
            "被调方机器码不读的槽不是候选未定的调用的输入，里面可能是给上一次调用的实参");
        // 只用寄存器传参的调用没有栈实参区：跨在区域起点上的宽写入不算被读取。
        var registers = new Cpp2CS.Recovery.Calls.CallShape(new Call(4, CallKind.Direct, Expr.C(1, 64)), [], new MachineSignature([], null, null, 0));
        check.True(Model(-40, new Use(new(Storage.Vec(1), 1), 128), registers).Frame.Unobserved(-40, 16), "没有栈实参的调用不读取任何栈槽");
    }

    /// <summary>经栈传递的 ref、out 与副本指针和寄存器实参一样有确定的范围，不是无界的逃逸。</summary>
    private static void CheckStackPointers(Assertions check)
    {
        var fixture = RuleCheckModel.Build(false);
        var abi = GuardFacts(fixture).Abi;
        var (word, text) = (fixture.Types.Int32, fixture.Types.String);
        MachineSignature Callee(Transfer transfer, MemoryAccess access, TypeRef? type = null, int index = 32) =>
            new([new(4, type ?? word, transfer, [new(Storage.Slot(index), 64, 0)], 4, access)], null, null, index + 8);
        // [sp+32] 存放 frame-24 的地址，作第五个实参。
        FrameModel Model(MachineSignature? callee, CallKind kind = CallKind.Direct, long sp = -96, long slot = -64)
        {
            var call = new Call(4, kind, Expr.C(1, 64)) { StackPointer = new FrameAddress(sp) };
            var function = new MachineFunction { Entry = 0, Range = new(0, 16, CodeRegion.Managed, default), Blocks = [new(0) { Statements =
                [new Store(0, new FrameAddress(-24), Expr.C(1, 32)), new Store(1, new FrameAddress(slot), new FrameAddress(-24)), call, new Return(8)] }] };
            Cpp2CS.Recovery.Calls.CallShape Shape(Call c) => new(c, [], callee);
            Cpp2CS.Recovery.Calls.CallInputs.Complete(function, Shape, abi);
            return new(function, new Cpp2CS.Recovery.Calls.CallMemoryEffects(Shape, abi));
        }
        var reference = Callee(Transfer.Reference, MemoryAccess.ReadWrite);
        check.True(!Model(reference).Escaped(-24, 4) && !Model(reference).Escaped(-16, 8), "经栈传递的 ref 指针不逃逸，也不触及所指对象之外的帧");
        check.True(!Model(reference).Unobserved(-24, 4) && Model(reference).Unobserved(-20, 4), "调用在所指范围内的访问仍被看到，范围之外不受影响");
        check.True(Model(Callee(Transfer.Value, MemoryAccess.None)).Escaped(-24, 4), "反例：按值传递的整数里的帧地址去向不明，仍然逃逸");
        check.True(!Model(Callee(Transfer.Reference, MemoryAccess.ReadWrite, index: 40)).Escaped(-24, 4), "签名没有列出的槽不是这次调用的实参，留在里面的旧地址不逃逸");
        // 被调方能把收到的 ref 带出去：返回 ref、指针，或含有它们的结构体；或者写进另一个按 ref 传入的这种结构体。
        DefinitionRef Structure(TypeRef content)
        {
            var type = new TypeDef { Index = 0, Assembly = "Tests.dll", Namespace = "Tests", Name = "Carrier", Token = 0, Attributes = System.Reflection.TypeAttributes.Public, IsValueType = true, IsEnum = false };
            type.Fields = [new FieldDef { Index = 0, Owner = type, Name = "Value", Type = content, Attributes = System.Reflection.FieldAttributes.Public, Offset = 0 }];
            return new(type, []);
        }
        bool Kept(TypeRef returned) => Model(reference with { Return = new(MachineSignature.ReturnIndex, returned, Transfer.Value, [new(abi.Convention.IntegerResults[0], 64, 0)], 8, MemoryAccess.None) }).Escaped(-24, 4);
        check.True(Kept(new ByRefRef(word)) && Kept(new PointerRef(word)) && Kept(fixture.Types.IntPtr), "返回 ref 或指针的调用可能返回收到的 ref 实参：所指的槽逃逸");
        check.True(Kept(Structure(new ByRefRef(word))) && Kept(Structure(Structure(new PointerRef(word)))), "返回的结构体里（含嵌套）有 ref 或指针：同样逃逸");
        check.True(!Kept(word) && !Kept(text) && !Kept(Structure(word)) && !Kept(Structure(text)), "反例：返回值里没有地址时，ref 实参只在调用期间有效");
        bool Written(TypeRef other, MemoryAccess access = MemoryAccess.ReadWrite, int index = -1) => Model(reference with { Arguments = [new(index, new ByRefRef(other), Transfer.Reference, [new(abi.Convention.IntegerArguments[0], 64, 0)], 8, access), .. reference.Arguments] }).Escaped(-24, 4);
        check.True(Written(Structure(new ByRefRef(word))), "被调方可以把一个 ref 实参写进另一个按 ref 传入的结构体（构造函数的 this）");
        check.True(Written(Structure(new ByRefRef(word)), index: 0) && Written(Structure(new PointerRef(new PrimitiveRef("void"))), index: 0), "写进另一个 ref 或 out 参数：那里的地址指向同样的类型，或指向什么不知道");
        check.True(!Written(Structure(new ByRefRef(fixture.Types.Int64)), index: 0), "反例：那里的地址指向的类型，这个实参里没有");
        check.True(!Written(Structure(word)) && !Written(Structure(new ByRefRef(word)), MemoryAccess.Read), "反例：那个结构体里没有地址，或被调方只读它");
        check.True(!Written(fixture.Types.IntPtr, index: 0) && Written(new PointerRef(word), index: 0), "反例：out IntPtr 装的是大小或句柄，不会指回别的实参；out 指针仍算");
        check.True(Model(null).Escaped(-24, 4), "反例：签名未知的调用仍使栈上的地址逃逸");
        check.True(!Model(Callee(Transfer.Value, MemoryAccess.None, text)).Escaped(-24, 4) && !Model(Callee(Transfer.Value, MemoryAccess.None, text)).Unobserved(-16, 8), "引用类型的实参只供这次调用读取，范围未知");
        check.True(!Model(reference, CallKind.Tail, 0, 40).Escaped(-24, 4) && Model(reference, CallKind.Tail, 0, 32).Unobserved(-24, 4), "尾调用的栈实参在返回地址与影子空间之后");

        // 经栈传入的副本指针：读到入口值时是副本的地址，槽在这之后改存别的局部也一样。地址可以由入口 SP 加偏移算出。
        var incoming = abi.Convention.IncomingStackArgumentOffset(abi.DataLayout) + 32;
        var callModel = new Cpp2CS.Machine.Lifting.FactsCallModel(GuardFacts(fixture), abi.Convention);
        (bool Copy, bool Slot) Incoming(bool before, bool after, bool sum = false)
        {
            var slot = new FrameAddress(incoming);
            Expr address = sum ? new Binary(BinOp.Add, new FrameAddress(0), Expr.C((ulong)incoming, 64), 64) : slot;
            var (pointer, content) = (new Variable(Storage.Gpr(0), 1), new Variable(Storage.Gpr(3), 1));
            var statements = new List<Stmt> { new Define(1, pointer, new Load(address, 64)), new Define(3, content, new Load(new Use(pointer, 64), 32)), new Return(5) { Value = new Use(content, 32) } };
            if (after) statements.Insert(1, new Store(2, slot, Expr.C(7, 64)));
            if (before) statements.Insert(0, new Store(0, slot, Expr.C(7, 32)));
            var function = new MachineFunction { Entry = 0, Range = new(0, 6, CodeRegion.Managed, default), Blocks = [new(0) { Statements = statements }] };
            var signature = new MachineSignature([new(0, word, Transfer.Copy, [new(Storage.Slot(32), 64, 0)], 4, MemoryAccess.Read)], null, null, 40);
            return MemoryPromotion.Run(function, signature, c => new(c, [], null), abi, callModel, abi.Convention.StackPointer).TryGet(out var layout, out _)
                ? (layout.Find(LocalSpace.Copy(0), 0, 4) is { Promoted: true }, layout.Find(LocalSpace.Frame, incoming, 8) is { Promoted: true }) : default;
        }
        check.Equal((true, true), Incoming(false, false), "栈上的副本指针：读出来就是副本的地址，槽自己也登记，把指针原样传走时要用它");
        check.Equal((true, true), Incoming(false, true), "栈上的副本指针：读过之后槽里改存别的局部");
        check.Equal((true, true), Incoming(false, false, sum: true), "栈上的副本指针：槽的地址写成帧地址加偏移");
        check.True(!Incoming(true, false).Copy, "反例：读之前槽已经改写过一半，读出来的不是副本的地址");
    }

    private static void CheckPrivateSpills(Assertions check)
    {
        var fixture = RuleCheckModel.Build(false);
        var facts = GuardFacts(fixture);
        var abi = facts.Abi;
        var pointer = abi.Convention.IntegerArguments[0];
        var home = abi.Convention.PrivateHomeRange(abi.DataLayout)!.Value;
        var model = new Cpp2CS.Machine.Lifting.FactsCallModel(facts, abi.Convention);
        var value = new MachineValue(0, fixture.Types.Int32, Transfer.Reference, [new(pointer, 64, 0)], 4, MemoryAccess.ReadWrite);
        var prior = new MachineSignature([value], null, null, 0);
        bool Promoted(long offset, bool result, Func<Expr, Stmt>? observe = null)
        {
            var slot = new FrameAddress(offset);
            var signature = result
                ? new MachineSignature([], value with { Index = MachineSignature.ReturnIndex, Transfer = Transfer.ResultBuffer, Access = MemoryAccess.Write }, null, 0)
                : new MachineSignature([value with { Transfer = Transfer.Copy, Access = MemoryAccess.Read }], null, null, 0);
            var statements = new List<Stmt>
            {
                new Store(0, slot, Expr.C(0, 32)),
                new Call(1, CallKind.Direct, Expr.C(1, 64)) { Sources = [pointer], Arguments = [slot] },
                new Store(2, slot, new Entry(pointer)),
                new Store(3, new Load(slot, 64), Expr.C(9, 32)),
            };
            if (observe is not null) statements.Add(observe(slot));
            statements.Add(new Return(5));
            var fn = new MachineFunction { Entry = 0, Range = new(0, 6, CodeRegion.Managed, default), Blocks = [new(0) { Statements = statements }] };
            var promotion = MemoryPromotion.Run(fn, signature, c => new(c, [], c.Address == 1 ? prior : null), abi, model, abi.Convention.StackPointer);
            return promotion.TryGet(out var layout, out _) && layout.Find(result ? LocalSpace.Result : LocalSpace.Copy(0), 0, 4) is { Promoted: true };
        }
        check.True(Promoted(home.Start, true) && Promoted(-16, false), "前一次调用观察同址旧值不妨碍结果指针和副本指针的私有暂存");
        check.True(!Promoted(home.End, true) && !Promoted(home.Start, true, s => new Store(4, new Entry(abi.Convention.IntegerArguments[1]), new Load(s, 64))),
            "反例：跨帧暂存或读回后写入可见内存仍逃逸");
        check.True(!Promoted(-16, true, s => new Call(4, CallKind.Indirect, Expr.C(2, 64)) { Sources = [pointer], Arguments = [s] })
            && !Promoted(home.Start, false, s => new Call(4, CallKind.Indirect, Expr.C(2, 64)) { Sources = [pointer], Arguments = [new Load(s, 64)] }),
            "反例：槽地址或读回的指针传入未知调用时仍逃逸");

        var slot = new FrameAddress(-8);
        var start = new Block(0) { Statements = [new Store(0, slot, new FrameAddress(home.Start)), new Call(1, CallKind.Direct, Expr.C(1, 64)) { Sources = [pointer], Arguments = [slot] }] };
        var handler = new Block(2) { IsLandingPad = true, Statements = [new Return(2) { Value = new Load(slot, 64) }] };
        var graph = new MachineFunction { Entry = 0, Range = new(0, 3, CodeRegion.Managed, default), Blocks = [start, handler] };
        MachineFunction.AddEdge(start, handler);
        start.Handler = handler;
        var frame = new FrameModel(graph, new BufferCallEffects(8));
        check.True(!frame.UnobservedAfter(start, 0, -8, 8), "反例：正常返回覆盖旧值时仍检查异常边上的读取");

        // 同一返回缓冲区覆盖原指针槽，正常路径随后宽读。异常路径在返回值尚未写入时读取。
        bool? ResultOverwrites(bool gap, bool exceptional)
        {
            var layouts = new StackTestLayouts();
            var word = (DefinitionRef)fixture.Types.Int32;
            layouts.Primitive(word.Definition, 4);
            var aggregate = new TypeDef { Index = 20, Assembly = "Tests.dll", Namespace = "Tests", Name = "Returned", Token = 0,
                Attributes = TypeAttributes.Public | TypeAttributes.SequentialLayout, IsValueType = true, IsEnum = false };
            FieldSlot Field(int at) => new(new FieldDef { Index = at, Owner = aggregate, Name = $"F{at}", Type = word,
                Offset = TypeLayout.ObjectHeaderSize + at, Attributes = FieldAttributes.Public }, word, TypeLayout.ObjectHeaderSize + at);
            layouts.Struct(aggregate, 16, 4, gap ? [Field(0), Field(8), Field(12)] : [Field(0), Field(4), Field(8), Field(12)]);
            var callee = new MethodRef(new MethodDef { Index = 10, Owner = aggregate, Name = "Produce", Token = 0,
                Attributes = MethodAttributes.Public | MethodAttributes.Static, ImplAttributes = 0, Slot = -1,
                ReturnType = new DefinitionRef(aggregate, []) }, [], []);
            var win = new Cpp2CS.Front.X64.Win64ManagedAbi(layouts, abi.DataLayout, abi.Convention);
            var signature = win.Machine(callee, out _)!;
            var buffer = new FrameAddress(-48);
            var invoke = new Call(2, CallKind.Direct, Expr.C(42, 64))
                { Sources = [signature.Return!.Pointer!.Register], Arguments = [buffer] };
            var entry = new Block(0) { Statements = [new Store(0, new FrameAddress(-16), Expr.C(1, 32)),
                new Store(1, buffer, new FrameAddress(-16)), invoke] };
            var normal = new Block(3) { Statements = [new Return(3) { Value = new Load(buffer, 64) }] };
            MachineFunction.AddEdge(entry, normal);
            var landing = new Block(4) { IsLandingPad = true, Statements = [new Return(4) { Value = new Load(buffer, 64) }] };
            if (exceptional)
            {
                MachineFunction.AddEdge(entry, landing);
                entry.Handler = landing;
            }
            var fn = new MachineFunction { Entry = 0, Range = new(0, 5, CodeRegion.Managed, default),
                Blocks = exceptional ? [entry, normal, landing] : [entry, normal] };
            fn.Renumber();
            var promotion = MemoryPromotion.Run(fn, new([], null, null, 0), c => new(c, [callee], signature), win, model, abi.Convention.StackPointer);
            return promotion.TryGet(out var layout, out _) ? layout.Cells.All(c => c.Promoted) : null;
        }
        check.True(ResultOverwrites(false, false) == true, "正常返回时连续字段写满旧指针槽");
        check.True(ResultOverwrites(true, false) == true, "返回缓冲区里的字段空隙不属于托管值，读到的旧内容没有意义，不算观察旧指针");
        check.True(ResultOverwrites(false, true) == false, "正常返回写满旧槽也不能截断异常边的读取");
    }

    private static void CheckJumpTableIndexTyping(Assertions check)
    {
        var fixture = RuleCheckModel.Build(false);
        var caller = fixture.Callers.Values.First(m => m.Parameters.Count >= 2);
        var callerRef = new MethodRef(caller, [], []);
        var regs = new Registrations
        {
            CodeRegistration = 0, MetadataRegistration = 0,
            Entries = [new CodeEntry(caller.Address, EntryKind.Method, callerRef, 0, null)],
            ByAddress = new Dictionary<ulong, CodeEntry[]> { [caller.Address] = [new CodeEntry(caller.Address, EntryKind.Method, callerRef, 0, null)] },
            Rgctx = new Dictionary<(string, uint), RgctxEntry[]>(), MetadataUsageSlots = [],
            TypePointers = new Dictionary<ulong, int>(), InvokerOf = new Dictionary<MethodDef, int>(),
        };
        var winAbi = new Cpp2CS.Front.X64.Win64ManagedAbi(fixture.Types.Layouts, TargetDataLayout.PeX64, Cpp2CS.Front.X64.X64Machine.CreateWin64Convention());
        var basis = new BaseFacts
        {
            Model = fixture.Model, Code = new EmptyCodeMap(), Machine = new ConventionMachine(Architecture.X64, winAbi.Convention),
            Abi = winAbi, Helpers = HelperDirectory.Empty, Registrations = regs, RuntimeLayout = RuntimeLayoutTable.Get(TargetAbi.Msvc),
        };
        var facts = new ProgramFacts(basis);
        var shapes = new Cpp2CS.Recovery.Calls.CallShapes(facts, winAbi, (_, _) => false);
        var callerSig = winAbi.Machine(callerRef, out _)!;
        var fn = new MachineFunction { Entry = caller.Address, Range = new(caller.Address, caller.Address + 0x40, CodeRegion.Managed, default), Blocks = [new(caller.Address) { End = caller.Address + 0x40, Statements = [] }] };
        var env = new MethodEnvironment(callerRef, callerSig, shapes);
        var values = ValueModel.Build(fn, env);
        var oracle = new Cpp2CS.Recovery.Typing.TypeOracle(fixture.Types, facts, callerRef, s => shapes.Of(s), values);
        var syms = values.Syms;
        var site = new Return(caller.Address + 0x10);

        var idxArg = syms.Arg(1, 32);
        var objArg = syms.Arg(0, 64);
        var innerTableRead = syms.Read(site, 0, syms.Binary(BinOp.Add, syms.Const(0x180000000, 64), syms.Binary(BinOp.Add, syms.Convert(ConvKind.ZeroExtend, idxArg, 64), syms.Const(0x2000, 64), 64), 64), 8);
        var twoLevelTable = syms.Binary(BinOp.Add,
            syms.Convert(ConvKind.ZeroExtend, syms.Read(site, 1, syms.Binary(BinOp.Add,
                syms.Binary(BinOp.Mul,
                    syms.Convert(ConvKind.SignExtend, innerTableRead, 64),
                    syms.Const(4, 64), 64),
                syms.Const(0x180001000, 64), 64), 32), 64),
            syms.Const(0x180000000, 64), 64);
        var twoLevelIdx = oracle.TableIndex(twoLevelTable, new(0x180002000, 1, TwoLevel: true));
        check.True(twoLevelIdx is ConcatSym { Parts: [var innerIdx, ConstSym { Value: 0 }] }
            && ReferenceEquals(innerIdx, idxArg), "两级常量跳转表下标解包还原原始整数索引");

        var fieldRead = syms.Read(site, 2, syms.Binary(BinOp.Add, objArg, syms.Const(0x40, 64), 64), 32);
        var fieldSwitch = syms.Binary(BinOp.Add,
            syms.Convert(ConvKind.ZeroExtend, syms.Read(site, 3, syms.Binary(BinOp.Add,
                syms.Binary(BinOp.Mul, syms.Convert(ConvKind.SignExtend, fieldRead, 64), syms.Const(4, 64), 64),
                syms.Const(0x180001000, 64), 64), 32), 64),
            syms.Const(0x180000000, 64), 64);
        var fieldIdx = oracle.TableIndex(fieldSwitch, new(0x180001000, 4, TwoLevel: false));
        check.True(fieldIdx is OpSym { Op: { Kind: OperatorKind.Convert, Conversion: ConvKind.SignExtend }, Args: [var innerField] }
            && ReferenceEquals(innerField, fieldRead), "对象字段作跳转表索引时不误剥离为对象引用");

        // 选择值按识别时的表地址与步长换算：下标的倍数并进比例、偏置并进常量偏移之后，仍是表里的第几项。
        Sym Wide(Sym value) => syms.Convert(ConvKind.ZeroExtend, value, 64);
        Sym Entry(Sym scaled, ulong table, int width) => syms.Read(site, 4, syms.Binary(BinOp.Add, scaled, syms.Const(table, 64), 64), width);
        Sym Times(Sym value, ulong factor) => syms.Binary(BinOp.Mul, value, syms.Const(factor, 64), 64);
        ulong? Chosen(Sym? selector, ulong argument) => selector is null ? null : Evaluate(selector, idxArg, argument) & 0xffffffff;
        var even = Wide(syms.Binary(BinOp.And, idxArg, syms.Const(6, 32), 32));
        foreach (var (width, stride) in new[] { (32, 4), (64, 8) })
        {
            var masked = oracle.TableIndex(Entry(Times(even, (ulong)stride), 0x180001000, width), new(0x180001000, stride, TwoLevel: false));
            check.True(new ulong[] { 0, 2, 4, 6, 7 }.All(x => Chosen(masked, x) == (x & 6)), $"选择值恒为偶数时仍是表里的第几项（表项 {stride} 字节）");
            var biased = oracle.TableIndex(Entry(Times(syms.Binary(BinOp.Add, Wide(idxArg), syms.Const(ulong.MaxValue, 64), 64), (ulong)stride), 0x180001000, width), new(0x180001000, stride, TwoLevel: false));
            check.True(new ulong[] { 1, 2, 9 }.All(x => Chosen(biased, x) == x - 1), $"选择值带偏置时从第一项算起（表项 {stride} 字节）");
            check.True(oracle.TableIndex(Entry(Times(Wide(idxArg), (ulong)stride / 2), 0x180001000, width), new(0x180001000, stride, TwoLevel: false)) is null
                && oracle.TableIndex(Entry(Times(Wide(idxArg), (ulong)stride), 0x180001002, width), new(0x180001000, stride, TwoLevel: false)) is null, $"反例：下标的比例或表的偏移不是步长的整数倍（表项 {stride} 字节）");
        }
        check.True(oracle.TableIndex(Entry(syms.Binary(BinOp.Add, Times(Wide(idxArg), 4), objArg, 64), 0, 32), new(0x180001000, 4, TwoLevel: false)) is null, "反例：表的地址不是常量");
        var pairs = oracle.TableIndex(Entry(Times(Wide(Entry(Times(even, 2), 0x180002000, 16)), 4), 0x180001000, 32), new(0x180002000, 2, TwoLevel: true));
        check.True(new ulong[] { 0, 2, 6 }.All(x => Chosen(pairs, x) == x), "二级索引表的选择值按内层表的步长换算");
    }

    /// <summary>选择值在实参取给定值时的结果。</summary>
    private static ulong Evaluate(Sym sym, Sym argument, ulong value) => Evaluate(sym, s => ReferenceEquals(s, argument) ? value : null);

    /// <summary>符号值在各实参取给定值时的结果。</summary>
    internal static ulong Evaluate(Sym sym, Func<Sym, ulong?> given)
    {
        sym = SymTable.Resolve(sym);
        if (given(sym) is { } value) return value & Expr.Mask(sym.Width);
        ulong Sub(Sym s) => Evaluate(s, given);
        switch (sym)
        {
            case ConstSym c: return c.Value;
            case SliceSym slice: return Sub(slice.Base) >> slice.Low & Expr.Mask(slice.Width);
            case ConcatSym concat:
                var (total, at) = (0UL, 0);
                foreach (var part in concat.Parts) { total |= Sub(part) << at; at += part.Width; }
                return total;
            case OpSym { Op: { Kind: OperatorKind.Convert, Conversion: var kind }, Args: [var inner] }:
                return kind == ConvKind.SignExtend && (Sub(inner) >> (inner.Width - 1) & 1) != 0 ? (Sub(inner) | ~Expr.Mask(inner.Width)) & Expr.Mask(sym.Width) : Sub(inner) & Expr.Mask(sym.Width);
            case OpSym { Op: { Kind: OperatorKind.Binary, Binary: var op }, Args: [var left, var right] }:
                return op switch { BinOp.Add => Sub(left) + Sub(right), BinOp.Sub => Sub(left) - Sub(right), BinOp.Mul => Sub(left) * Sub(right), BinOp.And => Sub(left) & Sub(right), BinOp.Or => Sub(left) | Sub(right),
                    BinOp.Xor => Sub(left) ^ Sub(right), BinOp.Shl => Sub(left) << (int)Sub(right), BinOp.LShr => Sub(left) >> (int)Sub(right), _ => throw new NotSupportedException(op.ToString()) } & Expr.Mask(sym.Width);
            case OpSym { Op.Kind: OperatorKind.Select, Args: [var test, var yes, var no] }: return Sub(test) != 0 ? Sub(yes) : Sub(no);
            case OpSym { Op.Kind: OperatorKind.Not, Args: [var negated] }: return Sub(negated) ^ 1;
            case OpSym { Op: { Kind: OperatorKind.Unary, Unary: UnOp.Not }, Args: [var flipped] }: return ~Sub(flipped) & Expr.Mask(sym.Width);
            case OpSym { Op: { Kind: OperatorKind.Unary, Unary: UnOp.Neg }, Args: [var opposite] }: return (0 - Sub(opposite)) & Expr.Mask(sym.Width);
            case OpSym { Op.Kind: OperatorKind.And or OperatorKind.Or, Args: var both }: return both.Select(Sub).Aggregate((a, b) => sym is OpSym { Op.Kind: OperatorKind.And } ? a & b : a | b);
            case OpSym { Op: { Kind: OperatorKind.Compare, Cond: var cond }, Args: [var first, var second] }: return Holds(cond, Sub(first), Sub(second), first.Width) ? 1UL : 0;
            default: throw new NotSupportedException(sym.ToString());
        }
    }

    /// <summary>两个 width 位的数按条件比较。</summary>
    internal static bool Holds(Cond condition, ulong a, ulong b, int width)
    {
        long Signed(ulong x) => (long)(x << (64 - width)) >> (64 - width);
        return condition switch
        {
            Cond.Eq => a == b, Cond.Ne => a != b, Cond.Slt => Signed(a) < Signed(b), Cond.Sle => Signed(a) <= Signed(b), Cond.Sgt => Signed(a) > Signed(b), Cond.Sge => Signed(a) >= Signed(b),
            Cond.Ult => a < b, Cond.Ule => a <= b, Cond.Ugt => a > b, Cond.Uge => a >= b, _ => throw new NotSupportedException(condition.ToString()),
        };
    }

    internal static ProgramFacts GuardFacts(RuleCheckModel.Fixture fixture)
    {
        var regs = new Registrations
        {
            CodeRegistration = 0, MetadataRegistration = 0, Entries = [],
            ByAddress = new Dictionary<ulong, CodeEntry[]>(),
            Rgctx = new Dictionary<(string, uint), RgctxEntry[]>(), MetadataUsageSlots = [],
            TypePointers = new Dictionary<ulong, int>(), InvokerOf = new Dictionary<MethodDef, int>(),
        };
        var winAbi = new Cpp2CS.Front.X64.Win64ManagedAbi(fixture.Types.Layouts, TargetDataLayout.PeX64, Cpp2CS.Front.X64.X64Machine.CreateWin64Convention());
        var basis = new BaseFacts
        {
            Model = fixture.Model, Code = new EmptyCodeMap(), Machine = new ConventionMachine(Architecture.X64, winAbi.Convention),
            Abi = winAbi, Helpers = HelperDirectory.Empty, Registrations = regs, RuntimeLayout = RuntimeLayoutTable.Get(TargetAbi.Msvc),
        };
        return new ProgramFacts(basis);
    }

    private static void CheckPromotedConstructorGuard(Assertions check)
    {
        var fixture = RuleCheckModel.Build(false);
        var facts = GuardFacts(fixture);
        var owner = fixture.HolderClass;
        var self = new MethodRef(fixture.Callers["Store"], [], []);
        var offset = (ulong)facts.RuntimeLayout.ClassCctorFinishedOrNoCctor;
        Expr Flag(TypeRef type) => new Load(new Binary(BinOp.Add, new Symbol(SymbolKind.Class, type), Expr.C(offset, 64), 64), 32);

        bool FoldGuard(TypeRef other, bool write = false, bool split = false)
        {
            var x = new Variable(Storage.Temp(0), 1);
            var y = new Variable(Storage.Temp(1), 1);
            var flag = new Variable(Storage.Temp(2), 1);
            var left = new Block(4) { Statements = [new Define(4, x, Flag(owner)), new Jump(4, 12)] };
            var right = new Block(8) { Statements = [new Define(8, y, Flag(other)), new Jump(8, 12)] };
            var head = new Block(12) { Statements = [
                new Phi(12, flag, [x, y]), new Branch(12, new Compare(Cond.Ne, new Use(flag, 32), Expr.C(0, 32)), 20, 16),
            ] };
            var address = split ? 18UL : 16UL;
            var init = new Block(address) { Statements = [
                new Call(address, CallKind.Direct, Expr.C(0, 64)) { Op = new(OpKind.RunClassConstructor, owner) }, new Jump(address, 20),
            ] };
            var slow = split ? new Block(16) { Statements = [new Jump(16, init.Start)] } : init;
            if (write) slow.Statements.Insert(split ? 0 : 1, new Store(16, Expr.C(32, 64), Expr.C(1, 32)));
            var exit = new Block(20) { Statements = [new Return(20)] };
            var start = new Block(0) { Statements = [new Branch(0, new Use(new Variable(Storage.Temp(3), 0), 1), 4, 8)] };
            var fn = new MachineFunction
            {
                Entry = 0, Range = new(0, 24, CodeRegion.Managed, default),
                Blocks = split ? [start, left, right, head, slow, init, exit] : [start, left, right, head, init, exit],
            };
            MachineFunction.AddEdge(start, left);
            MachineFunction.AddEdge(start, right);
            MachineFunction.AddEdge(left, head);
            MachineFunction.AddEdge(right, head);
            MachineFunction.AddEdge(head, exit);
            MachineFunction.AddEdge(head, slow);
            if (split) MachineFunction.AddEdge(slow, init);
            MachineFunction.AddEdge(init, exit);
            fn.Renumber();
            return new IdiomState(new IdiomRewriter(facts), fn) { self = self }.CompleteArms()
                && head.Statements.OfType<Call>().Any(c => c.Op?.Kind == OpKind.RunClassConstructor) && head.NormalSuccessors.SequenceEqual([exit]);
        }

        check.True(FoldGuard(owner), "各入边检查同一类时保留初始化路径");
        check.True(!FoldGuard(fixture.Target), "各入边检查的类不同不能合并");
        check.True(!FoldGuard(owner, write: true), "类初始化慢路径存在额外写入时保留守卫");
        check.True(FoldGuard(owner, split: true), "慢路径经跳转块到达类初始化时仍可消去守卫");
        check.True(!FoldGuard(owner, write: true, split: true), "跳转块另有写入时保留类初始化守卫");
    }

    private static void CheckUnboxGuardAcrossFrameStore(Assertions check)
    {
        var fixture = RuleCheckModel.Build(false);
        var structType = fixture.Types.Int32;
        var facts = GuardFacts(fixture);
        var objVar = new Variable(Storage.Gpr(2), 0);
        var klassVar = new Variable(Storage.Temp(100), 1);
        var savedVar = new Variable(Storage.Gpr(7), 0);
        var unboxedVar = new Variable(Storage.Gpr(0), 1);

        var elemOff = (ulong)facts.RuntimeLayout.ClassElementClass;
        var objElem = new Load(new Binary(BinOp.Add, new Load(new Use(objVar, 64), 64), Expr.C(elemOff, 64), 64), 64);
        var typeElem = new Load(new Binary(BinOp.Add, new Symbol(SymbolKind.Class, structType), Expr.C(elemOff, 64), 64), 64);

        var b0 = new Block(0x1000)
        {
            End = 0x1010,
            Statements =
            [
                new Call(0x1004, CallKind.Direct, Expr.C(0, 64))
                {
                    Op = new(OpKind.ThrowIf, "System.InvalidCastException"),
                    Arguments = [new Compare(Cond.Ne, typeElem, objElem)],
                },
                new Jump(0x100c, 0x1010),
            ],
        };
        var b1 = new Block(0x1010)
        {
            End = 0x1020,
            Statements =
            [
                new Store(0x1010, new Binary(BinOp.Add, new FrameAddress(0), Expr.C(0x18, 64), 64), new Use(savedVar, 64)),
                new Call(0x1014, CallKind.Direct, Expr.C(0, 64))
                {
                    Op = new(OpKind.Unbox, null),
                    Arguments = [new Use(objVar, 64), Expr.C(0, 64)],
                    Results = [Storage.Gpr(0)],
                    Defines = [unboxedVar],
                },
                new Return(0x1018),
            ],
        };
        var fn = new MachineFunction { Entry = 0x1000, Range = new(0x1000, 0x1020, CodeRegion.Managed, default), Blocks = [b0, b1] };
        MachineFunction.AddEdge(b0, b1);
        fn.Renumber();
        var state = new IdiomState(new IdiomRewriter(facts), fn);
        check.True(state.UnboxGuards()
            && b1.Statements.OfType<Call>().Any(c => c.Op?.Kind == OpKind.Unbox && Equals(c.Op.Operand, structType))
            && b0.Statements.All(s => s is not Call { Op.Kind: OpKind.ThrowIf }),
            "UnboxGuardsPass 跨越私有帧槽写回指令折叠拆箱类型检查");

        bool SplitGuard(Variable instance, TypeRef expected, bool fold)
        {
            var block = new Block(0)
            {
                Statements =
                [
                    new Call(0, CallKind.Direct, Expr.C(0, 64))
                    {
                        Op = new(OpKind.ThrowIf, "System.InvalidCastException"),
                        Arguments = [new Compare(Cond.Ne, objElem, typeElem)],
                    },
                    new Call(4, CallKind.Direct, Expr.C(0, 64))
                    {
                        Op = new(OpKind.Unbox, null),
                        Arguments = [new Use(instance, 64), new Symbol(SymbolKind.Class, expected)],
                    },
                    new Return(8),
                ],
            };
            var split = new MachineFunction { Entry = 0, Range = new(0, 12, CodeRegion.Managed, default), Blocks = [block] };
            split.Renumber();
            var passes = new List<PassStep>();
            new IdiomRewriter(facts).RecognizeSplitTypeChecks(split, passes);
            check.Equal(fold, passes.Any(p => p is { Name: "idioms.unbox.guards@split", RuleHit: true }), "规则在拆分之后重跑的命中记到方法的命中里");
            if (!fold) return block.Statements.Any(s => s is Call { Op.Kind: OpKind.ThrowIf });
            return block.Statements.All(s => s is not Call { Op.Kind: OpKind.ThrowIf })
                && block.Statements.OfType<Call>().Any(c => c.Op?.Kind == OpKind.Unbox && Equals(c.Op.Operand, structType));
        }
        check.True(SplitGuard(objVar, structType, true), "路径拆分后按唯一目标类恢复拆箱检查");
        check.True(SplitGuard(savedVar, structType, false), "拆箱对象不同保留检查");
        check.True(SplitGuard(objVar, fixture.Target, false), "拆箱目标类与检查不同保留检查");
        // 几种类型共用一段尾部：检查比较的类是合流值，照样成为拆箱的类型实参，拆开之后各得各的类型。
        var merged = new Use(new Variable(Storage.Temp(101), 3), 64);
        var shared = new Block(0)
        {
            Statements =
            [
                new Call(0, CallKind.Direct, Expr.C(0, 64))
                {
                    Op = new(OpKind.ThrowIf, "System.InvalidCastException"),
                    Arguments = [new Compare(Cond.Ne, objElem, new Load(new Binary(BinOp.Add, merged, Expr.C(elemOff, 64), 64), 64))],
                },
                new Call(4, CallKind.Direct, Expr.C(0, 64)) { Op = new(OpKind.Unbox, null), Arguments = [new Use(objVar, 64), Expr.C(0, 64)] },
                new Return(8),
            ],
        };
        var sharedState = new IdiomState(new IdiomRewriter(facts), new() { Entry = 0, Range = new(0, 12, CodeRegion.Managed, default), Blocks = [shared] });
        check.True(sharedState.UnboxGuards() && shared.Statements.OfType<Call>().Single() is { Op: { Kind: OpKind.Unbox, Operand: null }, Arguments: [_, var bound] } && bound == merged,
            "检查比较的类是合流值时作为拆箱的类型实参");

        var negB0 = new Block(0x2000)
        {
            End = 0x2010,
            Statements =
            [
                new Call(0x2004, CallKind.Direct, Expr.C(0, 64))
                {
                    Op = new(OpKind.ThrowIf, "System.InvalidCastException"),
                    Arguments = [new Compare(Cond.Ne, typeElem, objElem)],
                },
                new Jump(0x200c, 0x2010),
            ],
        };
        var negB1 = new Block(0x2010)
        {
            End = 0x2020,
            Statements =
            [
                new Store(0x2010, new Use(objVar, 64), Expr.C(0, 64)),
                new Call(0x2014, CallKind.Direct, Expr.C(0, 64))
                {
                    Op = new(OpKind.Unbox, null),
                    Arguments = [new Use(objVar, 64), Expr.C(0, 64)],
                    Results = [Storage.Gpr(0)],
                    Defines = [unboxedVar],
                },
                new Return(0x2018),
            ],
        };
        var negFn = new MachineFunction { Entry = 0x2000, Range = new(0x2000, 0x2020, CodeRegion.Managed, default), Blocks = [negB0, negB1] };
        MachineFunction.AddEdge(negB0, negB1);
        negFn.Renumber();
        var negState = new IdiomState(new IdiomRewriter(facts), negFn);
        check.True(!negState.UnboxGuards(), "反例：ThrowIf 与 Unbox 之间存在非帧槽内存写入时不折叠");
    }

    private static void CheckPartialOverwriteEscape(Assertions check)
    {
        var fixture = RuleCheckModel.Build(false);
        var facts = GuardFacts(fixture);
        var abi = facts.Abi;
        var model = new Cpp2CS.Machine.Lifting.FactsCallModel(facts, abi.Convention);
        var r0 = abi.Convention.IntegerResults[0];
        var cond = new Variable(abi.Convention.IntegerArguments[0], 0);
        var outPtr = new Use(new Variable(abi.Convention.IntegerArguments[1], 0), 64);
        var targetSlot = new FrameAddress(-8);

        bool? RunCase(Action<Block, Block, Block, Variable> wire)
        {
            var vInserted = new Variable(r0, 1);
            var b0 = new Block(0)
            {
                End = 4,
                Statements =
                [
                    new Store(0, targetSlot, Expr.C(1, 64)),
                    new Define(1, vInserted, new Insert(targetSlot, Expr.C(0, 8), 0)),
                ],
            };
            var b1 = new Block(4) { End = 8, Statements = [] };
            var b2 = new Block(8) { End = 12, Statements = [] };
            wire(b0, b1, b2, vInserted);
            var blocks = b1.Statements.Count > 0 || b2.Statements.Count > 0 ? new List<Block> { b0, b1, b2 } : new List<Block> { b0 };
            if (blocks.Count == 3)
            {
                b0.Statements.Add(new Branch(2, new Compare(Cond.Eq, new Use(cond, 64), Expr.C(0, 64)), b1.Start, b2.Start));
                MachineFunction.AddEdge(b0, b1);
                MachineFunction.AddEdge(b0, b2);
                b1.Statements.Add(new Jump(5, b2.Start));
                MachineFunction.AddEdge(b1, b2);
            }
            var fn = new MachineFunction { Entry = 0, Range = new(0, 16, CodeRegion.Managed, default), Blocks = blocks };
            fn.Renumber();
            Cpp2CS.Machine.Ssa.Propagate.Run(fn, Cpp2CS.Machine.Ssa.Dominators.Compute(fn));
            var promoted = MemoryPromotion.Run(fn, new MachineSignature([], null, null, 0), c => new(c, [], null), abi, model, abi.Convention.StackPointer);
            return promoted.TryGet(out var layout, out _) ? layout.Find(LocalSpace.Frame, -8, 8)?.Promoted : null;
        }

        // 1. 低 8 位被覆写，读者只读低 8 位：旧地址不逃逸。
        check.True(RunCase((b0, _, _, v) =>
        {
            b0.Statements.Add(new Store(2, outPtr, new Extract(new Use(v, 64), 0, 8)));
            b0.Statements.Add(new Return(3));
        }) != false, "部分覆写低 8 位且读者只读低 8 位时旧地址不逃逸");

        // 2. 低 8 位被覆写，读者读高位：旧地址逃逸。
        check.Equal<bool?>(false, RunCase((b0, _, _, v) =>
        {
            b0.Statements.Add(new Store(2, outPtr, new Extract(new Use(v, 64), 8, 8)));
            b0.Statements.Add(new Return(3));
        }), "部分覆写低 8 位但读者读高位时旧地址逃逸");

        // 3. 经 φ 合流后读了高位：旧地址逃逸。
        check.Equal<bool?>(false, RunCase((b0, b1, b2, v) =>
        {
            var other = new Variable(r0, 2);
            var merged = new Variable(r0, 3);
            b1.Statements.Add(new Define(4, other, Expr.C(0, 64)));
            b2.Statements.Add(new Phi(8, merged, [v, other]));
            b2.Statements.Add(new Store(9, outPtr, new Extract(new Use(merged, 64), 8, 8)));
            b2.Statements.Add(new Return(10));
        }), "部分覆写结果经合流后读高位时旧地址逃逸");

        // 4. 经 φ 合流后仍只读低 8 位：旧地址不逃逸。
        check.True(RunCase((b0, b1, b2, v) =>
        {
            var other = new Variable(r0, 2);
            var merged = new Variable(r0, 3);
            b1.Statements.Add(new Define(4, other, Expr.C(0, 64)));
            b2.Statements.Add(new Phi(8, merged, [v, other]));
            b2.Statements.Add(new Store(9, outPtr, new Extract(new Use(merged, 64), 0, 8)));
            b2.Statements.Add(new Return(10));
        }) != false, "部分覆写结果经合流后只读低位时旧地址不逃逸");

        // 5. 存进内存的宽度超过被换掉的位：旧地址逃逸。
        check.Equal<bool?>(false, RunCase((b0, _, _, v) =>
        {
            b0.Statements.Add(new Store(2, outPtr, new Use(v, 16)));
            b0.Statements.Add(new Return(3));
        }), "部分覆写结果按超过被换位数的宽度写入内存时旧地址逃逸");

        // 6. 没有读者：旧地址不逃逸。
        check.True(RunCase((b0, _, _, _) =>
        {
            b0.Statements.Add(new Return(3));
        }) != false, "部分覆写结果没有读者时旧地址不逃逸");
    }
}
