using System.Buffers.Binary;
using Cpp2CS.Facts;
using Cpp2CS.Ir;
using Cpp2CS.Machine.Flow;
using Cpp2CS.Model;

namespace Cpp2CS.Judge.Execution;

/// <summary>原生一侧：内存在平台模拟器中。</summary>
internal sealed class NativeSide(World world, INativeMemory memory) : Side(world)
{
    public override void Read(ulong address, Span<byte> bytes) => memory.Read(address, bytes);
    protected override void Store(ulong address, ReadOnlySpan<byte> bytes) => memory.Write(address, bytes);
    /// <summary>机器码自己写进去的内容。</summary>
    public void Logged(ulong address, ReadOnlySpan<byte> bytes)
    {
        CommitForWrite(address, bytes);
        Log(address, bytes);
    }
    public void StopNoReturn() => Result = "noreturn";
    /// <summary>依次走进的没有身份的托管函数，各记下当时已经有几个事件。</summary>
    public List<(ulong Address, int Event)> Unidentified { get; } = [];
    /// <summary>为了对上 CIL 而走进机器码的登记方法。</summary>
    public HashSet<ulong> Stepped { get; } = [];
    /// <summary>走进过的运行时 helper：照机器码执行，但它们不是任何托管方法的副本。</summary>
    public HashSet<ulong> Helpers { get; } = [];
    /// <summary>按事件序号记下的被调方法。</summary>
    public Dictionary<int, MethodRef> Called { get; } = [];
    /// <summary>核对身份的那一次走入返回时的结果，按要核对的方法的返回类型取；为 null 时没有正常返回。</summary>
    public string? Returned { get; set; }
    /// <summary>被测方法返回时两个结果寄存器的内容，不论它声明返回什么。</summary>
    public (ulong Integer, ulong Vector) ResultRegisters { get; set; }
}

/// <summary>
/// 平台无关的原生执行核心：通过 <see cref="INativePlatform"/> 驱动具体架构模拟器执行原机器码，
/// 在控制离开被测函数时按统一规则处理哨兵返回、委托陷阱、运行时 helper 桩与托管调用事件；
/// 映像装载、寄存器/栈实参布局、调用返回机制与异常展开均由平台层实现。
/// </summary>
[ShapeModel("原生执行", Basis = "平台无关核心驱动 Unicorn 执行原机器码；运行时服务按 libil2cpp 行为建模，未建模的调用作为事件如实记录并参与比较")]
internal sealed partial class NativeMachine : IDisposable
{
    internal const ulong InstructionLimit = 200_000;
    private const ulong ReturnBuffer = World.StackBase + 0x10000;
    private static readonly byte[] emptyStack = new byte[World.StackSize];

    /// <summary>冻结目录中已识别为运行时服务的 helper；目录中的 Unknown 项按普通代码处理。</summary>
    private bool RecognizedHelper(ulong address) => facts.Helpers.FrozenAt(address) is { Kind: not HelperKind.Unknown };

    private readonly INativePlatform platform;
    private readonly ProgramFacts facts;
    private readonly NoReturnOracle noReturn;
    private readonly Cpp2CS.Machine.Lifting.FunctionLifter fenceLifter;

    public bool HasInlineFence(ulong entry) => platform.HasInlineFence(entry);

    internal LiftedFunction LiftNative(ulong entry, bool simplify) =>
        fenceLifter.Lift(entry, returnValue: null, returnPieces: null, simplify: simplify, promoteFrameSlots: false);
    private readonly Dictionary<ulong, byte> saved = new();
    private readonly List<CodeFunction> entered = new();

    private NativeSide side = null!;
    private CodeFunction function = null!;
    private MethodDef testedMethod = null!;
    private IReadOnlyList<ExpectedCall> callees = [];
    /// <summary>CIL 侧按契约计算过的内建，还没有对上原生调用的那些。</summary>
    private List<(int Event, string Computation)> computed = [];
    private NativeAbiSignature tested = null!;
    private TypeRef testedReturnType = null!;
    private bool lastBlockEndedWithIndirectJump;
    private Exception? failure;

    public NativeMachine(ProgramFacts facts)
    {
        this.facts = facts;
        platform = NativePlatformFactory.CreatePlatform(facts);
        noReturn = new(facts.Machine, facts.Code);
        fenceLifter = new FunctionLifter(facts);
        platform.Initialize(
            OnBlock,
            OnWrite,
            OnUnmapped,
            address => failure ??= new Unsupported($"原生访问空指针页 0x{address:x}（pc 0x{platform.Pc:x}）"),
            detail => failure ??= new Unsupported(detail));
    }

    /// <summary>对照器自身基于被调方机器码的不返回判定（与 CIL 解释器共用）。</summary>
    public NoReturnOracle NoReturn => noReturn;

    /// <summary>本次执行覆盖的被测函数基本块（地址, 字节数）。</summary>
    public HashSet<(ulong Address, uint Size)> Covered { get; } = new();

    /// <summary>本次被测方法的原生执行走进的冻结目录之外的运行时区函数地址（去重）。</summary>
    public HashSet<ulong> OutsideFrozenRuntimeFunctions { get; } = new();

    /// <summary>覆盖率统计：已执行并集字节、有效分母字节与比值。</summary>
    internal readonly record struct CoverageStats(long CoveredBytes, long Denominator, double Ratio)
    {
        public long MissingBytes => Math.Max(0, Denominator - CoveredBytes);
        public bool IsFull => Denominator <= 0 || CoveredBytes >= Denominator;
    }

    /// <summary>
    /// 覆盖率按原生侧执行过的字节的并集计算，仅计落在被测函数代码范围（主体加片段）内的字节；
    /// 分母为这些代码范围的并集总字节数，x86-64 上再扣掉紧跟已执行 call 基本块后且位于函数范围内的单个 0xCC 字节。
    /// </summary>
    public double ComputeCoverage(CodeFunction code) => ComputeCoverageStats(code).Ratio;

    public CoverageStats ComputeCoverageStats(CodeFunction code)
    {
        var ranges = MergeIntervals(code.Fragments
            .Select(f => (f.Start, f.End))
            .Prepend((code.Start, code.End))
            .Where(r => r.End > r.Start));
        var totalBytes = ranges.Sum(r => (long)(r.End - r.Start));
        if (totalBytes <= 0) return new CoverageStats(0, 0, 0);

        var clipped = new List<(ulong Start, ulong End)>();
        foreach (var (address, size) in Covered)
        {
            if (size == 0) continue;
            var blockEnd = address + size;
            foreach (var (rStart, rEnd) in ranges)
            {
                var lo = Math.Max(address, rStart);
                var hi = Math.Min(blockEnd, rEnd);
                if (hi > lo) clipped.Add((lo, hi));
            }
        }
        var executed = MergeIntervals(clipped);
        var coveredBytes = executed.Sum(r => (long)(r.End - r.Start));

        var excludedTraps = new HashSet<ulong>();
        foreach (var (address, size) in Covered)
        {
            if (platform.TrailingCallTrapByte(address, size, code) is { } trap
                && !IntervalContains(executed, trap))
                excludedTraps.Add(trap);
        }

        var denominator = totalBytes - excludedTraps.Count;
        if (denominator <= 0) return new CoverageStats(0, 0, 1.0);
        return new CoverageStats(coveredBytes, denominator, Math.Min(1.0, (double)coveredBytes / denominator));
    }

    private static List<(ulong Start, ulong End)> MergeIntervals(IEnumerable<(ulong Start, ulong End)> intervals)
    {
        var sorted = intervals.OrderBy(i => i.Start).ThenBy(i => i.End).ToList();
        var merged = new List<(ulong Start, ulong End)>(sorted.Count);
        foreach (var (start, end) in sorted)
        {
            if (merged.Count > 0 && start <= merged[^1].End)
                merged[^1] = (merged[^1].Start, Math.Max(merged[^1].End, end));
            else
                merged.Add((start, end));
        }
        return merged;
    }

    private static bool IntervalContains(List<(ulong Start, ulong End)> merged, ulong point)
    {
        foreach (var (start, end) in merged)
        {
            if (point < start) return false;
            if (point < end) return true;
        }
        return false;
    }

    public int InferredIdentityChecks { get; private set; }
    public int GenericVirtualResolutions { get; private set; }
    /// <summary>原生事件观察回调（仅用于只跑原生侧的核对入口，正常执行对照为 null）。</summary>
    public Action<int, ulong, bool>? OnCallObserved { get; set; }
    public (int Unwinds, int Catches, int Cleanups) UnwindStats => platform.UnwindStats;

    /// <summary>
    /// 执行 method（入口 entry）。arguments 为按 ABI 各部分排列的实参位型；calleesFromCil 为 CIL 侧依次调用的方法。
    /// 环境不足时抛出 <see cref="Unsupported"/>。
    /// </summary>
    public NativeSide Run(World world, MethodRef method, NativeAbiSignature signature, IReadOnlyList<byte[]> arguments, IReadOnlyList<ExpectedCall> calleesFromCil, ulong? entry = null,
        IReadOnlyList<Substitution>? substitutions = null, IReadOnlyList<(int Event, string Computation)>? computed = null)
    {
        var start = entry ?? method.Method.Address;
        function = facts.Code.At(start) ?? throw new Unsupported("入口不在代码地图中");
        // 堆在每次执行开始时都是空的：上一次用过的地方清零，登记的填充去掉。
        if (side is not null) platform.Write(World.HeapBase, new byte[Math.Min(side.HeapTop - World.HeapBase, World.HeapSize)]);
        world.ForgetHeapPadding();
        side = new NativeSide(world, platform);
        tested = signature;
        testedMethod = method.Method;
        testedReturnType = method.Method.ReturnType.Substitute(method.TypeArguments, method.MethodArguments);
        callees = calleesFromCil;
        this.computed = [.. computed ?? []];
        entered.Clear();
        steps = 0;
        ResetSubstitutions(substitutions);
        pendingWrites.Clear();
        lastBlockEndedWithIndirectJump = false;
        failure = null;
        platform.ResetUnwind();
        // 映像恢复原状；每组输入开始前复位栈区为固定全零内容，消除跨用例/清单次序残留；Heap 区每次分配先清零
        Restore();
        world.ForgetInitializedRgctx();
        platform.InitializeRuntime(world.RuntimeBytes);
        platform.Write(World.StackBase, emptyStack);
        platform.InitializeThread();
        world.Active = side;
        defaultsReady = false;
        try
        {
            PrepareDefaultClasses(function);
            platform.ResetEntryState(World.Sentinel);
            var locations = StructAbi.Arguments(signature);
            if (locations.Length != arguments.Count) throw new InvalidOperationException("实参个数与 ABI 不符");
            var copy = World.StackBase + 0x20000;
            for (var i = 0; i < locations.Length; i++)
            {
                var location = locations[i];
                if (location.Indirect)
                {
                    platform.Write(copy, arguments[i]);
                    side.ArgumentCopy(copy, StructAbi.ArgumentTypes(method)[i], i);
                    PutLocation(location, StructAbi.Bytes(copy, 8), pointer: true);
                    copy = (copy + (ulong)arguments[i].Length + 15) & ~15UL;
                }
                else PutLocation(location, arguments[i]);
            }
            PutLocation(signature.MethodInfo, StructAbi.Bytes(world.MethodInfo(method), 8));
            if (signature.Return is { Indirect: true })
            {
                platform.Write(ReturnBuffer, new byte[world.StorageSize(testedReturnType)]);
                PutLocation(signature.Return, StructAbi.Bytes(ReturnBuffer, 8), pointer: true);
            }
            world.Budget.Begin();
            var error = platform.Start(start, InstructionLimit);
            if (failure is not null) throw failure is Unsupported or InvalidDataException or HangException ? failure : new Unsupported($"原生侧出错：{failure.Message}");
            if (side.Result is null) throw new Unsupported(error != 0 ? $"原生执行出错：{platform.FormatError(error)} @0x{platform.Pc:x}" : "原生执行超过指令数上限");
            return side;
        }
        finally
        {
            world.Active = null;
        }
    }

    private void Enter(CodeFunction body)
    {
        entered.Add(body);
        PrepareDefaultClasses(body);
    }

    private bool defaultsReady;

    /// <summary>运行时启动时就填好的核心类表：执行到引用它的代码之前按同样的内容填好。</summary>
    private void PrepareDefaultClasses(CodeFunction body)
    {
        if (defaultsReady || facts.DefaultClasses.Slots is not { Count: > 0 } slots) return;
        // 表的开头是核心库的映像，几项之后才是第一个类；生成代码拿的可能是表的起点。
        var (low, high) = (slots.Keys.Min() - 0x40, slots.Keys.Max());
        var refers = false;
        foreach (var reference in facts.Scan.Of(facts.Code.EntryIndex(body.Start)))
            refers |= reference.Target >= low && reference.Target <= high || reference.LoadedPointer(facts.Model.Image) is { } pointee && pointee >= low && pointee <= high;
        if (!refers) return;
        defaultsReady = true;
        foreach (var (slot, type) in slots)
        {
            SaveImage(slot, 8);
            platform.Write(slot, StructAbi.Bytes(side.World.Klass(type), 8));
        }
    }

    private void Restore()
    {
        foreach (var (address, value) in saved) platform.Write(address, [value]);
        saved.Clear();
    }

    private void SaveImage(ulong address, int size)
    {
        Span<byte> original = stackalloc byte[1];
        for (var a = address; a < address + (ulong)size; a++)
            if (!saved.ContainsKey(a) && platform.TryRead(a, original)) saved.Add(a, original[0]);
    }

    private void OnWrite(ulong address, int size)
    {
        if (World.Compared(address))
        {
            pendingWrites.Add((address, size));
        }
        else if (address - World.StackBase >= World.StackSize && address - World.ExceptionBase >= World.ExceptionSize) SaveImage(address, size);
    }

    private bool OnUnmapped(ulong address, int size)
    {
        failure ??= new Unsupported($"访问未映射地址 0x{address:x}（pc 0x{platform.Pc:x}）");
        return false;
    }

    private void OnBlock(ulong address, uint size)
    {
        try
        {
            side.World.Budget.Charge(size / 4 + 1);
            CloseWindow(address);
            var fromIndirectJump = lastBlockEndedWithIndirectJump;
            lastBlockEndedWithIndirectJump = false;
            // 递归调用自身入口也是调用（上一条执行的指令为间接跳转时按尾调用自身记事件；首次进入与直接跳转回入口维持原样）
            var recursive = address == function.Start && (platform.ReturnAddress != World.Sentinel || fromIndirectJump);
            if (!recursive && !(entered.Any(f => f.Start == address) && (CallsInternal(address) || CallsFolded(address) || side.Stepped.Contains(address) && !StepsInto(address))) && (function.Contains(address) || platform.IsErratumStub(address) || platform.IsInActiveHandler(address) || entered.Any(f => f.Contains(address)) || InSubstitute(address)))
            {
                if (function.Contains(address)) platform.ClearHelperFrame();
                // entered 缓存代码范围，不缓存调用帧；同一 helper 的后续调用也必须保存本次入口上下文。
                else if (entered.Any(f => f.Start == address))
                {
                    if (unidentified.Contains(address) && Substituted(address)) return;
                    if (side.Stepped.Contains(address)) CountStep();
                    var methods = side.World.Index.MethodsAt(address);
                    if (ContractIntrinsics.CanEnter(methods, testedMethod, side.World.Types))
                        CheckIntrinsicInstance(methods);
                    platform.EnterHelperFrame();
                }
                if (function.Contains(address)) Covered.Add((address, size));
                lastBlockEndedWithIndirectJump = platform.EndsWithIndirectJump(address, size);
                return;
            }
            FlushWrites();
            if (address == World.Sentinel) { Finish(); return; }
            if (platform.TryHandleHandlerReturn(address, side, function)) return;
            if (side.World.Index.IsMemoryBarrier(address))
            {
                side.Event("barrier");
                Back();
                return;
            }
            if (platform.TryHandleExceptionEntry(address, side, function)) return;
            if (platform.TryHandlePlatformUtility(address, side, Back)) return;
            // 只替代 GC 的页位图。包装中的实参搬运及引用写入由原始指令执行。
            if (platform.IsCardMark(address)) { Back(); return; }
            // 写首个引用字段的托管方法也可能只有一次存储和到写屏障的尾跳。
            // 已登记的托管入口仍需记录调用，只穿透没有托管身份的包装。
            if (platform.IsPassThroughBarrier(address) && side.World.Index.MethodsAt(address).Count == 0)
            {
                lastBlockEndedWithIndirectJump = platform.EndsWithIndirectJump(address, size);
                return;
            }
            if (platform.ImportAtSentinel(address) is { } externalImport)
            {
                Helper(new RuntimeHelper(address, HelperKind.Import, externalImport, "pe-iat-sentinel", 0));
                return;
            }
            if (side.World.DelegateAtTrap(address) is { } binding) { CallDelegate(binding); return; }
            var registered = side.World.Index.MethodsAt(address);
            var enters = !recursive && address - World.CodeBase >= World.CodeSize && ContractIntrinsics.CanEnter(registered, testedMethod, side.World.Types);
            if (enters || !recursive && Folded(address) && ComputedHere(address))
            {
                if (facts.Code.At(address) is not { } intrinsic || intrinsic.Start != address)
                    throw new Unsupported($"内建入口 0x{address:x} 缺少函数区间");
                if (enters) CheckIntrinsicInstance(registered);
                Enter(intrinsic);
                platform.EnterHelperFrame();
                lastBlockEndedWithIndirectJump = platform.EndsWithIndirectJump(address, size);
                return;
            }
            // 执行到内部调用实现体或到实现体的纯跳转跳板时，不进入非托管实现体，
            // 按对应的 InternalCall 托管方法记录调用事件；被测入口、已登记托管入口与冻结 helper 保持原有身份。
            if (CallsInternal(address))
            {
                Call(address);
                return;
            }
            if (facts.Helpers.FrozenAt(address) is { } helper)
            {
                if (platform.TryResolveGenericVirtual(facts, address, side.World))
                {
                    GenericVirtualResolutions++;
                    Back();
                    return;
                }
                // 不属于运行时服务的 helper（未内联的判空、条件抛出等普通代码）照常执行，不按分类结论打桩，
                // 免得两侧共用提升器的同一个分类结论而看不出它的错误
                if ((helper.Kind is HelperKind.NullCheck or HelperKind.Unknown or HelperKind.CompareExchangeReference or HelperKind.FieldAddress or HelperKind.ReadByteArray or HelperKind.GenericHasValue
                        || helper.Kind == HelperKind.Export && SelfContained(address))
                    && facts.Code.At(address) is { } body && body.Start == address)
                {
                    WalkInto(body, size, helper.Kind == HelperKind.Unknown && facts.Code.RegionOf(address) == CodeRegion.Managed);
                    return;
                }
                Helper(helper);
            }
            // 没有注册入口、也没有定义身份的托管函数（如方法的本地副本）是普通代码：照常执行，不打桩、不记调用事件。
            // CIL 侧按首差和发布清单进入方法体，两侧独立产生事件。
            else if (side.World.Index.MethodsAt(address).FirstOrDefault() is null && facts.Code.At(address) is { } local && local.Start == address
                && facts.Code.RegionOf(address) == CodeRegion.Managed)
            {
                WalkInto(local, size, identifiable: true);
                return;
            }
            // 委托的 Invoke 由运行时实现（ECMA-335 II.14.6），原生入口只转发到 invoke_impl：照常执行这段机器码，事件由陷阱记录，与内联的委托调用相同。
            else if (facts.Code.At(address) is { } forwarder && forwarder.Start == address
                && side.World.Index.MethodsAt(address).ToArray() is [_, ..] invokes && invokes.All(DelegateModel.IsInvoke))
            {
                Enter(forwarder);
                platform.EnterHelperFrame();
                lastBlockEndedWithIndirectJump = platform.EndsWithIndirectJump(address, size);
                return;
            }
            // 冻结目录之外的运行时区函数起点：照原样执行机器码，不读取产品一侧的按需分类结论。
            else if (side.World.Index.MethodsAt(address).FirstOrDefault() is null
                && facts.Code.At(address) is { } runtime && runtime.Start == address
                && facts.Code.RegionOf(address) == CodeRegion.Runtime)
            {
                OutsideFrozenRuntimeFunctions.Add(address);
                WalkInto(runtime, size, identifiable: false);
                return;
            }
            else if (!recursive && StepsInto(address))
            {
                CountStep();
                side.Stepped.Add(address);
                Enter(facts.Code.At(address)!);
                platform.EnterHelperFrame();
                lastBlockEndedWithIndirectJump = platform.EndsWithIndirectJump(address, size);
                return;
            }
            else Call(address);
        }
        catch (PlannedThrow e)
        {
            try { platform.RaiseObject(e.Object, side, function); }
            catch (Exception failure2) { failure ??= failure2; platform.Stop(); }
        }
        catch (Exception e)
        {
            failure ??= e;
            platform.Stop();
        }
    }

    /// <summary>公开导出里不碰全局数据、没有间接跳转的函数也是普通代码：它做什么全在自己的指令里，调用别的函数时到了那里再按那个函数处理。</summary>
    private bool SelfContained(ulong address)
    {
        if (facts.Code.EntryIndex(address) is not (>= 0 and var index) || facts.Scan.ShapeOf(index) is not { IndirectCalls: 0, IndirectJumps: 0 }) return false;
        foreach (var reference in facts.Scan.Of(index))
            if (reference.Kind is not (RefKind.Call or RefKind.TailCall)) return false;
        return true;
    }

    private void Finish()
    {
        CloseWindow(World.Sentinel, finished: true);
        side.ResultRegisters = (GetPiece(new(Storage.Gpr(0), 64, 0)), GetPiece(new(Storage.Vec(0), 64, 0)));
        var returned = tested.Return;
        if (returned is null) side.Return("void");
        else side.Return(string.Join(", ", side.World.Index.StructAbi.Observable(testedReturnType,
            ReadLocation(returned, returned.Indirect ? ReturnBuffer : null)).Select(v => $"0x{v:x}")));
        platform.Stop();
    }

    /// <summary>从 helper 或被调方法返回调用方；返回地址是哨兵时被测方法随即结束。</summary>
    private void Back()
    {
        if (platform.ReturnToCaller(World.Sentinel)) Finish();
    }

    private void CheckIntrinsicInstance(IReadOnlyList<MethodRef> methods)
    {
        if (!methods.Any(Side.IsGenericInstance)) return;
        var callee = methods[0];
        if (methods.Any(m => m.Method != callee.Method))
            throw new Unsupported("泛型内建入口对应多个方法定义");
        var actual = HiddenInstance(callee, side.World.Index.StructAbi.Signature(callee));
        if (ContractIntrinsics.Classify(actual, side.World.Types) == ContractIntrinsic.None)
            throw new Unsupported($"隐藏实参 {actual} 不符合内建契约");
    }

    private MethodRef HiddenInstance(MethodRef callee, NativeAbiSignature signature)
    {
        var hidden = StructAbi.Bits(ReadLocation(signature.MethodInfo));
        var instance = side.World.MethodOfInfo(hidden) ?? throw new Unsupported($"调用 {callee} 时隐藏实参 0x{hidden:x} 不是合成的 MethodInfo");
        // 被调方不读隐藏实参时，寄存器里可能仍是调用方的 MethodInfo。
        if (instance.Method != callee.Method)
            throw new AnotherMethod($"调用 {callee} 时隐藏实参 MethodInfo 属于另一方法 {instance}");
        return instance;
    }

    internal static MethodRef? SelectFoldedCallee(IReadOnlyList<MethodRef> candidates, MethodRef? expected)
    {
        if (candidates.Count <= 1 || expected is null) return candidates.FirstOrDefault();
        if (expected.Method is { IsStatic: false, Name: ".ctor" }
            && candidates.FirstOrDefault(c => c.Method is { IsStatic: false, Name: ".ctor", Parameters.Count: 0 } && !Side.IsGenericInstance(c)) is { } ctor)
            return ctor;
        return candidates.FirstOrDefault(c => c.Method.IsStatic == expected.Method.IsStatic
                && c.Method.Parameters.Count == expected.Method.Parameters.Count && !Side.IsGenericInstance(c))
            ?? candidates.FirstOrDefault(c => c.Method.IsStatic == expected.Method.IsStatic && !Side.IsGenericInstance(c))
            ?? candidates.FirstOrDefault();
    }

    /// <summary>
    /// 到了内部调用的实现体（或到它的纯跳转跳板），要记成一次调用。实现体只做数值计算、而 CIL 侧这一次不期望调用它时除外：
    /// CIL 侧按契约计算取整等函数，不记事件；原生的取整内联在别处时也直接调用 C 的 modf，它同时是 ModF 的实现体。这时照机器码执行，结果仍由真实指令算出。
    /// </summary>
    private bool CallsInternal(ulong address) => address != function.Start && !RecognizedHelper(address) && side.World.Index.MethodsAt(address).Count == 0
        && facts.InternalCalls.At(address) is { Length: > 0 } implemented
        && (!ContractIntrinsics.ComputesOnly(implemented, side.World.Types)
            || side.CallOrdinal < callees.Count && implemented.Contains(callees[side.CallOrdinal].Callee.Method));

    private bool Folded(ulong address) => address != function.Start && ContractIntrinsics.Mixed(side.World.Index.MethodsAt(address), side.World.Types);

    /// <summary>走进过的折叠入口又到了起点：这一次对不上 CIL 按契约计算的内建，要另记一次调用。</summary>
    private bool CallsFolded(ulong address) => Folded(address) && !ComputedHere(address);

    /// <summary>
    /// 折叠的入口上既有按契约计算的内建、又有普通方法，这一次调用的是哪一个，机器码里看不出来，与别的折叠入口一样看 CIL 说的是哪一个：
    /// 在同一处（此前的事件一样多）按契约算过这个内建对这组实参要算的东西，两侧说的就是同一件事，走进去照机器码执行、不记事件。
    /// 一次计算只对一次调用。对不上时照普通调用记，CIL 少写了一次调用仍看得出来。
    /// </summary>
    private bool ComputedHere(ulong address)
    {
        FlushWrites();
        if (!computed.Any(c => c.Event == side.Events.Count)) return false;
        var world = side.World;
        foreach (var method in world.Index.MethodsAt(address))
        {
            if (ContractIntrinsics.Classify(method, world.Types) is var operation && operation == ContractIntrinsic.None) continue;
            string computation;
            try { computation = side.Computation(method, operation, StructAbi.Arguments(world.Index.StructAbi.Signature(method)).Select(a => ReadLocation(a)).ToArray()); }
            // 寄存器里不是这个内建的实参，按它去读可能读不到。
            catch (Exception e) when (e is Unsupported or InvalidOperationException) { continue; }
            if (computed.FindIndex(c => c.Event == side.Events.Count && c.Computation == computation) is not (>= 0 and var found)) continue;
            computed.RemoveAt(found);
            return true;
        }
        return false;
    }

    /// <param name="identified">address 处的函数没有登记，已经另外证明它就是这个方法。</param>
    private void Call(ulong address, MethodRef? identified = null)
    {
        var world = side.World;
        var ordinal = side.CallOrdinal;
        var expected = ordinal < callees.Count ? callees[ordinal].Callee : null;
        // 内部调用实现地址没有已登记托管入口；CIL 侧期望的方法属于该地址候选时采用期望，否则只在候选唯一时绑定。
        var internalCalls = identified is null && address != function.Start && !RecognizedHelper(address)
            && world.Index.MethodsAt(address).Count == 0 ? facts.InternalCalls.At(address) : [];
        var callee = internalCalls.Length > 0
            ? expected is not null && internalCalls.Contains(expected.Method) ? expected
                : internalCalls is [var single] ? new MethodRef(single, [], [])
                : throw new Unsupported($"内部调用实现 0x{address:x} 对应多个方法，无法确定被调方法")
            : identified ?? (expected is not null && world.Index.CodeAddress(expected) == address ? expected
                : SelectFoldedCallee(world.Index.MethodsAt(address), expected) ?? throw new Unsupported($"调用未知目标 0x{address:x}"));
        // 内部调用事件目标是托管方法注册地址，与 CIL 侧的调用目标一致；直接实现体的实参按该托管方法签名读取（无隐藏 MethodInfo* 尾参）。
        var callTarget = internalCalls.Length > 0 || identified is not null ? world.Index.CodeAddress(callee) : address;
        var signature = world.Index.StructAbi.Signature(callee);
        var types = StructAbi.ArgumentTypes(callee);
        var locations = StructAbi.Arguments(signature);
        var indirectPointers = locations.Where(a => a.Indirect).Select(IndirectAddress).ToArray();
        side.CommitForCall([], indirectPointers);
        var rawArguments = locations.Select(a => ReadLocation(a)).ToArray();
        var arguments = world.Index.StructAbi.ObservableArguments(side, callee, types, rawArguments, out var argOffsets);
        side.CommitForCall(rawArguments, arguments);
        if (side.RuntimeTypeReturn(callee, arguments) is { } reflected)
        {
            var reflectionResult = signature.Return ?? throw new Unsupported("反射方法没有返回位置");
            PutLocation(reflectionResult, StructAbi.Bytes(reflected, world.StorageSize(callee.Method.ReturnType)));
            Back();
            return;
        }
        if (callee.Method is { IsStatic: false, Owner.FullName: "System.Enum" or "System.ValueType" or "System.Object" }
            && arguments.Length > 0 && arguments[0] is var receiver && receiver >= World.StackBase
            && receiver + RuntimeLayout.ObjectHeaderSize + 8 <= World.StackBase + World.StackSize
            && side.Read64(receiver + RuntimeLayout.ObjectMonitor) == ulong.MaxValue
            && world.TypeOfKlass(side.Read64(receiver + RuntimeLayout.ObjectKlass)) is DefinitionRef { Definition.IsValueType: true } boxedType
            && receiver + RuntimeLayout.ObjectHeaderSize + (ulong)world.StorageSize(boxedType) <= World.StackBase + World.StackSize)
        {
            // 原生栈临时对象的 klass、monitor=-1、值构成 Il2CppFakeBox，判定只读原生内存。
            // 值类型基类方法的栈上接收者映射为同值装箱对象；保留类型、值、其他实参和后续内存比较。
            var size = world.StorageSize(boxedType);
            var data = new byte[size];
            side.Read(receiver + RuntimeLayout.ObjectHeaderSize, data);
            var box = side.New(boxedType, RuntimeLayout.ObjectHeaderSize + size);
            side.RunClassConstructor(boxedType);
            side.Write(box + RuntimeLayout.ObjectHeaderSize, data);
            arguments[0] = box;
        }
        // 异常对象的无参构造不记事件，也不占调用序号（与 CIL 侧的约定相同）。
        if (arguments.Length > 0 && Side.InExceptionRegion(arguments[0]) && (callee.Method is { Name: ".ctor", Parameters.Count: 0 } || FoldedConstruction())) { Back(); return; }
        // 入口上折叠着几个异常的构造函数时，挑中的可能是带参数的那个。CIL 这一次不期望调用这个入口，对象的类型在它上面又有无参构造，就是那一个。
        bool FoldedConstruction() => identified is null && (expected is null || world.Index.CodeAddress(expected) != address)
            && side.TypeOf(arguments[0]) is DefinitionRef type && world.Index.MethodsAt(address).Any(m => m.Method is { Name: ".ctor", IsStatic: false, Parameters.Count: 0 } && m.Method.Owner == type.Definition);
        _ = side.NextCall();
        MethodRef? instance = null;
        if (Side.IsGenericInstance(callee))
        {
            if (callee.Method.Name == ".ctor" && DelegateConstructorInstance(callee, arguments[0]) is { } constructor) instance = constructor;
            else instance = HiddenInstance(callee, signature);
        }
        if (!(callee.Method is { Name: ".ctor", Parameters.Count: 0 } && Side.InExceptionRegion(arguments[0])))
        {
            // 不返回的被调方法照常记调用事件与实参，随后原生侧到此结束（不模拟返回、不进入 try/catch）。
            if (noReturn.IsNoReturn(callTarget))
            {
                side.Event(Side.CallText(callTarget, world.Index.StructAbi.CallInputs(callee, arguments, argOffsets), instance));
                side.StopNoReturn();
                platform.Stop();
                return;
            }
            OnCallObserved?.Invoke(side.CallEvents, callTarget, platform.IsCurrentCallProtected(function));
            side.Called[side.Events.Count] = callee;
            side.CallEvent(callTarget, world.Index.StructAbi.CallInputs(callee, arguments, argOffsets), instance);
        }
        world.Index.StructAbi.WriteBack(side, callee, ordinal, rawArguments);
        var returnType = callee.Method.ReturnType.Substitute(callee.TypeArguments, callee.MethodArguments);
        if (signature.Return is { } returned)
        {
            var value = side.EnumArrayReturn(callee, arguments) ?? world.ConstantReturn(callee, returnType) ?? world.ReturnBytes(ordinal, returnType);
            if (returned.Indirect)
            {
                var buffer = GetPiece(returned.Pieces[0]);
                side.Write(buffer, value);
                if (platform.ReturnBufferReturnedInIntResult) platform.SetIntResult(buffer);
            }
            else PutLocation(returned, value);
        }
        Back();
    }

    private void Helper(RuntimeHelper helper)
    {
        if (platform.TryExceptionHelper(helper, side, function, Back)) return;
        var world = side.World;
        ulong Arg(int i) => platform.GetIntArg(i);
        void Result(ulong value) => platform.SetIntResult(value);
        TypeRef TypeOfKlass(ulong klass) => world.TypeOfKlass(klass) ?? throw new Unsupported($"helper {helper} 的 klass 不是合成的");
        switch (helper.Kind)
        {
            case HelperKind.InitMethodRgctx:
            {
                var info = Arg(0);
                if (!world.InitMethodRgctx(info))
                    throw new Unsupported($"InitMethodRgctx 未识别泛型方法上下文 0x{info:x}");
                Result(info);
                break;
            }
            case HelperKind.InitMetadata:
            {
                // 元数据槽的读取、解析与发布属于运行时簿记，不记作可观察事件。
                var slot = Arg(0);
                if (facts.Usages.At(slot) is null) throw new Unsupported($"0x{slot:x} 不是元数据槽位");
                var word = side.Read64(slot);
                if (!ProgramModel.IsResolvedUsageWord(word))
                {
                    var usage = facts.Model.DecodeUsageWord(word) ?? throw new Unsupported($"槽 0x{slot:x} 的当前令牌 0x{word:x} 未知");
                    word = world.SlotValue(usage);
                    if (word != 0)
                    {
                        SaveImage(slot, 8);
                        Span<byte> bytes = stackalloc byte[8];
                        BinaryPrimitives.WriteUInt64LittleEndian(bytes, word);
                        platform.Write(slot, bytes);
                    }
                }
                if (helper.ReturnsInitializedMetadata || platform.ReturnsMetadataValue(helper.Address)) Result(word);
                break;
            }
            case HelperKind.ClassInit:
                side.RunClassConstructor(TypeOfKlass(Arg(0)));
                break;
            case HelperKind.ResolveIcall:
            {
                // il2cpp_resolve_icall 按注册名查表，返回实现体。实现体在引擎里，不在映像中：给出同名方法登记的入口，经它的调用就记成对那个方法的调用。
                var name = ImageStrings.CString(facts.Model.Image, Arg(0)) ?? throw new Unsupported("要解析的内部调用名字不在映像里");
                Result(world.Index.CodeAddress(world.Index.InternalCall(name) ?? throw new Unsupported($"内部调用的名字对不上唯一的方法 {name}")));
                break;
            }
            case HelperKind.MemoryBarrier:
                side.Event("barrier");
                break;
            case HelperKind.InitializedTypeInfo:
                break;
            case HelperKind.WriteBarrier when helper.Barrier is { } barrier:
            {
                if (barrier.StoredValue is { } valPos)
                    side.WriteValue(Arg(barrier.Destination), Arg(valPos), 8);
                break;
            }
            case HelperKind.ObjectNew:
            {
                // Object::New → NewAllocSpecific：分配后、返回前对该类调用 Runtime::ClassInit（il2cpp_runtime_class_init）。
                Result(side.NewObject(TypeOfKlass(Arg(0)), (int)side.ReadValue(Arg(0) + RuntimeLayout.ClassInstanceSize, 4), initializes: true));
                break;
            }
            case HelperKind.NewArray:
                Result(side.NewArray(TypeOfKlass(Arg(0)) as ArrayRef ?? throw new Unsupported("NewArray 的 klass 不是数组"), (long)Arg(1)));
                break;
            case HelperKind.Box:
            {
                var type = TypeOfKlass(Arg(0));
                if (type is DefinitionRef { Definition.FullName: "System.Nullable" }) throw new Unsupported("Nullable 装箱");
                var size = world.StorageSize(type);
                var data = new byte[size];
                side.Read(Arg(1), data);
                // Object::Box 也经 NewAllocSpecific 分配（同样触发类初始化），再复制值
                var box = side.New(type, RuntimeLayout.ObjectHeaderSize + size);
                side.RunClassConstructor(type);
                side.Write(box + RuntimeLayout.ObjectHeaderSize, data);
                Result(box);
                break;
            }
            case HelperKind.IsInst:
            {
                var instance = Arg(0);
                Result(instance != 0 && world.Index.IsInstance(side.TypeOf(instance), TypeOfKlass(Arg(1))) ? instance : 0);
                break;
            }
            case HelperKind.Unbox:
                // Object::Unbox 只越过对象头；判空与类型检查由调用方完成。
                Result(Arg(0) + RuntimeLayout.ObjectHeaderSize);
                break;
            case HelperKind.IsAssignableFrom:
                Result(world.Index.IsInstance(TypeOfKlass(Arg(1)), TypeOfKlass(Arg(0))) ? 1UL : 0);
                break;
            case HelperKind.InterfaceLookup:
            {
                var type = side.TypeOf(Arg(0)) as DefinitionRef ?? throw new Unsupported("接口查找的接收者不是类");
                var itf = TypeOfKlass(Arg(1));
                var pair = type.Definition.InterfaceOffsets.FirstOrDefault(p => p.Interface.Substitute(type.Arguments, []).Equals(itf));
                if (pair.Interface is null) throw new Unsupported($"{type} 未实现 {itf}");
                Result(world.Klass(type) + (ulong)(RuntimeLayout.ClassVtable + (pair.Offset + (int)Arg(2)) * RuntimeLayout.VirtualInvokeDataSize));
                break;
            }
            case HelperKind.GetException:
            {
                var type = world.Types.Corlib(helper.Detail!);
                Result(side.New(type, world.Index.Facts.Layouts.Of(type)!.InstanceSize));
                break;
            }
            case HelperKind.Import when helper.Detail == "modf":
            {
                var fraction = NativeMathLibrary.Modf(BitConverter.Int64BitsToDouble(unchecked((long)platform.GetCFloatArgBits(0, 0, 64))), out var integral);
                side.Write(platform.GetCIntArg(1, 0), BitConverter.GetBytes(integral));
                platform.SetFloatResultBits(unchecked((ulong)BitConverter.DoubleToInt64Bits(fraction)), 64);
                break;
            }
            case HelperKind.Import when helper.Detail == "sincosf":
            {
                var value = BitConverter.UInt32BitsToSingle((uint)platform.GetCFloatArgBits(0, 0, 32));
                // 外部 libm 未包含在游戏映像中；以宿主 C 库核对 ABI，不据此证明目标平台的舍入实现。
                side.Write(platform.GetCIntArg(1, 0), BitConverter.GetBytes(NativeMathLibrary.Sinf(value)));
                side.Write(platform.GetCIntArg(2, 1), BitConverter.GetBytes(NativeMathLibrary.Cosf(value)));
                break;
            }
            case HelperKind.Import when NativeMathLibrary.Single(helper.Detail) is { } operation:
            {
                var result = operation(BitConverter.UInt32BitsToSingle((uint)platform.GetCFloatArgBits(0, 0, 32)));
                platform.SetFloatResultBits(BitConverter.SingleToUInt32Bits(result), 32);
                break;
            }
            case HelperKind.Import when helper.Detail is "fmodf" or "powf" or "atan2f":
            {
                var operation = helper.Detail switch { "fmodf" => NativeMathLibrary.Fmodf, "powf" => NativeMathLibrary.Powf, _ => NativeMathLibrary.Atan2f };
                var result = operation(BitConverter.UInt32BitsToSingle((uint)platform.GetCFloatArgBits(0, 0, 32)),
                    BitConverter.UInt32BitsToSingle((uint)platform.GetCFloatArgBits(1, 1, 32)));
                platform.SetFloatResultBits(BitConverter.SingleToUInt32Bits(result), 32);
                break;
            }
            case HelperKind.Import when helper.Detail == "acos":
            {
                var result = NativeMathLibrary.Acos(BitConverter.Int64BitsToDouble(unchecked((long)platform.GetCFloatArgBits(0, 0, 64))));
                platform.SetFloatResultBits(unchecked((ulong)BitConverter.DoubleToInt64Bits(result)), 64);
                break;
            }
            case HelperKind.Import when helper.Detail == "atan2":
            {
                var result = NativeMathLibrary.Atan2(BitConverter.UInt64BitsToDouble(platform.GetCFloatArgBits(0, 0, 64)),
                    BitConverter.UInt64BitsToDouble(platform.GetCFloatArgBits(1, 1, 64)));
                platform.SetFloatResultBits(BitConverter.DoubleToUInt64Bits(result), 64);
                break;
            }
            case HelperKind.Import when helper.Detail is "memcpy" or "memmove" or "memset" or "bzero":
                Result(MemoryImport(side, helper.Detail, Arg));
                break;
            default:
                throw new Unsupported($"helper {helper}");
        }
        Back();
    }

    /// <summary>按函数名取实参。bzero 是以（指针, 0, 长度）转调 memset 的跳板：长度是第二个实参，第三个没有意义。</summary>
    internal static ulong MemoryImport(Side memory, string name, Func<int, ulong> argument) => name == "bzero"
        ? MemoryImport(memory, "memset", argument(0), 0, argument(1)) : MemoryImport(memory, name, argument(0), argument(1), argument(2));

    internal static ulong MemoryImport(Side memory, string name, ulong destination, ulong sourceOrValue, ulong count)
    {
        // 宿主读写不经过模拟器的零页钩子。拷贝前先检查两端，避免从映像头取数。
        if (destination < 0x1000) throw new Unsupported($"{name} 目的地址在零页 0x{destination:x}");
        if (name != "memset" && sourceOrValue < 0x1000) throw new Unsupported($"{name} 源地址在零页 0x{sourceOrValue:x}");
        if (count > World.HeapSize) throw new Unsupported($"{name} 请求长度超出验证堆容量：0x{count:x}");
        memory.World.Budget.Charge(ExecutionBudget.Bytes(count));
        var data = new byte[count];
        if (name == "memset") Array.Fill(data, (byte)sourceOrValue);
        else memory.Read(sourceOrValue, data);
        memory.Write(destination, data);
        return destination;
    }

    public void Dispose() => platform.Dispose();
}
