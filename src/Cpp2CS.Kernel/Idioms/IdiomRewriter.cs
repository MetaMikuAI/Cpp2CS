using Cpp2CS.Facts;
using Cpp2CS.Machine.Flow;
using Cpp2CS.Image;
using Cpp2CS.Ir;

namespace Cpp2CS.Idioms;

/// <summary>L2 模板。每个模板命中一次计一次（见 <see cref="IdiomResult.Hits"/>）。</summary>
public enum Template
{
    /// <summary>读取元数据槽位 → Symbol。</summary>
    MetadataSlot,
    /// <summary>读取 Il2CppClass.static_fields → Symbol(StaticFields)。</summary>
    StaticFields,
    /// <summary>读取 MethodInfo.klass → Symbol(Class)。</summary>
    MethodClass,
    /// <summary>读取 MethodInfo.rgctx_data / Il2CppClass.rgctx_data → Symbol(Rgctx)。</summary>
    RgctxData,
    /// <summary>读取 RGCTX 数组第 i 项 → 表中条目（Class/Type/Method/Constrained）。</summary>
    RgctxEntry,
    /// <summary>方法级 s_Il2CppMethodInitialized 守卫及其中的 InitMetadata 调用：整体删除。</summary>
    MetadataInitGuard,
    /// <summary>cctor_finished_or_no_cctor 守卫 + il2cpp_runtime_class_init → RunClassConstructor。</summary>
    ClassConstructorGuard,
    /// <summary>initialized_and_no_error 位守卫 + InitializedTypeInfo → InitClass。</summary>
    InitClassGuard,
    /// <summary>MethodInfo.rgctx_data 为空守卫 + InitMethodRgctx → InitMethodRgctx。</summary>
    MethodRgctxGuard,
    /// <summary>条件分支到只抛异常的块 → NullCheck / BoundsCheck / ThrowIf。</summary>
    NullCheck, BoundsCheck, ThrowIf,
    /// <summary>内联的接口偏移扫描 + 慢路径查找 → InterfaceInvokeData。</summary>
    InterfaceDispatch,
    /// <summary>typeHierarchyDepth 比较 + typeHierarchy[depth-1] 比较 → TypeCheck。</summary>
    InlineTypeCheck,
    VirtualCall, InterfaceCall, DelegateCall, MethodPointerCall,
    /// <summary>MethodInfo.slot 读取 → 元数据中的槽位常量。</summary>
    MethodSlot,
    /// <summary>vtable[slot].method + 泛型方法实例 → 运行时解析泛型虚方法；之后经其 virtualMethodPointer 调用。</summary>
    GenericVirtualCall,
    /// <summary>直接调用已识别的运行时 helper → 对应操作。</summary>
    HelperCall,
    /// <summary>写屏障与其前紧邻的同一引用写入配对。</summary>
    WriteBarrier,
    /// <summary>守卫之外的 InitMetadata(槽位)：结果即槽位的值 → Symbol。</summary>
    LazyMetadataInit,
    /// <summary>PLT 导入调用。</summary>
    ImportCall,
    /// <summary>同一个 wrapper 分配、写入与抛出的完整配对。</summary>
    ManagedThrow,
    /// <summary>读全局缓存槽、为空解析并写回、经槽间接调用的 InternalCall 包装 → 对内部调用方法的直接调用。</summary>
    InternalCallWrapper,
    /// <summary>同样的缓存槽包装按独占槽归属与无封送签名 → 对 P/Invoke 方法的直接调用。</summary>
    PlatformInvokeWrapper,
}

/// <summary>模板没有消化的运行时痕迹：Category 用于汇总，Detail 是样例说明。</summary>
public readonly record struct Residual(ulong Address, string Category, string Detail);

public sealed class IdiomResult
{
    public Dictionary<Template, int> Hits { get; } = new();
    public List<Residual> Residuals { get; } = [];
    /// <summary>形态已命中、但证明没有成立的规则，用于把下游的洞归因到第一处拒绝。</summary>
    public List<Cpp2CS.Diagnostics.RuleRejection> Rejections { get; } = [];
    public List<string> Errors { get; } = [];
    public List<PassStep> Passes { get; init; } = [];
    /// <summary>本函数守卫中初始化的槽位、读取的槽位、守卫字节地址。</summary>
    public HashSet<ulong> InitializedSlots { get; } = [];
    public HashSet<ulong> ReadSlots { get; } = [];
    public HashSet<ulong> Guards => [.. GuardSlots.Keys];
    /// <summary>守卫字节 → 它的区域初始化的槽位（升序）。</summary>
    public Dictionary<ulong, ulong[]> GuardSlots { get; } = new();
    /// <summary>已证明为元数据初始化守卫的条件分支位置，供原生同形核对使用。</summary>
    public HashSet<ulong> MetadataGuardBranches { get; } = [];
    /// <summary>改写之前，对各类 helper 的调用点数与间接调用数。</summary>
    public Dictionary<HelperKind, int> HelperCalls { get; } = new();
    public int IndirectCalls { get; set; }

    public void Hit(Template template) => Hits[template] = Hits.GetValueOrDefault(template) + 1;
}

/// <summary>
/// L2 惯用法归一：在寄存器 SSA 上把 IL2CPP 生成代码的固定形态替换为带语义的 <see cref="RuntimeOp"/>。
/// 每个模板都检查完整形态（守卫条件按代入常量后的分支方向判定，区域内只允许模板规定的语句），
/// 不符合就不改动，留作 <see cref="Residual"/>。改动控制流之后重新传播并校验 SSA。
/// </summary>
public sealed class IdiomRewriter(ProgramFacts facts)
{
    public IdiomRewriter(BaseFacts facts) : this(new ProgramFacts(facts)) { }
    internal readonly ProgramFacts facts = facts;
    internal readonly ImageSection[] guardSections = facts.Model.Image.Sections
        .Where(s => (s.Flags & 1) != 0 && !s.Executable && s.Name != ".got").ToArray();
    internal readonly IManagedAbi abi = facts.Abi;
    internal readonly Cpp2CS.Machine.Lifting.FactsCallModel calls = new(facts, facts.Machine.Convention);
    private NativeCalleeFacts? nativeCallees;
    internal NativeCalleeFacts NativeCallees => nativeCallees ??= new(facts, RecoverUnusedInputs);
    private Cpp2CS.Recovery.Calls.CallShapes? shapes;
    internal Cpp2CS.Recovery.Calls.CallShapes Shapes => shapes ??= new(facts, abi, (_, _) => false);
    private Cpp2CS.Recovery.Calls.CallMemoryEffects? callEffects;
    internal Cpp2CS.Recovery.Calls.CallMemoryEffects CallEffects => callEffects ??= new(Shapes.Of, abi);
    internal bool UnusedInput(ulong entry, Storage register) => NativeCallees.UnusedInput(entry, register);
    internal bool UnusedResultBuffer(ulong entry) => NativeCallees.UnusedResultBuffer(entry);

    /// <summary>只读普查中的宽泛委托偏移标签；恢复器使用默认的严格归一。</summary>
    public bool AuditLegacyDelegateCalls { get; init; }
    /// <summary>仅供全程序普查保留 allocate/store/throw 的原始配对证据。</summary>
    public bool AuditRawManagedThrows { get; init; }
    /// <summary>恢复托管调用时清理未用输入的残值；事实推断仍保留原始调用参数。</summary>
    public bool RecoverUnusedInputs { get; init; }
    /// <summary>不做要靠登记签名给接收者定类型的改写。求函数形状时用：副本的入口没有登记签名，同一份代码两边会改写得不一样。</summary>
    public bool WithoutSignatures { get; init; }

    /// <summary>断开的规则；事实推断用的改写器不设置，断开只影响恢复。</summary>
    public IReadOnlySet<string> Without { get; init; } = new HashSet<string>();
    /// <summary>全部规则名。“@”之前是规则，之后是它在规则表之外重跑的位置；断开前者时各处都断开。</summary>
    public static IReadOnlySet<string> Rules => IdiomPipeline.Names;

    internal bool Enabled(string rule)
    {
        if (Without.Count == 0) return true;
        if (!Rules.Contains(rule)) throw new InvalidOperationException($"规则 {rule} 没有登记");
        return !Without.Contains(rule) && !Without.Contains(rule.Split('@')[0]);
    }

    /// <summary>运行一条有名字的规则：断开时不运行，命中记进 passes。</summary>
    internal bool Rule(string name, MachineFunction function, List<PassStep> passes, Func<bool> apply) =>
        Enabled(name) && new Cpp2CS.Machine.Algebra.PassList(function, passes).Run($"idioms.{name}", apply, static hit => hit);

    /// <param name="passes">每一步的命中记到这里；没给时记在结果里。</param>
    /// <param name="subject">
    /// 正在反编译的方法。同一个入口登记了几个方法时，共用的机器码按各自的 MethodInfo 取类和泛型实参，不能用别的方法的。
    /// </param>
    public IdiomResult Run(MachineFunction function, MethodRef? subject = null, List<PassStep>? passes = null)
    {
        IdiomState context = new IdiomState(this, function, passes) { subject = subject };
        context.Run();
        return context.Result;
    }

    /// <summary>
    /// 隐藏 MethodInfo 溢出到栈上时，内存提升之后才是入口值；经它读出的类、RGCTX 与条目按同样的规则识别。
    /// 只改写语句，调用方负责清理。
    /// </summary>
    internal bool ResolvePromotedMetadata(MachineFunction function, List<PassStep> passes, MethodRef? subject = null)
    {
        var state = new IdiomState(this, function, passes) { subject = subject, instance = subject };
        IdiomPipeline.IdentifySelf(state);
        return state.selfMethodInfo is not null && state.Rule("metadata.symbols@promoted", () => state.Symbols(rgctx: true));
    }

    /// <summary>T 的大小先存在栈上、用到时再读回来的，内存提升之后才认得出按它复制与清零的是 T 的值。只改写语句，调用方负责清理。</summary>
    internal bool RecognizePromotedCopies(MachineFunction function, List<PassStep> passes)
    {
        var state = new IdiomState(this, function, passes);
        return state.Rule("shared.values@promoted", () => SharedValuesPass.CopyOperations(state));
    }

    /// <summary>
    /// 路径拆分把类元数据的合流分开之后，内联类型检查才有单一类型，这里按同样的证明识别。
    /// 只改写语句，清理和 SSA 校验由拆分统一负责。
    /// </summary>
    internal bool RecognizeSplitTypeChecks(MachineFunction function, List<PassStep> passes)
    {
        var state = new IdiomState(this, function, passes);
        var known = function.Blocks.SelectMany(b => b.Statements).OfType<Call>().Where(c => c.Op?.Kind == OpKind.TypeCheck).Select(c => c.Site).ToHashSet();
        // 按位或而不是短路：分支形态与抛出形态可以同时存在。
        var changed = state.Rule("types.hierarchy@split", () => state.TypeChecks()) | state.Rule("types.chains@split", () => state.CheckedTypeChains());
        if (changed)
        {
            var errors = Cpp2CS.Machine.Ssa.Lowering.Cleanup(function);
            if (errors.Count > 0) throw new InvalidOperationException($"类型检查识别后 SSA 不成立：{errors[0]}");
            state.defs = new Defs(function, facts.RuntimeLayout);
            state.Rule("checked.types@split", () => SuccessfulTypeCheckValuesPass.Run(function, state.RawDefinition, state.Fresh, c => !known.Contains(c.Site)));
        }
        // 拆分复制出的块可能再次使用检查之前的原引用，重新把支配的成功检查细化到这些副本。
        state.defs = new Defs(function, facts.RuntimeLayout);
        changed |= state.Rule("checked.references@split", () => state.CheckedReferenceValues());
        if (changed && Cpp2CS.Machine.Ssa.Lowering.Cleanup(function) is [var cleanupError, ..])
            throw new InvalidOperationException($"类型细化后 SSA 不成立：{cleanupError}");
        state.defs = new Defs(function, facts.RuntimeLayout);
        // il2cpp-codegen-il2cpp.h 的 UnBox 按 element_class 检查类型。共享尾部拆开后才可能得到唯一的目标类。
        changed |= state.Rule("unbox.guards@split", () => state.UnboxGuards());
        // 只差槽号的几次接口调用合用一段尾部，拆开之后槽号才是常量。
        changed |= state.Rule("interface.operands@split", () => state.RefreshInterfaceOperands());
        changed |= state.Rule("checked.classes@split", () => CheckedClassValues.Run(function, state.RawDefinition, state.Fresh));
        return changed;
    }

    /// <summary>调用目标是运行时 helper（不含托管区域中没有注册表所有者的生成函数，它们按托管调用处理）。</summary>
    internal RuntimeHelper? HelperOf(Call call) =>
        call is { Kind: CallKind.Direct or CallKind.Tail, Target: Const target } && facts.Code.RegionOf(target.Value) is var region and not CodeRegion.Managed
            ? region == CodeRegion.Runtime ? facts.Helpers.Named(target.Value) : facts.Helpers.At(target.Value) : null;

    /// <summary>定义表：把 SSA 变量展开为定义它的表达式（深度有限），用于比较与形状匹配。</summary>
    internal sealed class Defs
    {
        private readonly Dictionary<Variable, Expr> values = new();
        private readonly Dictionary<Variable, Expr> defined = new();
        private readonly Dictionary<Variable, Block> joins = new();
        private readonly Expansion full;

        public Defs(MachineFunction function, RuntimeStructLayout layout)
        {
            full = new(values.GetValueOrDefault);
            foreach (var stmt in function.Blocks.SelectMany(b => b.Statements))
                if (stmt is Define define) values[define.Target] = defined[define.Target] = define.Value;
                else if (stmt is Call { Op.Kind: OpKind.InitClass, Arguments: [var subject], Defines: [{ } result] })
                    values[result] = subject;
            foreach (var block in function.Blocks)
                foreach (var phi in block.Statements.TakeWhile(s => s is Phi).Cast<Phi>()) joins[phi.Target] = block;
            foreach (var (_, define) in function.Dead) values.TryAdd(define.Target, define.Value);
            // 对象与其不可变类指针同时汇合；每条边必须逐一对应同一对象，不能只比较静态类型。
            foreach (var block in function.Blocks)
                foreach (var klass in block.Statements.OfType<Phi>())
                {
                    var objects = klass.Sources.Select(v => values.GetValueOrDefault(v) is Load { Width: 64, Address: Use { Width: 64 } obj }
                        ? obj.Variable : null).ToArray();
                    if (objects.Length == 0 || objects.Any(v => v is null)) continue;
                    if (objects.Distinct().ToArray() is [var same])
                    {
                        values[klass.Target] = new Load(new Use(same!, 64), 64);
                        continue;
                    }
                    var receiver = block.Statements.OfType<Phi>().FirstOrDefault(p => p.Sources.SequenceEqual(objects!));
                    if (receiver is not null) values[klass.Target] = new Load(new Use(receiver.Target, 64), 64);
                }
            // 各入边的相同纯表达式等价；内存读取仅允许已知不可变的类元数据。
            foreach (var phi in function.Blocks.SelectMany(b => b.Statements).OfType<Phi>())
            {
                var sources = phi.Sources.Select(v => Expand(new Use(v, 64))).Distinct().ToArray();
                // 一条入边上几次读取互相抵消时，剩下的式子不代表那里的值。
                if (sources is not [var source] || !phi.Sources.All(v => Intact(new Use(v, 64), source))) continue;
                if (ExprMap.Walk(source).All(e => e is Const or Use or Symbol or FrameAddress or Binary or Unary or Compare or Ir.Convert or Select or Logical or Not or Extract or Insert)
                    && !ExprMap.Walk(source).OfType<Use>().Any(u => u.Variable == phi.Target))
                {
                    values[phi.Target] = source;
                    continue;
                }
                // MethodInfo 的方法指针同样不可变：相同代码合并尾部后，指针读取经 φ 汇合。
                if (source is Load { Width: 64, Address: Symbol { Kind: SymbolKind.Method } }) { values[phi.Target] = source; continue; }
                var part = source is Ir.Convert { Kind: ConvKind.ZeroExtend } conversion ? conversion.Operand : source;
                if (part is Load { Address: Binary { Op: BinOp.Add, Left: Load { Width: 64 } or Symbol { Kind: SymbolKind.Class }, Right: Const offset } } metadata
                    && (metadata.Width == 8 && offset.Value == (ulong)layout.ClassTypeHierarchyDepth
                        || metadata.Width == 64 && offset.Value == (ulong)layout.ClassTypeHierarchy)) values[phi.Target] = source;
            }
        }

        /// <summary>变量是哪个块的合流值；不是合流值，或那个块已经并走时为 null。</summary>
        public Block? Join(Variable variable) => joins.TryGetValue(variable, out var block) && block.Statements.OfType<Phi>().Any(p => p.Target == variable) ? block : null;

        /// <summary>变量的定义表达式（不展开）；不是 Define 定义的为 null。</summary>
        public Expr? Raw(Variable variable) => values.GetValueOrDefault(variable);

        /// <summary>
        /// 只代入不读内存的定义，用来判断一个式子是不是常量。<see cref="Expand"/> 会穿过读取：同一字段隔着写入读两次代成同一个式子，
        /// 相减、异或就成了 0，而两次读到的可以不同。
        /// </summary>
        public Expr Pure(Expr expr, int depth = 8) => depth == 0 ? expr : Fold.Simplify(ExprMap.Map(expr, e =>
        {
            if (Low(e) is not { } use || !defined.TryGetValue(use.Variable, out var value)) return null;
            value = Used(value, use.Width);
            return ExprMap.Walk(value).Any(x => x is Load or Intrinsic or Unknown) ? null : Fold.Convert(ConvKind.Truncate, Pure(value, depth - 1), use.Width);
        }));

        /// <summary>读取一个变量的低位：直接按窄宽度读，或读出之后截断。</summary>
        private static Use? Low(Expr expr) => expr switch
        {
            Use use => use,
            Ir.Convert { Kind: ConvKind.Truncate, Operand: Use whole } narrow => whole with { Width = narrow.Width },
            _ => null,
        };

        /// <summary>只用到写入的低位时，不必知道其余的位。</summary>
        private static Expr Used(Expr value, int width) => value is Insert { Low: 0, Value: var low } && width <= low.Width ? low : value;

        /// <summary>
        /// 展开化简之后，原来读到的东西一样不少。同一字段的两次读取、两个来历相同的未知值代成同一个式子后会互相抵消，
        /// 那时剩下的式子不再说明原来的值。
        /// </summary>
        public bool Intact(Expr expr, Expr expanded) => Reads(expr).Count == Tops(expanded).Distinct().Count();

        /// <summary>式子里不在另一个读取地址之内的读取和未知值。</summary>
        private static IEnumerable<Expr> Tops(Expr expr) => expr is Load or Intrinsic or Unknown ? [expr] : ExprMap.Children(expr).SelectMany(Tops);

        /// <summary>式子经各级定义读到的内存和未知值，不化简。</summary>
        public HashSet<Expr> Reads(Expr expr)
        {
            var reads = new HashSet<Expr>();
            var seen = new HashSet<(Variable, int)>();
            void Collect(Expr part)
            {
                if (part is Load or Intrinsic or Unknown) { reads.Add(Expand(part)); return; }
                if (Low(part) is { } use)
                {
                    if (seen.Add((use.Variable, use.Width)) && values.TryGetValue(use.Variable, out var value)) Collect(Used(value, use.Width));
                    return;
                }
                foreach (var child in ExprMap.Children(part)) Collect(child);
            }
            Collect(expr);
            return reads;
        }

        /// <summary>
        /// 展开到底。同一个值嵌在不同深度的式子里，按 <see cref="Expand"/> 的深度上限展开会停在不同的地方，互相比较时认不出来。
        /// </summary>
        public Expr Full(Expr expr) => full.Of(expr);

        /// <summary>
        /// 展开按条件选出的地址：选的是哪几个展开，条件里只代入不读内存的定义。条件是在选择那里算的，连着里面的读取一起搬到用它的地方，
        /// 就越过了中间的写入和调用；条件自己直接读内存的，这个变量不展开。
        /// </summary>
        public Expr Choices(Expr expr, int depth = 8)
        {
            if (depth == 0) return expr;
            if (expr is Select choice) return choice with { Condition = Pure(choice.Condition), True = Choices(choice.True, depth - 1), False = Choices(choice.False, depth - 1) };
            if (expr is not Use use || !values.TryGetValue(use.Variable, out var value) || value is not (Use or Select)) return Expand(expr, depth);
            if (ExprMap.Walk(value).OfType<Select>().Any(s => ExprMap.Walk(s.Condition).Any(e => e is Load or Intrinsic or Unknown))) return expr;
            return Fold.Convert(ConvKind.Truncate, Choices(value, depth - 1), use.Width);
        }

        public Expr Expand(Expr expr, int depth = 8) => depth == 0 ? expr : Fold.Simplify(ExprMap.Map(expr, e =>
            e is Use use && values.TryGetValue(use.Variable, out var value)
                ? Fold.Convert(ConvKind.Truncate, Expand(value, depth - 1), use.Width)
                : null));
    }
}
