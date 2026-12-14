using Cpp2CS.Model;

namespace Cpp2CS.Kernel.Vocabulary;

/// <summary>
/// 识别器可见的唯一只读分析视图（词汇接口）。
/// 约束：全部方法只读；参数与返回只使用不透明句柄以及 Cpp2CS.Model / Cpp2CS.Runtime 中的托管与运行时词汇，
/// 不暴露任何 Cpp2CS.Ir 类型、物理存储/寄存器编号或目标平台标识。
/// </summary>
public interface IVocabulary
{
    // ---- 上下文与站点枚举 ----

    /// <summary>目标指针字节宽度（仅用于与字宽相关的语义对齐判断，不暴露架构或 ABI 标识）。</summary>
    int PointerSize { get; }

    /// <summary>方法内全部调用点。</summary>
    IReadOnlyList<CallSiteId> Calls { get; }

    /// <summary>方法内全部条件分支点。</summary>
    IReadOnlyList<BranchSiteId> Branches { get; }

    /// <summary>方法内全部内存读取与写入站点。</summary>
    IReadOnlyList<AccessSiteId> Accesses { get; }

    /// <summary>方法内全部合流块（入度至少为 2 的基本块）。</summary>
    IReadOnlyList<BlockId> JoinBlocks { get; }

    // ---- 十二项核心词汇查询（设计图纸 6.5）----

    /// <summary>1. 调用的目标是哪种运行时 helper；非已知 helper 返回 null。</summary>
    HelperCallInfo? Helper(CallSiteId call);

    /// <summary>2. helper 或外部调用按 C 原型的第 index（0 起）个实参的值；不可得返回 null。</summary>
    ValueId? Argument(CallSiteId call, int index);

    /// <summary>3. 间接调用的目标值；直接调用返回 null。</summary>
    ValueId? Target(CallSiteId call);

    /// <summary>4. 符号值的种类：常量、参数、元数据实体、调用结果、读取、运算、合流、取址或未知。</summary>
    ValueKind Kind(ValueId value);

    /// <summary>5. 值所代表的元数据实体（含槽位地址或解析后的实体）；非元数据实体返回 null。</summary>
    MetadataEntity? Entity(ValueId value);

    /// <summary>6. 一次内存读取或写入落在哪种统一位置上（含基址、结构、字段、下标）。</summary>
    MemoryLocation Location(AccessSiteId access);

    /// <summary>7. 值的托管 IL 类型；尚未确定时返回 null。</summary>
    TypeRef? TypeOf(ValueId value);

    /// <summary>8. 沿入边 incomingEdge 流入合流值 phiValue 的值；不匹配时返回 null。</summary>
    ValueId? EdgeValue(ValueId phiValue, EdgeId incomingEdge);

    /// <summary>9. 分支是否有一侧只通向抛出异常（哪条边、抛出种类、抛出点与共享性）；否则返回 null。</summary>
    GuardInfo? Guard(BranchSiteId branch);

    /// <summary>10. 以该分支为入口的单入口区域（内部块、双臂、正常与异常出口、出口 φ 与逃逸值）；无法构成单入口区域时返回 null。</summary>
    RegionInfo? Region(BranchSiteId branch);

    /// <summary>两臂分别分支到同一对出口的单入口区域。仅说明控制流，不保证两臂语义一致。</summary>
    RegionInfo? PairedBranchRegion(BranchSiteId branch);

    /// <summary>11. 区域内的全部可观察效果（调用、内存写入、有序访存、未建模效果），按次序返回。</summary>
    IReadOnlyList<RegionEffect> Effects(RegionId region);

    /// <summary>
    /// 尝试为单出口区域的全部出口 φ 构建等价区域前值对应：
    /// 若每个非未知出口 φ 沿所有折叠入边都携带同一个在区域入口前已可用的值，返回对应清单；
    /// 否则（存在区域内新定义或各入边不等价）返回 null。
    /// </summary>
    IReadOnlyList<ExitValueMapping>? PreRegionExitMappings(RegionId region);

    /// <summary>12. 两个值经符号与位来源规范化后是否等价。</summary>
    bool SameValue(ValueId left, ValueId right);

    // ---- 值细部查询（配合 Kind 使用）----

    /// <summary>当 Kind(value) 为 Constant 时返回常量视图；否则返回 null。</summary>
    ConstantValue? Constant(ValueId value);

    /// <summary>当 Kind(value) 为 Parameter 时返回参数视图；否则返回 null。</summary>
    ParameterInfo? Parameter(ValueId value);

    /// <summary>当 Kind(value) 为 CallResult 时返回来源调用与结果编号；否则返回 null。</summary>
    CallResultInfo? CallResult(ValueId value);

    /// <summary>当 Kind(value) 为 Load 时返回对应的内存读取站点；否则返回 null。</summary>
    AccessSiteId? LoadAccess(ValueId value);

    /// <summary>当 Kind(value) 为 Operation 时返回规范化运算视图；否则返回 null。</summary>
    ValueOperation? Operation(ValueId value);

    /// <summary>当 Kind(value) 为 Phi 时返回定义该合流的基本块；否则返回 null。</summary>
    BlockId? PhiBlock(ValueId value);

    /// <summary>当值表示某已知内存位置的地址（例如字段取址、局部地址或元数据槽地址）时返回该位置；否则返回 null。</summary>
    MemoryLocation? AddressOf(ValueId value);

    // ---- 站点与控制流查询 ----

    /// <summary>调用点的完整只读视图。</summary>
    CallInfo Call(CallSiteId call);

    /// <summary>按指定托管方法签名从调用点提取接收者与隐藏 MethodInfo 实参值（经由内核 ABI 映射，不暴露物理存储）；签名不可分类返回 null。</summary>
    ManagedCallOperands? ManagedOperands(CallSiteId call, MethodRef method);

    /// <summary>条件分支点的完整只读视图（含按边归一化的谓词）。</summary>
    BranchInfo Branch(BranchSiteId branch);

    /// <summary>内存访问站点的完整只读视图。</summary>
    AccessInfo Access(AccessSiteId access);

    /// <summary>若基本块以条件分支结束，返回该分支站点；否则返回 null。</summary>
    BranchSiteId? BranchIn(BlockId block);

    /// <summary>基本块的全部入边。</summary>
    IReadOnlyList<EdgeId> IncomingEdges(BlockId block);

    /// <summary>基本块的全部出边。</summary>
    IReadOnlyList<EdgeId> OutgoingEdges(BlockId block);

    /// <summary>基本块入口处的全部合流值。</summary>
    IReadOnlyList<ValueId> BlockPhis(BlockId block);

    /// <summary>控制流边的源基本块。</summary>
    BlockId SourceBlock(EdgeId edge);

    /// <summary>控制流边的目标基本块。</summary>
    BlockId TargetBlock(EdgeId edge);

    /// <summary>控制流边是否为异常展开边。</summary>
    bool IsExceptionalEdge(EdgeId edge);

    /// <summary>判断基本块是否为拆分复制产生的合成块（false 表示原图中的原始基本块）。</summary>
    bool IsDuplicatedBlock(BlockId block);

    /// <summary>判断值 value 是否在站点 site 之前已定义并支配该站点（可安全用作替换操作数或出口不变量）。</summary>
    bool AvailableBefore(ValueId value, SiteRef site);

    /// <summary>查询到达指定站点 atSite 时帧单元 cell 各偏移切片的写入内容（用于栈上临时装箱、调用器参数表等）。</summary>
    IReadOnlyList<CellSliceWrite> ReachingCellWrites(FrameCellId cell, SiteRef atSite);

    // ---- 托管元数据与类型系统查询（基于实体身份，禁止按名称字符串分支）----

    /// <summary>按接收者静态类型与虚表槽号解析虚方法；无法解析返回 null。</summary>
    MethodRef? ResolveVirtualSlot(TypeRef receiverType, int slot);

    /// <summary>按接口类型与接口槽号解析接口方法；无法解析返回 null。</summary>
    MethodRef? ResolveInterfaceSlot(TypeRef interfaceType, int slot);

    /// <summary>解析委托类型的 Invoke 方法；非委托或无法解析返回 null。</summary>
    MethodRef? ResolveDelegateInvoke(TypeRef delegateType);

    /// <summary>判断类型 from 在托管类型系统中是否可赋值给类型 to。</summary>
    bool IsTypeAssignableTo(TypeRef from, TypeRef to);

    /// <summary>返回类在继承链中的深度（用于核对内联类层次检查中的深度常量）；不适用时返回 null。</summary>
    int? TypeHierarchyDepth(TypeRef type);
}
