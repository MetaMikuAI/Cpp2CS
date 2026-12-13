namespace Cpp2CS.Managed;

public abstract record ManagedStatement(ulong Address)
{
    /// <summary>本语句中的位搬运可调用 BitConverter 而不会新增类初始化。缺少证明时使用局部重叠字段。</summary>
    public bool CanCallBitConverter { get; init; }
}
public sealed record ManagedAssignment(ulong Address, LocalValue Target, ManagedValue Value) : ManagedStatement(Address)
{
    /// <summary>
    /// 异常边上 φ 的赋值：局部只在异常到达处理块之后读取，而每个能到达的抛出点之前都有这样的赋值，
    /// 所以它的值只有在紧随其后的语句抛出时才能被观察到。
    /// </summary>
    public bool ExceptionArrival { get; init; }
}
/// <summary>写入字段、静态字段或数组元素。</summary>
public sealed record ManagedStore(ulong Address, ManagedValue Target, ManagedValue Value) : ManagedStatement(Address);
/// <summary>在原语句处对确切整数实例字段进行一次自然对齐的 volatile 读写。读取的结果可以丢弃。</summary>
public sealed record ManagedVolatileField(ulong Address, FieldValue Field, ManagedValue? Stored, LocalValue? Result) : ManagedStatement(Address);
/// <summary>调用。原生的尾调用也写成调用加返回，只有一种形式。</summary>
public sealed record ManagedCall(ulong Address, ManagedInvocation Invocation, LocalValue? Result) : ManagedStatement(Address)
{
    /// <summary>由内联认回（内联认回）得到：原生代码在此处内联了被调方法，执行对照按被调方法的方法体透明执行。</summary>
    public bool Inlined { get; init; }
    /// <summary>调用目标由被调本体及其转发链证明，输出时也须兑现该方法定义。</summary>
    public bool RequiresDefinition { get; init; }
    public MethodRef? CacheInitializer { get; init; }
    internal ConditionalInlineOrigin? ConditionalOrigin { get; init; }
}
// 条件内联经过区域复核。原始地址均来自被调体与调用方各自的原生代码，普通调用没有该凭据。
internal sealed record ConditionalInlineOrigin(ulong TemplateEntry, ulong TemplateRead, NativeConstruction Construction, ulong CallerRead, ulong CallerCall);
public sealed record ManagedReturn(ulong Address, ManagedValue? Value) : ManagedStatement(Address);
public sealed record ManagedJump(ulong Address, ManagedEdge Edge) : ManagedStatement(Address);
public sealed record ManagedBranch(ulong Address, ManagedValue Condition, ManagedEdge Taken, ManagedEdge Fallthrough) : ManagedStatement(Address);
/// <summary>按 int32 下标跳转（跳转表）：Cases[i] 是下标 i 的出边；下标越界不可达（原生代码在前驱中检查了上界）。</summary>
public sealed record ManagedSwitch(ulong Address, ManagedValue Index, IReadOnlyList<ManagedEdge> Cases) : ManagedStatement(Address);
/// <summary>抛出 Exception（引用类型的值）。</summary>
public sealed record ManagedThrow(ulong Address, ManagedValue Exception, bool PreserveStackTrace = false) : ManagedStatement(Address)
{
    public bool FromNullReferenceHelper { get; init; }
}
public sealed record ManagedRethrow(ulong Address) : ManagedStatement(Address);
public sealed record ManagedEndFault(ulong Address) : ManagedStatement(Address);
/// <summary>await Task（只出现在 源码视图提升 提升出的 C# 输出方法体里）；Result 为 null 表示丢弃结果或无结果。</summary>
public sealed record ManagedAwait(ulong Address, ManagedValue Task, LocalValue? Result) : ManagedStatement(Address);
/// <summary>部分方法体中未恢复的语句；Terminal 为真时它结束所在的块（未恢复的终结语句）。</summary>
public sealed record ManagedHole(ulong Address, string Reason, bool Terminal) : ManagedStatement(Address)
{
    /// <summary>已证实在这条语句发生前求值的操作数，按原顺序保留。</summary>
    public IReadOnlyList<ManagedValue> Inputs { get; init; } = [];
}
/// <summary>Condition 成立时以无参构造函数 Exception 新建异常并抛出（L2 的判空、越界与 ThrowIf 未被后续访问吸收时）。</summary>
public sealed record ManagedCheck(ulong Address, ManagedValue Condition, MethodRef Exception) : ManagedStatement(Address);
