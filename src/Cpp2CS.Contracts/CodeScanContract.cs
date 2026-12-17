using Cpp2CS.Image;

namespace Cpp2CS.Contracts;

/// <summary>代码扫描引用类别：直接调用、尾调用、构造地址、读取、写入与 PC 相对地址。</summary>
public enum RefKind : byte
{
    Call,
    TailCall,
    Address,
    Load,
    Store,
    Adr,
}

/// <summary>函数内的一处引用。Size 只对 Load/Store 有意义（访问宽度）。</summary>
public readonly record struct CodeRef(ulong Site, ulong Target, RefKind Kind, byte Size);

/// <summary>函数内的统计：间接调用、间接跳转、返回；以及违反边界不变式的分支。</summary>
public readonly record struct FunctionShape(int IndirectCalls, int IndirectJumps, int Returns, int EscapingConditionals);

/// <summary>逐函数代码引用扫描结果的只读查询。</summary>
public interface ICodeScan
{
    ICodeMap Map { get; }
    IReadOnlyList<CodeRef> All { get; }
    IReadOnlyList<(ulong Site, ulong Target)> EscapingConditionals { get; }
    ReadOnlySpan<CodeRef> Of(int function);
    FunctionShape ShapeOf(int function);
}
