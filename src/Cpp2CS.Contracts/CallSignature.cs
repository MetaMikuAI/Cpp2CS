using Cpp2CS.Ir;

namespace Cpp2CS.Contracts;

/// <summary>一个调用目标读取与写出的寄存器，以及依据。</summary>
public sealed record CallSignature(Storage[] Reads, Storage[] Results, string Source)
{
    public HelperPrototype? HelperPrototype { get; init; }
    /// <summary>托管签名中 MethodInfo* 参数的寄存器（IL2CPP 常不设置它，或原样转传调用方收到的值）。</summary>
    public Storage? MethodInfo { get; init; }
    /// <summary>同一地址登记了多个方法时，各方法放置 MethodInfo* 的寄存器；调用传入的值可能指名实际调用的方法。</summary>
    public IReadOnlyList<Storage> MethodInfos { get; init; } = [];
}
