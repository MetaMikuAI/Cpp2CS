using Cpp2CS.Ir;

namespace Cpp2CS.Contracts;

/// <summary>
/// 调用的一个输入：合同给出的位置，以及其中属于实参的低位宽度。位置是寄存器，或相对调用时 SP 的栈槽（<see cref="Storage.Slot"/>）；
/// 各层只拿它作实参的身份，不区分是哪一种。
/// </summary>
public readonly record struct CallInput(Storage Location, int Width)
{
    public static implicit operator CallInput(Storage register) => new(register, register.Width);
}

/// <summary>一个调用目标读取的全部输入与写出的寄存器，以及依据。输入按原型的次序排列。</summary>
public sealed record CallSignature(CallInput[] Inputs, Storage[] Results, string Source)
{
    /// <summary>Inputs 列全了被调方读取的实参；否则还可能从栈上读取别的，要等目标确定。</summary>
    public bool Complete { get; init; } = true;
    public Storage[] Reads => Array.ConvertAll(Inputs, i => i.Location);
    public HelperPrototype? HelperPrototype { get; init; }
    /// <summary>托管签名中 MethodInfo* 参数的位置（IL2CPP 常不设置它，或原样转传调用方收到的值）。</summary>
    public Storage? MethodInfo { get; init; }
    /// <summary>同一地址登记了多个方法时，各方法放置 MethodInfo* 的位置；调用传入的值可能指名实际调用的方法。</summary>
    public IReadOnlyList<Storage> MethodInfos { get; init; } = [];
}
