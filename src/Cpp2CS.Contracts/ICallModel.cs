using Cpp2CS.Ir;

namespace Cpp2CS.Contracts;

/// <summary>调用与返回的数据流约定：调用读取哪些输入、把结果写到哪里、破坏哪些存储。</summary>
public interface ICallModel
{
    CallingConvention Convention { get; }
    IReadOnlyList<CallInput> Inputs(Call call);
    /// <summary>目标的签名已知，Inputs 就是它读取的全部实参；否则还可能从栈上读取别的实参。</summary>
    bool Known(Call call);
    IReadOnlyList<Storage> Results(Call call);
    IReadOnlyList<Storage> Clobbers(Call call);
}
