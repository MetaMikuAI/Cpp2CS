using Cpp2CS.Ir;

namespace Cpp2CS.Contracts;

/// <summary>调用与返回的数据流约定：调用读取哪些存储、把结果写到哪里、破坏哪些存储。</summary>
public interface ICallModel
{
    IReadOnlyList<Storage> Reads(Call call);
    IReadOnlyList<Storage> Results(Call call);
    IReadOnlyList<Storage> Clobbers(Call call);
}
