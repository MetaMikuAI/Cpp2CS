using Cpp2CS.Image;
using Cpp2CS.Runtime;

namespace Cpp2CS.Contracts;

/// <summary>按事实层给出的调用目标签名查询；未命中时返回 null。</summary>
public interface ICallFacts
{
    CallSignature? ResolveSignature(ulong target);
}

/// <summary>机器层提升所需的事实例：代码地图、镜像、选项与 helper 形状。</summary>
public interface IFunctionFacts : ICallFacts
{
    ICodeMap Code { get; }
    IMachine Machine { get; }
    ImageDocument Image { get; }
    RuntimeStructLayout RuntimeLayout { get; }
    IExceptionContract Exceptions { get; }
    bool PromoteFrameSlots { get; }
    HelperKind HelperKindAt(ulong address);
    /// <summary>共享字段写入模板的位宽（64 或 32）；按指针复制为 -1；不是模板为 0。</summary>
    int SharedFieldTemplateWidth(ulong address);
}
