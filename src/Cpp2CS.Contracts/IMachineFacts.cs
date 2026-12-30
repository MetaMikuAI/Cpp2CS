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
    /// <summary>提升与清理之后核对规范写法（诊断选项）。</summary>
    bool CheckForm { get; }
    HelperKind HelperKindAt(ulong address);
    /// <summary>调用这个地址最后做的是哪个运行时操作：地址自己没有身份、只是转到另一个时，按转到的那个算。</summary>
    HelperKind HelperReachedAt(ulong address) => HelperKindAt(address);
    /// <summary>共享字段写入模板的位宽（64 或 32）；按指针复制为 -1；不是模板为 0。</summary>
    int SharedFieldTemplateWidth(ulong address);
    /// <summary>内部调用实现地址（含纯跳转跳板入口）对应的 InternalCall 方法定义；不是内部调用入口时为空。</summary>
    MethodDef[] InternalCallImplementationsAt(ulong address);
    /// <summary>该地址是否为内部调用的原生实现或到实现地址的纯跳转跳板。</summary>
    bool IsInternalCallImplementation(ulong address);
}
