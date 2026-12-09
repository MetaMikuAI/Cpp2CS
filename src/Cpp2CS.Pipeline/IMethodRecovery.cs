using Cpp2CS.Managed;
using Cpp2CS.Model;

namespace Cpp2CS.Pipeline;

/// <summary>单个方法的恢复契约（返回 <see cref="ManagedBody"/> 或洞），供执行对照器与发布流程调用。</summary>
public interface IMethodRecovery : IMethodResults
{
    MethodRecoveryResult Recover(RecoveryTarget target);
    MethodRecoveryResult? Summary(MethodRef method);
}

/// <summary>内核未接入时的占位实现：对所有方法返回"内核尚未接入"洞。</summary>
public sealed class UnimplementedMethodRecovery : IMethodRecovery
{
    private const string Message = "恢复内核尚未接入（待 P2.4 接上）";

    public MethodRecoveryResult Recover(RecoveryTarget target) =>
        new(target.Method, target.Entry, null, [new RecoveryHole(target.Entry, Message)]);

    public MethodRecoveryResult Recover(MethodRef method, ulong entry) =>
        new(method, entry, null, [new RecoveryHole(entry, Message)]);

    public MethodRecoveryResult RecoverInstance(MethodRef method, ulong entry) =>
        new(method, entry, null, [new RecoveryHole(entry, Message)]);

    public MethodRecoveryResult RecoverDefinition(MethodDef method) =>
        new(MethodRef.Open(method), method.Address, null, [new RecoveryHole(method.Address, Message)]);

    public MethodRecoveryResult? Summary(MethodRef method) => null;
}
