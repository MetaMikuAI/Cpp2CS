namespace Cpp2CS.Runtime;

/// <summary>调用所表达的运行时操作。Operand：类型（TypeRef）、异常名、槽位号等，见 <see cref="OpKind"/>。</summary>
public sealed record RuntimeOp(OpKind Kind, object? Operand)
{
    public override string ToString() => Operand is null ? Kind.ToString() : $"{Kind}<{Operand}>";
}
