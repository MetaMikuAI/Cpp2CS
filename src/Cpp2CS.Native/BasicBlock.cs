using System.Collections.Immutable;
using System.Numerics;

namespace Cpp2CS.Native;

// 块内位值依次编号：先是参数，随后是按指令顺序产生的结果。写入只产生内存版本。
public sealed record BasicBlock(
    ImmutableArray<int> ParameterWidths,
    ImmutableArray<Instruction> Instructions,
    Terminator End);

public abstract record Instruction
{
    private Instruction() { }

    public sealed record Constant(int Width, BigInteger Bits) : Instruction;
    public sealed record Select(int Condition, int WhenTrue, int WhenFalse) : Instruction;
    public sealed record Load(int Address, int Width) : Instruction;
    public sealed record Store(int Address, int Value) : Instruction;
}

// Arguments 中的值号属于源块，位置对应目标块的参数序号。
public sealed record Successor(int Target, ImmutableArray<int> Arguments);

public abstract record Terminator
{
    private Terminator() { }

    public sealed record Jump(Successor To) : Terminator;
    public sealed record Branch(int Condition, Successor WhenTrue, Successor WhenFalse) : Terminator;
    public sealed record Return(int? Value = null) : Terminator;
}
