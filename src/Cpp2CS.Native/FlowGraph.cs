using System.Collections.Immutable;

namespace Cpp2CS.Native;

// 所有身份都在一份不可变方法图内解释。Point 指向执行该指令之前的位置。
public readonly record struct ValueId(int Block, int Slot);
public readonly record struct Point(int Block, int Index);
public readonly record struct EdgeId(int Source, int Arm);
public readonly record struct MemoryVersion(int Block, int? LastStore);
public readonly record struct ValueDefinition(int Width, Point? Site);

public sealed record IncomingEdge(EdgeId Id, ImmutableArray<int> Arguments, MemoryVersion Memory)
{
    public ValueId Argument(int parameter) => new(Id.Source, Arguments[parameter]);
}

public sealed class FlowGraph
{
    private sealed record BlockIndex(ImmutableArray<ValueDefinition> Values, ImmutableArray<MemoryVersion> Memory);

    private readonly ImmutableArray<BlockIndex> indices;
    private readonly ImmutableArray<ImmutableArray<IncomingEdge>> incoming;

    public int AddressWidth { get; }
    public int? ReturnWidth { get; }
    public ImmutableArray<BasicBlock> Blocks { get; }

    public FlowGraph(int addressWidth, int? returnWidth, ImmutableArray<BasicBlock> blocks)
    {
        if (addressWidth is not (32 or 64)) throw new ArgumentOutOfRangeException(nameof(addressWidth));
        if (returnWidth is <= 0) throw new ArgumentOutOfRangeException(nameof(returnWidth));
        if (blocks.IsDefaultOrEmpty) throw new ArgumentException("方法缺少入口块。", nameof(blocks));

        AddressWidth = addressWidth;
        ReturnWidth = returnWidth;
        Blocks = blocks;
        var predecessors = new ImmutableArray<IncomingEdge>.Builder[blocks.Length];
        for (int i = 0; i < blocks.Length; i++)
        {
            if (blocks[i] is not { } block || block.ParameterWidths.IsDefault || block.Instructions.IsDefault
                || block.End is null || block.ParameterWidths.Any(width => width <= 0))
                throw new ArgumentException($"块 {i} 的参数、指令或终结指令不完整。", nameof(blocks));
            predecessors[i] = ImmutableArray.CreateBuilder<IncomingEdge>();
        }

        var tables = ImmutableArray.CreateBuilder<BlockIndex>(blocks.Length);
        for (int id = 0; id < blocks.Length; id++)
        {
            var table = IndexBlock(id);
            tables.Add(table);
            Connect(id, table, predecessors);
        }
        indices = tables.MoveToImmutable();
        incoming = predecessors.Select(edges => edges.ToImmutable()).ToImmutableArray();
    }

    public ImmutableArray<IncomingEdge> Incoming(int block) => incoming[block];

    // Site 为空的值是块参数，其 Slot 同时是各条入边上传参的位置。
    public ValueDefinition Definition(ValueId value) => indices[value.Block].Values[value.Slot];

    // Index 等于块的指令数时，返回终结指令观察到的内存版本。
    public MemoryVersion MemoryAt(Point point) => indices[point.Block].Memory[point.Index];

    private BlockIndex IndexBlock(int id)
    {
        var block = Blocks[id];
        var values = ImmutableArray.CreateBuilder<ValueDefinition>();
        foreach (int width in block.ParameterWidths) values.Add(new(width, null));
        var memory = ImmutableArray.CreateBuilder<MemoryVersion>(block.Instructions.Length + 1);
        var version = new MemoryVersion(id, null);

        for (int i = 0; i < block.Instructions.Length; i++)
        {
            memory.Add(version);
            var site = new Point(id, i);
            switch (block.Instructions[i])
            {
                case Instruction.Constant literal:
                    if (literal.Width <= 0 || literal.Bits.Sign < 0 || literal.Bits.GetBitLength() > literal.Width)
                        throw Invalid(site, "常量超出声明的位宽。");
                    values.Add(new(literal.Width, site));
                    break;
                case Instruction.Select select:
                    int width = Width(values, select.WhenTrue, site);
                    if (Width(values, select.Condition, site) != 1 || Width(values, select.WhenFalse, site) != width)
                        throw Invalid(site, "选择要求一位条件和等宽输入。");
                    values.Add(new(width, site));
                    break;
                case Instruction.Load load:
                    if (Width(values, load.Address, site) != AddressWidth || load.Width <= 0 || load.Width % 8 != 0)
                        throw Invalid(site, "读取需要完整地址和正的整字节位宽。");
                    values.Add(new(load.Width, site));
                    break;
                case Instruction.Store store:
                    if (Width(values, store.Address, site) != AddressWidth || Width(values, store.Value, site) % 8 != 0)
                        throw Invalid(site, "写入需要完整地址和整字节值。");
                    version = new(id, i);
                    break;
                default:
                    throw Invalid(site, "未知指令。");
            }
        }
        memory.Add(version);
        return new(values.ToImmutable(), memory.MoveToImmutable());
    }

    private void Connect(int id, BlockIndex table, ImmutableArray<IncomingEdge>.Builder[] predecessors)
    {
        var block = Blocks[id];
        var end = new Point(id, block.Instructions.Length);
        switch (block.End)
        {
            case Terminator.Jump jump:
                AddEdge(jump.To, 0);
                break;
            case Terminator.Branch branch:
                if (Width(table.Values, branch.Condition, end) != 1) throw Invalid(end, "分支条件必须是一位值。");
                AddEdge(branch.WhenTrue, 0);
                AddEdge(branch.WhenFalse, 1);
                break;
            case Terminator.Return exit:
                int? resultWidth = exit.Value is int value ? Width(table.Values, value, end) : null;
                if (resultWidth != ReturnWidth) throw Invalid(end, "返回值与方法签名不符。");
                break;
            default:
                throw Invalid(end, "未知终结指令。");
        }

        void AddEdge(Successor edge, int arm)
        {
            if (edge is null || edge.Target <= 0 || edge.Target >= Blocks.Length)
                throw Invalid(end, "边的目标越界或指向专用方法入口。");
            var parameters = Blocks[edge.Target].ParameterWidths;
            if (edge.Arguments.IsDefault || edge.Arguments.Length != parameters.Length)
                throw Invalid(end, "边实参与目标块的参数个数不符。");
            for (int i = 0; i < parameters.Length; i++)
                if (Width(table.Values, edge.Arguments[i], end) != parameters[i])
                    throw Invalid(end, $"边实参 {i} 与目标参数位宽不符。");
            predecessors[edge.Target].Add(new(new(id, arm), edge.Arguments, table.Memory[^1]));
        }
    }

    private static int Width(IReadOnlyList<ValueDefinition> values, int slot, Point point)
    {
        if ((uint)slot >= (uint)values.Count)
            throw Invalid(point, $"位值 {slot} 在此处没有定义。");
        return values[slot].Width;
    }

    private static ArgumentException Invalid(Point point, string message) =>
        new($"块 {point.Block}，指令 {point.Index}：{message}");
}
