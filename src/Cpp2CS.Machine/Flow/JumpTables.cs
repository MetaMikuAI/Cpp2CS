using Cpp2CS.Ir;
using Cpp2CS.Machine.Algebra;
using Cpp2CS.Image;

namespace Cpp2CS.Machine.Flow;

using Storage = Cpp2CS.Ir.Storage;

/// <summary>基本块内的符号执行：寄存器取值表示为块入口值的表达式。只用于局部模式（跳转表、PLT 桩）。</summary>
public sealed class SymbolicState(CallingConvention convention, bool captureLoads = false)
{
    private readonly Dictionary<Storage, Expr> values = new();

    private sealed record Observation(object Identity, int Width) : Expr(Width);
    private bool opaque;

    public Expr Eval(Expr expr) => opaque ? new Unknown("opaque", expr.Width) : Fold.Simplify(ExprMap.Map(expr,
        e => e is Read read && values.TryGetValue(read.Storage, out var value) ? Fold.Convert(ConvKind.Truncate, value, read.Width) : null));

    public void Step(Stmt stmt)
    {
        switch (stmt)
        {
            case Assign assign:
                // 上界核对可追踪同一寄存器里已经取得的读值；同址的两条 load 是不同的观察。
                var rhs = captureLoads ? ExprMap.Map(assign.Value, e => e is Load load ? new Observation(new object(), load.Width) : null) : assign.Value;
                var value = Eval(rhs);
                if (assign.Target.Bank != Bank.Flags && value.Width < assign.Target.Width) value = Fold.Convert(ConvKind.ZeroExtend, value, assign.Target.Width);
                values[assign.Target] = value;
                break;
            case { RegisterWrite: { } target }:
                // 有序读取和独占写的状态结果是本次指令产生的新值。
                values[target] = new Observation(new object(), target.Width);
                break;
            case Call:
                foreach (var storage in convention.Clobbered) values[storage] = new Observation(new object(), storage.Width);
                break;
            case Opaque:
                opaque = true;
                break;
        }
    }
}

public static class JumpTables
{
    private const int MaxEntries = 4096;

    /// <summary>逐条入边证明实际寻址值有无符号上界，再从映像读取有序目标。</summary>
    public static ulong[]? Resolve(IInstructionLifter machine, Block block, ulong entry, Func<ulong, bool> inRange)
    {
        if (block.Start == entry || block.IsLandingPad || block.Predecessors.Count == 0) return null;
        var state = new SymbolicState(machine.Convention);
        foreach (var stmt in block.Statements.Take(block.Statements.Count - 1)) state.Step(stmt);
        var jump = (IndirectJump)block.Statements[^1];
        var resolver = new EntryConstants(machine, entry);
        // 表基址常在循环外算好放在被调用者保存的寄存器里：把能沿前驱确定为常量的入口值代入
        var target = Fold.Simplify(ExprMap.Map(state.Eval(jump.Target), e => e is Read r ? resolver.Resolve(r, block) : null));
        // 查表是最外层的读取；下标本身也可以来自读取（栈槽里的副本），嵌在查表地址里。
        var loads = ExprMap.Walk(target).OfType<Load>().ToList();
        var outer = loads.Where(l => !loads.Any(o => !ReferenceEquals(o, l) && ExprMap.Walk(o.Address).Any(e => ReferenceEquals(e, l)))).ToList();
        if (outer.Count != 1) return null;
        var load = outer[0];
        if (!Decompose(load.Address, out var tableBase, out var index, out var scale)) return null;
        if (ExprMap.Walk(index).Any(e => e is Unknown or Intrinsic)) return null;
        if (ExprMap.Walk(index).Any(e => e is Load))
        {
            // 两级索引跳转表（如 MSVC 字节索引表 + RVA 跳转表）：外层下标是对内层 8/16 位不可变表的零扩展读取。
            if (UnwrapZeroExtendedLoad(index) is not { Width: 8 or 16 } innerLoad) return null;
            if (!Decompose(innerLoad.Address, out var innerTable, out var rawIndex, out var innerScale)) return null;
            if (ExprMap.Walk(rawIndex).Any(e => e is Load or Unknown or Intrinsic)) return null;
            var outerCount = 0;
            foreach (var predecessor in block.Predecessors)
            {
                if (Bound(machine.Convention, predecessor, block, entry, rawIndex) is not { } limit) return null;
                outerCount = Math.Max(outerCount, limit);
            }
            return ReadTwoLevelTargets(machine.ImageContract, machine.JumpTables, innerTable, innerScale, innerLoad.Width,
                tableBase, scale, load.Width, outerCount,
                (entryAddress, word) => machine.JumpTables.EvaluateTarget(machine.Image, tableBase, entryAddress, word, target, load), inRange);
        }
        var count = 0;
        foreach (var predecessor in block.Predecessors)
        {
            if (Bound(machine.Convention, predecessor, block, entry, index) is not { } limit) return null;
            count = Math.Max(count, limit);
        }
        return ReadTargets(machine.ImageContract, machine.JumpTables, tableBase, scale, load.Width, count,
            (entryAddress, word) => machine.JumpTables.EvaluateTarget(machine.Image, tableBase, entryAddress, word, target, load), inRange);
    }

    private static Load? UnwrapZeroExtendedLoad(Expr expr) => expr switch
    {
        Load load => load,
        Ir.Convert { Kind: ConvKind.ZeroExtend } conv => UnwrapZeroExtendedLoad(conv.Operand),
        _ => null,
    };

    /// <summary>两级跳转表：先按有界原始下标读取内层字节/半字索引表，再按内层表项索引外层目标表。</summary>
    public static ulong[]? ReadTwoLevelTargets(IImageContract imageContract, IJumpTableContract jumpTables,
        ulong innerTable, ulong innerStride, int innerWidth,
        ulong outerTable, ulong outerStride, int outerWidth, int count,
        Func<ulong, Const, ulong?> target, Func<ulong, bool> inRange)
    {
        var image = imageContract.Image;
        if (count is <= 0 or > MaxEntries || innerWidth is not (8 or 16) || outerWidth is not (8 or 16 or 32 or 64)) return null;
        var innerBytes = innerWidth / 8;
        var outerBytes = outerWidth / 8;
        var targets = new ulong[count];
        for (var i = 0; i < count; i++)
        {
            if (i != 0 && innerStride > (ulong.MaxValue - innerTable) / (uint)i) return null;
            var innerAddress = innerTable + (uint)i * innerStride;
            var innerMap = image.Resolve(innerAddress);
            if (innerMap.Kind != AddressKind.FileBacked || innerMap.AvailableBytes < (uint)innerBytes) return null;
            if (!jumpTables.CanReadEntry(image, innerAddress, innerBytes)) return null;
            var innerIndex = image.ReadUnsigned(innerAddress, innerWidth);

            if (innerIndex != 0 && outerStride > (ulong.MaxValue - outerTable) / innerIndex) return null;
            var outerAddress = outerTable + innerIndex * outerStride;
            var outerMap = image.Resolve(outerAddress);
            if (outerMap.Kind != AddressKind.FileBacked || outerMap.AvailableBytes < (uint)outerBytes) return null;
            var pointer = outerWidth == imageContract.PointerBits ? image.FixedReadOnlyPointer(outerAddress) : null;
            if (pointer is null && !jumpTables.CanReadEntry(image, outerAddress, outerBytes)) return null;
            var word = pointer ?? image.ReadUnsigned(outerAddress, outerWidth);
            if (target(outerAddress, Expr.C(word, outerWidth)) is not { } pc || !inRange(pc)) return null;
            targets[i] = pc;
        }
        return targets;
    }

    // 目标均由同一不可变表的完整机器字给出。相同目标仍保留每一个有序 case 边。
    public static ulong[]? ReadTargets(IImageContract imageContract, IJumpTableContract jumpTables, ulong table, ulong stride, int width, int count,
        Func<ulong, Const, ulong?> target, Func<ulong, bool> inRange)
    {
        var image = imageContract.Image;
        if (count is <= 0 or > MaxEntries || width is not (8 or 16 or 32 or 64)) return null;
        var bytes = width / 8;
        var targets = new ulong[count];
        for (var i = 0; i < count; i++)
        {
            if (i != 0 && stride > (ulong.MaxValue - table) / (uint)i) return null;
            var address = table + (uint)i * stride;
            var mapping = image.Resolve(address);
            if (mapping.Kind != AddressKind.FileBacked || mapping.AvailableBytes < (uint)bytes) return null;
            var pointer = width == imageContract.PointerBits ? image.FixedReadOnlyPointer(address) : null;
            if (pointer is null && !jumpTables.CanReadEntry(image, address, bytes)) return null;
            var word = pointer ?? image.ReadUnsigned(address, width);
            if (target(address, Expr.C(word, width)) is not { } pc || !inRange(pc)) return null;
            targets[i] = pc;
        }
        return targets;
    }

    private static bool Decompose(Expr address, out ulong tableBase, out Expr index, out ulong scale)
    {
        tableBase = 0;
        index = address;
        scale = 1;
        if (address is not Binary { Op: BinOp.Add, Right: Const baseConst } add) return false;
        tableBase = baseConst.Value;
        switch (add.Left)
        {
            case Binary { Op: BinOp.Shl, Right: Const shift } shl:
                index = shl.Left;
                scale = 1UL << (int)shift.Value;
                break;
            case Binary { Op: BinOp.Mul, Right: Const factor } mul:
                index = mul.Left;
                scale = factor.Value;
                break;
            default:
                index = add.Left;
                break;
        }
        return true;
    }

    // 只有地址使用比较所见的位，或额外的位有明确来源时，上界才约束实际索引。
    private static bool CheckedIndex(Expr index, Expr compared, int count)
    {
        if (index == compared) return true;
        if (index is Ir.Convert { Kind: ConvKind.ZeroExtend or ConvKind.SignExtend } extension)
            return (extension.Kind == ConvKind.ZeroExtend || (ulong)(count - 1) <= Expr.Mask(extension.Operand.Width) / 2)
                && CheckedIndex(extension.Operand, compared, count);
        if (index.Width < compared.Width && (ulong)(count - 1) <= Expr.Mask(index.Width))
            return Fold.Convert(ConvKind.Truncate, compared, index.Width) == index;
        return index is Binary { Op: BinOp.And, Right: Const mask } && index.Width > compared.Width
            && mask.Value <= Expr.Mask(compared.Width) && Fold.Convert(ConvKind.Truncate, index, compared.Width) == compared;
    }

    private static int? Bound(CallingConvention convention, Block predecessor, Block block, ulong entry, Expr index)
    {
        if (predecessor.Statements.LastOrDefault() is not Branch branch || !predecessor.HasBranchSuccessors(branch)
            || predecessor.Handler == block || branch.Target == branch.Fallthrough) return null;
        var condition = branch.Condition;
        var taken = branch.Target == block.Start;
        var seen = new HashSet<Block>();
        while (seen.Add(predecessor))
        {
            var state = new SymbolicState(convention, captureLoads: true);
            foreach (var statement in predecessor.Statements) state.Step(statement);
            condition = state.Eval(condition);
            index = state.Eval(index);
            if (ExprMap.Walk(condition).Concat(ExprMap.Walk(index)).Any(e => e is Unknown or Intrinsic)) return null;
            if (condition is Compare { Right: Const limit } compare)
            {
                if (Bound(compare.Cond, taken, limit.Value) is not { } count) return null;
                if (CheckedIndex(index, compare.Left, count)) return count;
            }
            // NZCV 或索引可能由先前的块写入。只沿唯一正常入口回代同一份机器状态。
            if (predecessor.Start == entry || predecessor.IsLandingPad || predecessor.Predecessors is not [var prior]
                || prior.Handler == predecessor) return null;
            predecessor = prior;
        }
        return null;
    }

    internal static int? Bound(Cond condition, bool takenToBlock, ulong limit) =>
        IntegerBounds.BoundedEdge(condition, limit) is { Maximum: < MaxEntries } bound && bound.Taken == takenToBlock
            ? (int)bound.Maximum + 1 : null;
}

/// <summary>
/// 寄存器在块入口的常量值：所有前驱末尾的取值（递归到前驱的入口）都是同一个常量时成立。
/// 只在环上原样传递的前驱不提供约束（乐观处理，与稀疏条件常量传播一致）。
/// 表基址可以在很远的前驱里算好（大方法里隔着很多块），这里按工作表逐块回溯，不受路径长度限制。
/// </summary>
public sealed class EntryConstants(IInstructionLifter machine, ulong entry)
{
    private const int MaxNodes = 1 << 16;
    private readonly Dictionary<(Block, Storage), Const?> memo = new();
    private readonly Dictionary<Block, SymbolicState> ends = new();

    public Expr? Resolve(Read read, Block block) =>
        read.Storage.Bank == Bank.Gpr && read.Storage != machine.Convention.StackPointer && Entry(block, read.Storage) is { } value
            ? Fold.Convert(ConvKind.Truncate, value, read.Width)
            : null;

    private Const? Entry(Block block, Storage storage)
    {
        if (memo.TryGetValue((block, storage), out var known)) return known;
        return memo[(block, storage)] = Solve(block, storage);
    }

    private Const? Solve(Block start, Storage storage)
    {
        var visited = new HashSet<(Block, Storage)> { (start, storage) };
        var pending = new Stack<(Block Block, Storage Storage)>();
        pending.Push((start, storage));
        Const? agreed = null;
        while (pending.TryPop(out var node))
        {
            if (node.Block.Start == entry || node.Block.IsLandingPad || node.Block.Predecessors.Count == 0 || visited.Count > MaxNodes) return null;
            foreach (var predecessor in node.Block.Predecessors)
            {
                if (predecessor.Handler == node.Block) return null;
                switch (End(predecessor).Eval(new Read(node.Storage, node.Storage.Width)))
                {
                    case Const c when agreed is null || agreed.Value == c.Value:
                        agreed = c;
                        break;
                    case Read { Storage.Bank: Bank.Gpr } r when r.Width == node.Storage.Width:
                        if (visited.Add((predecessor, r.Storage))) pending.Push((predecessor, r.Storage));
                        break;
                    default:
                        return null;
                }
            }
        }
        return agreed;
    }

    private SymbolicState End(Block block)
    {
        if (ends.TryGetValue(block, out var known)) return known;
        var state = new SymbolicState(machine.Convention);
        foreach (var statement in block.Statements) state.Step(statement);
        return ends[block] = state;
    }
}
