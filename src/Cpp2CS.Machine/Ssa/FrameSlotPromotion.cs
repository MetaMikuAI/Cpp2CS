using Cpp2CS.Machine.Flow;
using Cpp2CS.Ir;

namespace Cpp2CS.Machine.Ssa;

using Storage = Cpp2CS.Ir.Storage;

/// <summary>
/// 帧槽提升（mem2reg）：把不逃逸的标量栈槽改写成存储单元 <see cref="Storage.Slot"/> 的读写，
/// 随后由 <see cref="SsaBuilder"/> 只对栈槽再构建一次 SSA。只提升满足下列全部条件的槽：
/// 1. 槽在本帧内（相对入口 SP 的偏移为负）；正偏移是调用者的帧（栈传入的参数）。
/// 2. 每次访问都是直接读或写（地址是 FrameAddress、它与常量的加减，或定义为这两者的变量），互相重叠的访问起点和宽度都相同，不超过 128 位。
///    宽度混合的留给内存提升：那时托管签名划得出结构体的范围，不会拆散包含引用的 ABI 分量。
/// 3. 至少读一次、写一次。只写不读的槽可能是出参或隐藏的栈参数（目标未定的调用隐式读取，操作数里不列出），保持原样；
///    只由调用的操作数读取的槽也在传出实参区，别的调用可能隐式读取它，同样保持原样。
/// 4. 没有地址逃逸到它的下方或它本身：逃逸的地址（作为实参、被存储、进入 φ、参与其他运算）可能被用来访问它之上的整块区域，
///    例如按指针传出的结构体局部。
/// 原生对照不观察栈帧内容，提升不改变可观察行为；被删去的只是帧内的写入。
/// </summary>
public static class FrameSlotPromotion
{
    private sealed record Access(long Offset, int Width, bool IsStore, bool Outgoing = false);

    /// <summary>改写可提升的槽，返回提升的个数（为 0 时函数不变）。privateHome 可额外指定入口 SP 上方归本函数私有的影子/归位空间字节区间。</summary>
    public static int Run(MachineFunction function, (long Start, long End)? privateHome = null)
    {
        var statements = function.Blocks.SelectMany(b => b.Statements).ToArray();
        var aliases = new Dictionary<Variable, long>();
        long? Resolve(Expr e) => e switch
        {
            FrameAddress f => f.Offset,
            Use { Width: 64 } u when aliases.TryGetValue(u.Variable, out var o) => o,
            Binary { Op: BinOp.Add, Right: Const c } b when Resolve(b.Left) is { } o => o + c.Signed,
            Binary { Op: BinOp.Add, Left: Const c } b when Resolve(b.Right) is { } o => o + c.Signed,
            Binary { Op: BinOp.Sub, Right: Const c } b when Resolve(b.Left) is { } o => o - c.Signed,
            _ => null,
        };
        for (var changed = true; changed;)
        {
            changed = false;
            foreach (var define in statements.OfType<Define>())
                if (define.Target.Width == 64 && !aliases.ContainsKey(define.Target) && Resolve(define.Value) is { } offset) { aliases[define.Target] = offset; changed = true; }
        }

        var accesses = new List<Access>();
        var escapes = new List<long>();
        void Visit(Expr e, bool outgoing = false)
        {
            if (e is Load load && Resolve(load.Address) is { } loaded)
            {
                accesses.Add(new(loaded, load.Width, false, outgoing));
                return;
            }
            if (Resolve(e) is { } escaped) { escapes.Add(escaped); return; }
            foreach (var child in ExprMap.Children(e)) Visit(child, outgoing);
        }
        foreach (var statement in statements)
            switch (statement)
            {
                // 别名的定义本身不是逃逸；它的每个使用各自分类。
                case Define define when aliases.ContainsKey(define.Target): break;
                case Store store when Resolve(store.Target) is { } stored:
                    accesses.Add(new(stored, store.Value.Width, true));
                    Visit(store.Value);
                    break;
                case Phi phi:
                    foreach (var source in phi.Sources)
                        if (aliases.TryGetValue(source, out var merged)) escapes.Add(merged);
                    break;
                case Call call:
                    Visit(call.Target);
                    if (call.DelegateReceiver is { } receiver) Visit(receiver);
                    foreach (var argument in call.Arguments) Visit(argument, outgoing: true);
                    break;
                default:
                    foreach (var operand in ExprMap.Operands(statement)) Visit(operand);
                    break;
            }
        if (accesses.Count == 0) return 0;

        var promoted = new Dictionary<long, int>();
        var groups = new List<List<Access>>();
        foreach (var access in accesses.OrderBy(a => a.Offset))
        {
            if (groups.Count == 0 || access.Offset >= groups[^1].Max(a => a.Offset + Math.Max(1, a.Width / 8)))
                groups.Add([]);
            groups[^1].Add(access);
        }
        foreach (var group in groups)
        {
            var (offset, width) = (group[0].Offset, group[0].Width);
            if (group.Any(a => a.Offset != offset || a.Width != width) || width is not (8 or 16 or 32 or 64 or 128)) continue;
            var end = offset + width / 8;
            var inPrivateHome = privateHome is var (homeStart, homeEnd) && offset >= homeStart && end <= homeEnd;
            if (end > 0 && !inPrivateHome || escapes.Any(e => end > e)) continue;
            if (inPrivateHome && !AlwaysInitializedBeforeRead(function, offset, width, Resolve)) continue;
            if (!group.Any(a => a.IsStore) || !group.Any(a => a is { IsStore: false, Outgoing: false })) continue;
            promoted[offset] = width;
        }
        if (promoted.Count == 0) return 0;

        Storage Slot(long offset) => Storage.Slot(checked((int)offset), Math.Max(64, promoted[offset]));
        Expr? Promote(Expr e) => e is Load load && Resolve(load.Address) is { } o && promoted.ContainsKey(o) ? new Read(Slot(o), load.Width) : null;
        foreach (var block in function.Blocks)
            for (var i = 0; i < block.Statements.Count; i++)
            {
                var statement = block.Statements[i];
                if (statement is Store store && Resolve(store.Target) is { } o && promoted.ContainsKey(o))
                    block.Statements[i] = new Assign(store.Address, Slot(o), ExprMap.Map(store.Value, Promote));
                else if (ExprMap.Operands(statement).SelectMany(ExprMap.Walk).Any(e => e is Load l && Resolve(l.Address) is { } lo && promoted.ContainsKey(lo)))
                    block.Statements[i] = ExprMap.MapOperands(statement, e => ExprMap.Map(e, Promote));
            }
        return promoted.Count;
    }

    private static bool AlwaysInitializedBeforeRead(MachineFunction function, long offset, int width, Func<Expr, long?> resolve)
    {
        if (function.Blocks.Count == 0) return true;
        var end = offset + width / 8;
        bool ReadsSlot(Stmt statement) => ExprMap.Operands(statement).SelectMany(ExprMap.Walk)
            .Any(e => e is Load l && resolve(l.Address) is { } at && at < end && offset < at + Math.Max(1, l.Width / 8));
        var visited = new HashSet<Block>();
        var queue = new Queue<Block>();
        visited.Add(function.Blocks[0]);
        queue.Enqueue(function.Blocks[0]);
        while (queue.Count > 0)
        {
            var block = queue.Dequeue();
            var covered = false;
            foreach (var statement in block.Statements)
            {
                if (ReadsSlot(statement)) return false;
                if (statement is Store store && resolve(store.Target) == offset && store.Value.Width == width)
                {
                    covered = true;
                    break;
                }
            }
            if (covered) continue;
            foreach (var next in block.Successors)
                if (visited.Add(next)) queue.Enqueue(next);
        }
        return true;
    }
}
