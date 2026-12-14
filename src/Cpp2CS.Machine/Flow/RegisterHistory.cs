using Cpp2CS.Ir;

namespace Cpp2CS.Machine.Flow;

using Storage = Cpp2CS.Ir.Storage;

/// <summary>实际到达此点的原生寄存器写入，包括 SSA 清理已归档的写入。在所有来路核对同一版本。</summary>
internal sealed class RegisterHistory(MachineFunction function, Func<Storage, bool> clobbered)
{
    private ILookup<(Block, Storage), Define>? archived;

    internal Variable? Before(Block head, int index, ulong address, Storage storage)
    {
        if (!function.ContainsBlock(head)) return null;
        // 首次看 head 的前缀；经回边再次到达 head 时，必须看完整块尾。
        var pending = new Stack<(Block Block, int End, ulong Boundary)>();
        pending.Push((head, index, address));
        var visitedExits = new HashSet<Block>();
        Variable? found = null;
        while (pending.TryPop(out var point))
        {
            var block = point.Block;
            var candidate = LastWrite(block, point.End, point.Boundary, storage);
            if (candidate is null && block == function.EntryBlock) candidate = new(storage, 0);
            if (candidate is not null)
            {
                if (candidate.Version < 0 || found is not null && found != candidate) return null;
                found = candidate;
                continue;
            }

            // 从异常边进入时不能使用抛出调用的正常返回值。落地块自己的定义仍可用。
            if (block.IsLandingPad) return null;
            var hasPredecessor = false;
            foreach (var parent in block.Predecessors)
            {
                if (parent.Handler == block) return null;
                hasPredecessor = true;
                if (visitedExits.Add(parent)) pending.Push((parent, parent.Statements.Count, ulong.MaxValue));
            }
            if (!hasPredecessor) return null;
        }
        return found;
    }

    private Variable? LastWrite(Block block, int end, ulong boundary, Storage storage)
    {
        archived ??= function.Dead.ToLookup(d => (d.Block, d.Define.Target.Storage), d => d.Define);
        Define? dead = null;
        var ambiguous = false;
        foreach (var write in archived[(block, storage)])
        {
            if (write.Address >= boundary) continue;
            if (dead is null || write.Address > dead.Address)
            {
                dead = write;
                ambiguous = false;
            }
            else if (write.Address == dead.Address && write.Target != dead.Target) ambiguous = true;
        }

        for (var i = end - 1; i >= 0; i--)
        {
            var statement = block.Statements[i];
            if (statement is Phi) continue; // φ 在块入口，活跃和归档的块内写入都优先于它。
            var value = statement.Definitions().FirstOrDefault(v => v.Storage == storage);
            // 检查通过的正常路径不会执行慢路径调用。其他调用的易失寄存器以及没有 SSA 结果的原生写入都截断来源。
            if (value is null && (statement.RegisterWrite == storage || statement is Call call && clobbered(storage)
                && call.Op?.Kind is not (OpKind.NullCheck or OpKind.BoundsCheck or OpKind.ThrowIf or OpKind.TypeCheck or OpKind.CheckType)))
                value = new(storage, -1);
            if (value is null) continue;
            if (dead is null || dead.Address < statement.Address) return value;
            // DCE 只归档原生地址，不记录同一条指令内的语句序号。
            if (dead.Address == statement.Address && dead.Target != value) ambiguous = true;
            break;
        }
        if (dead is not null) return ambiguous ? new(storage, -1) : dead.Target;
        return block.Statements.OfType<Phi>().FirstOrDefault(phi => phi.Target.Storage == storage)?.Target;
    }

}
