using Cpp2CS.Ir;

namespace Cpp2CS.Machine.Flow;

using Storage = Cpp2CS.Ir.Storage;

/// <summary>
/// IL2CPP 把 finally 写成按引用捕获局部的 lambda（<c>il2cpp::utils::Finally([&amp;]{...})</c>）。clang 不内联时，闭包留在调用方的栈上，
/// 其中存着被捕获局部的地址，lambda 成为一个没有元数据的函数。这些局部因此看起来地址逃逸，方法里对它们的读写都无法恢复。
/// 这里在 SSA 之前把这种调用展开回调用方：机器语义不变，SP 相对的访问落到调用方的帧下方，闭包内容经帧转发回到被捕获的局部。
/// 被调函数里的调用抛出异常时，在它自己的 try 内进入它的落地块（finally 体里的 catch），其余进入调用点的落地块。
/// 展开器在异常离开被调函数时恢复 SP 和被调用者保存的寄存器，正常返回时被调函数自己恢复它们，
/// 所以调用方在任何出口看到的都是调用前的值：副本里写这些寄存器的地方改用专属的临时存储，调用方的寄存器不变。
/// codegen 头文件里的内联成员函数（Array::SetAt、ArrayElementTypeCheck）clang 不内联时同样成为没有元数据的函数，
/// 展开方式相同；展开之后与内联的形式一致，由 L2 按运行时操作恢复。
/// </summary>
internal sealed class ClosureInlining(CfgBuilder cfg, Func<ulong, bool> isClosure, Func<ulong, bool> isOutlined, Storage firstArgument, Storage stackPointer, Storage framePointer, IReadOnlySet<Storage> preserved, IExceptionContract exceptions, int returnAddressSize = 0)
{
    /// <summary>展开产生的块用这个标记位的合成地址，不与代码地址和路径复制的合成地址相交。</summary>
    private const ulong Synthetic = 1UL << 62;
    private const int MaxDepth = 3;
    private const int MaxBlocks = 4096;

    /// <summary>提升器只用低编号的临时存储，且只在单条指令内部使用。</summary>
    private const int FirstTemporary = 1024;

    private ulong next;
    private int temporaries = FirstTemporary;

    public void Run(MachineFunction function)
    {
        var depth = new Dictionary<Block, int>();
        var ancestors = new Dictionary<Block, (Block? Parent, ulong Function)>();
        var added = 0;
        var changed = false;
        var work = new Stack<Block>(function.Blocks);
        bool InAncestors(Block block, ulong target)
        {
            if (target == function.Entry) return true;
            for (var current = block; ancestors.TryGetValue(current, out var entry); current = entry.Parent!)
            {
                if (entry.Function == target) return true;
                if (entry.Parent is null) break;
            }
            return false;
        }
        while (work.TryPop(out var block))
        {
            var level = depth.GetValueOrDefault(block);
            if (level >= MaxDepth || added >= MaxBlocks) continue;
            bool Candidate(Stmt statement) => statement is Call { Kind: CallKind.Direct or CallKind.Tail, DoesNotReturn: false, Target: Const target }
                && !InAncestors(block, target.Value) && (isOutlined(target.Value) || isClosure(target.Value));
            var index = block.Statements.FindIndex(Candidate);
            while (index >= 0 && !isOutlined(((Const)((Call)block.Statements[index]).Target).Value) && !StackAddressInFirstArgument(function, block, index))
                index = block.Statements.FindIndex(index + 1, Candidate);
            if (index < 0) continue;
            var call = (Call)block.Statements[index];
            var calleeAddress = ((Const)call.Target).Value;
            var callee = cfg.Build(calleeAddress);
            if (callee.Problems.Count > 0) continue;
            var (blocks, continuation) = Inline(block, index, callee);
            added += blocks.Count;
            changed = true;
            function.Blocks.AddRange(blocks);
            if (continuation is not null)
            {
                function.Blocks.Add(continuation);
                depth[continuation] = level;
                if (ancestors.TryGetValue(block, out var parentEntry)) ancestors[continuation] = parentEntry;
                work.Push(continuation);
            }
            foreach (var clone in blocks)
            {
                depth[clone] = level + 1;
                ancestors[clone] = (block, calleeAddress);
                work.Push(clone);
            }
        }
        if (changed) function.Renumber();
    }

    /// <summary>调用时第一个实参是栈地址：调用之前最近一次写入它的是 SP 或帧指针加常量（可经同块的另一个寄存器）。沿唯一前驱回溯，遇到调用为止。</summary>
    private bool StackAddressInFirstArgument(MachineFunction function, Block block, int call)
    {
        var at = block;
        var end = call;
        for (var steps = 0; steps < 4; steps++)
        {
            for (var i = end - 1; i >= 0; i--)
            {
                if (at.Statements[i] is Call) return false;
                if (at.Statements[i] is Assign assign && assign.Target == firstArgument) return IsStackAddress(function, assign.Value, at, i);
            }
            if (at.Predecessors is not [var predecessor]) return false;
            at = predecessor;
            end = at.Statements.Count;
        }
        return false;
    }

    private bool IsStackAddress(MachineFunction function, Expr value, Block block, int before, int depth = 0) => depth <= 16 && value switch
    {
        FrameAddress => true,
        Read { Storage: var storage } when storage == stackPointer || storage == framePointer => true,
        Read { Storage: var storage } => Definition(storage, block, before, IsSingleWriteRenamedTemp(function, storage)) is var (source, defBlock, at)
            && IsStackAddress(function, source, defBlock, at, depth + 1),
        Binary { Op: BinOp.Add or BinOp.Sub, Right: Const } binary => IsStackAddress(function, binary.Left, block, before, depth + 1),
        _ => false,
    };

    private static bool IsSingleWriteRenamedTemp(MachineFunction function, Storage storage)
    {
        if (storage.Bank != Bank.Temp || storage.Index < FirstTemporary) return false;
        var writes = 0;
        foreach (var block in function.Blocks)
            foreach (var statement in block.Statements)
            {
                if (statement is Assign assign && assign.Target == storage && ++writes > 1) return false;
                if (statement is Call call && call.Results.Contains(storage)) return false;
            }
        return writes == 1;
    }

    /// <summary>同块内 before 之前对存储的最近一次写入；仅展开重命名产生的只写一次临时变量可越过调用并在前驱块中查找。</summary>
    private static (Expr Value, Block Block, int Index)? Definition(Storage storage, Block block, int before, bool canCrossCalls)
    {
        for (var i = before - 1; i >= 0; i--)
        {
            if (!canCrossCalls && block.Statements[i] is Call) return null;
            if (block.Statements[i] is Assign assign && assign.Target == storage) return (assign.Value, block, i);
        }
        if (!canCrossCalls) return null;
        var visited = new HashSet<Block> { block };
        var pending = new Stack<Block>(block.Predecessors);
        while (pending.TryPop(out var current))
        {
            if (!visited.Add(current)) continue;
            for (var i = current.Statements.Count - 1; i >= 0; i--)
                if (current.Statements[i] is Assign assign && assign.Target == storage)
                    return (assign.Value, current, i);
            foreach (var predecessor in current.Predecessors)
                pending.Push(predecessor);
        }
        return null;
    }

    /// <summary>把 block 中 index 处的调用换成 callee 的一份副本。返回新块与调用之后的续接块（尾调用时无续接块）。</summary>
    private (List<Block> Blocks, Block? Continuation) Inline(Block block, int index, MachineFunction callee)
    {
        var call = (Call)block.Statements[index];
        var isTail = call.Kind == CallKind.Tail;
        var handler = block.Handler;
        var continuation = isTail ? null : Fresh(block.End);
        if (continuation is not null) continuation.Statements = [.. block.Statements.Skip(index + 1)];

        // 调用之后的语句和原有的正常后继归续接块；异常边属于这次调用，由副本里的调用继承。
        var normal = block.NormalSuccessors.ToArray();
        if (handler is not null) MachineFunction.RemoveEdgeAt(block, block.Successors.Count - 1);
        if (continuation is not null)
            foreach (var successor in normal)
            {
                successor.Predecessors[successor.Predecessors.IndexOf(block)] = continuation;
                continuation.Successors.Add(successor);
            }
        block.Successors.Clear();
        block.Statements.RemoveRange(index, block.Statements.Count - index);

        // 副本写的 SP 和被调用者保存寄存器换成专属存储，入口时取调用方的值。
        // 返回地址在栈上时，进入非尾调用被调前硬件 call 会压栈 returnAddressSize 字节，
        // 若被调读取或改写了 SP，入口临时 SP 须扣减该偏移以对齐被调视角下的实参槽与影子空间；
        // 尾调用时调用方已弹回自身帧，SP 本身即指向返回地址，无需扣减。
        var adjustCallSp = !isTail && returnAddressSize != 0;
        var readsStack = adjustCallSp && callee.Blocks.SelectMany(b => b.Statements)
            .SelectMany(ExprMap.Operands).SelectMany(ExprMap.Walk).OfType<Read>().Any(r => r.Storage == stackPointer);
        var renamed = callee.Blocks.SelectMany(b => b.Statements).OfType<Assign>().Select(a => a.Target).Where(t => t == stackPointer || preserved.Contains(t))
            .Concat(readsStack ? [stackPointer] : Array.Empty<Storage>())
            .Distinct().ToDictionary(t => t, _ => Storage.Temp(temporaries++));
        foreach (var (register, temporary) in renamed)
        {
            Expr initial = register == stackPointer && call.StackPointer is { } callSp
                ? callSp
                : new Read(register, register.Width);
            if (register == stackPointer && adjustCallSp)
                initial = Fold.Binary(BinOp.Sub, initial, Expr.C((ulong)returnAddressSize, register.Width), register.Width);
            block.Statements.Add(new Assign(call.Address, temporary, initial));
        }
        var movesStack = renamed.TryGetValue(stackPointer, out var stack);
        Stmt Rename(Stmt statement)
        {
            var mapped = renamed.Count == 0 ? statement : ExprMap.MapOperands(statement, e => ExprMap.Map(e, v => v is Read read && renamed.TryGetValue(read.Storage, out var temporary) ? new Read(temporary, read.Width) : null));
            return mapped is Assign assign && renamed.TryGetValue(assign.Target, out var target) ? assign with { Target = target } : mapped with { };
        }
        Call Copied(Call original)
        {
            var copy = ((Call)Rename(original)).Duplicate();
            return movesStack ? copy with { StackPointer = new Read(stack, stack.Width) } : copy;
        }
        Call CopiedTail(Call original)
        {
            if (isTail) return Copied(original);
            var copy = Copied(original) with { Kind = original.Kind == CallKind.Tail ? CallKind.Direct : CallKind.Indirect };
            if (movesStack && returnAddressSize != 0)
                copy = copy with { StackPointer = Fold.Binary(BinOp.Add, new Read(stack, stack.Width), Expr.C((ulong)returnAddressSize, stack.Width), stack.Width) };
            return copy;
        }
        var clones = callee.Blocks.ToDictionary(b => b, b =>
        {
            var clone = Fresh(b.End);
            clone.IsLandingPad = b.IsLandingPad;
            return clone;
        });
        var starts = callee.Blocks.ToDictionary(b => b.Start, b => clones[b].Start);
        var created = new List<Block>();
        foreach (var original in callee.Blocks)
        {
            var current = clones[original];
            created.Add(current);
            var thrown = original.Handler is { } own ? clones[own] : handler;
            var statements = original.Statements.ToList();
            for (var i = 0; i < statements.Count; i++)
            {
                switch (statements[i])
                {
                    // selector 的取值由 LSDA 决定，副本的落地块不在调用方的异常表里：这里按被调函数的表定下。
                    case Assign { Value: Intrinsic { Name: "eh_selector" } } selector:
                        var filter = exceptions.SelectorFilterAt(callee.Range, original.Start);
                        current.Statements.Add(Rename(selector with { Value = Expr.C(unchecked((ulong)filter), selector.Value.Width) }));
                        break;
                    case Return ret:
                        if (continuation is null) current.Statements.Add(Rename(ret));
                        else Link(current, continuation);
                        break;
                    case Call { Kind: CallKind.Tail or CallKind.TailIndirect } tail:
                        // 非尾调用内联时，被调的尾调用返回到续接点；尾调用内联时保持尾调用语义。
                        if (continuation is null)
                            current = Terminal(current, CopiedTail(tail), thrown);
                        else
                        {
                            current = Called(current, CopiedTail(tail), thrown, created);
                            Link(current, continuation);
                        }
                        break;
                    case Call inner:
                        // 落地块只接在块末尾的调用上：调用点在 try 内时，副本里的每个调用各自结束一个块。
                        current = i == statements.Count - 1 && inner.DoesNotReturn
                            ? Terminal(current, Copied(inner), thrown)
                            : thrown is null ? Append(current, Copied(inner)) : Called(current, Copied(inner), thrown, created);
                        break;
                    case Jump jump:
                        current.Statements.Add(jump with { Target = starts[jump.Target] });
                        break;
                    case Branch branch:
                        current.Statements.Add((Branch)Rename(branch) with { Target = starts[branch.Target], Fallthrough = starts[branch.Fallthrough] });
                        break;
                    case IndirectJump table:
                        current.Statements.Add((IndirectJump)Rename(table) with { Targets = table.Targets.Select(t => starts[t]).ToArray() });
                        break;
                    default:
                        current.Statements.Add(Rename(statements[i]));
                        break;
                }
            }
            foreach (var successor in original.NormalSuccessors)
                Link(current, clones[successor]);
        }

        Link(block, clones[callee.EntryBlock]);
        return (created, continuation);
    }

    private static Block Append(Block block, Call call)
    {
        block.Statements.Add(call);
        return block;
    }

    private static Block Terminal(Block block, Call call, Block? handler)
    {
        block.Statements.Add(call);
        if (handler is not null) AttachHandler(block, handler);
        return block;
    }

    /// <summary>调用结束当前块，异常边接到调用点的落地块，返回接续的新块。</summary>
    private Block Called(Block block, Call call, Block? handler, List<Block> created)
    {
        block.Statements.Add(call);
        var following = Fresh(block.End);
        created.Add(following);
        Link(block, following);
        if (handler is not null) AttachHandler(block, handler);
        return following;
    }

    private static void AttachHandler(Block block, Block handler)
    {
        block.Handler = handler;
        Link(block, handler);
    }

    private static void Link(Block from, Block to)
    {
        from.Successors.Add(to);
        to.Predecessors.Add(from);
    }

    private Block Fresh(ulong end) => new(Synthetic | next++) { End = end };
}
