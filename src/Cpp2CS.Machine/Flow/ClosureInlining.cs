using System.Collections.Immutable;
using Cpp2CS.Ir;
using Cpp2CS.Machine.Lifting;

namespace Cpp2CS.Machine.Flow;

using Storage = Cpp2CS.Ir.Storage;

/// <summary>
/// 在寄存器 SSA 之前把没有登记托管入口、也不是已知辅助函数/导入的直接调用与尾调用目标克隆回调用方。
/// 克隆保留精确的机器语义：
/// 1. 栈指针：返回地址压栈的 ABI 在普通直接调用处显式下调一个指针宽度，使被调方的归位空间与栈实参偏移落到调用方帧的对应槽；
///    被调方内部的尾调用在转为普通调用时把栈指针补回一个指针宽度，与调用前栈顶一致；尾调用自身不压栈。
/// 2. 被调用者保存寄存器（含完整保留的整数与向量寄存器）以及链接寄存器：改用按原宽度的专属临时存储，调用方原寄存器在任意出口保持不变。
/// 3. 控制流：普通调用下被调方的返回与可返回尾调用接入续接块，不返回尾调用保持终结且不接续接块；
///    调用点为尾调用时保留被调方的返回与尾调用；调用点为不返回直接调用时仅在被调方无任何返回路径时展开。
/// 4. 递归与规模限制：按调用链祖先集合禁止直接或间接递归，限制嵌套深度与总新增块数。
/// </summary>
internal sealed class ClosureInlining(
    CfgBuilder cfg,
    Func<ulong, bool> canInline,
    CallingConvention convention,
    TargetDataLayout layout,
    IStackGuardContract stackGuard)
{
    private const int MaxDepth = 3;
    private const int MaxBlocks = 4096;

    /// <summary>提升器只用低编号的临时存储，且只在单条指令内部使用。</summary>
    private const int FirstTemporary = 1024;

    private Func<ulong> nextLabel = null!;
    private int temporaries = FirstTemporary;

    public void Run(MachineFunction function)
    {
        nextLabel = MachineFunction.SyntheticLabels(function.Blocks);
        var depth = new Dictionary<Block, int>();
        var ancestors = new Dictionary<Block, ImmutableHashSet<ulong>>();
        var rootAncestors = ImmutableHashSet.Create(function.Entry);
        var added = 0;
        var changed = false;
        var work = new Stack<Block>(function.Blocks);
        foreach (var b in function.Blocks) ancestors[b] = rootAncestors;

        while (work.TryPop(out var block))
        {
            var level = depth.GetValueOrDefault(block);
            if (level >= MaxDepth || added >= MaxBlocks) continue;
            var active = ancestors.GetValueOrDefault(block, rootAncestors);

            var inlined = false;
            for (var index = 0; index < block.Statements.Count; index++)
            {
                if (block.Statements[index] is not Call { Target: Const target } call) continue;
                if (active.Contains(target.Value)) continue;

                var isDirect = call.Kind == CallKind.Direct;
                var isTail = call.Kind == CallKind.Tail;
                if (!isDirect && !isTail) continue;
                if (isTail && (index != block.Statements.Count - 1 || block.NormalSuccessorCount != 0 || block.Handler is not null)) continue;
                if (isDirect && call.DoesNotReturn && (index != block.Statements.Count - 1 || block.NormalSuccessorCount != 0)) continue;
                if (!canInline(target.Value)) continue;

                var callee = cfg.Build(target.Value);
                FunctionLifter.EliminateConstantStackProbes(callee, stackGuard, convention.StackPointer);
                MergeIdenticalTailIndirectSuffixes(callee);
                if (callee.Problems.Count > 0) continue;
                if (isDirect && call.DoesNotReturn && !CalleeNeverReturns(callee)) continue;

                var (blocks, continuation) = Inline(block, index, callee);
                added += blocks.Count;
                changed = true;
                var nextAncestors = active.Add(target.Value);
                function.Blocks.AddRange(blocks);
                if (continuation is not null)
                {
                    function.Blocks.Add(continuation);
                    depth[continuation] = level;
                    ancestors[continuation] = active;
                    work.Push(continuation);
                }
                foreach (var clone in blocks)
                {
                    depth[clone] = level + 1;
                    ancestors[clone] = nextAncestors;
                    work.Push(clone);
                }
                inlined = true;
                break;
            }
            if (inlined) continue;
        }
        if (changed) function.Renumber();
    }

    private bool CalleeNeverReturns(MachineFunction callee)
    {
        foreach (var block in callee.Blocks)
            foreach (var stmt in block.Statements)
            {
                if (stmt is Return) return false;
                if (stmt is Call { Kind: CallKind.Tail or CallKind.TailIndirect } tail && !IsNoReturnCall(tail)) return false;
            }
        return true;
    }

    private bool IsNoReturnCall(Call call) =>
        call is { Kind: CallKind.Direct or CallKind.Tail, Target: Const target } && cfg.NoReturn.IsNoReturn(target.Value)
        || call is { Kind: CallKind.Indirect or CallKind.TailIndirect, Target: Load { Address: Const slot } } && cfg.NoReturn.IsNoReturnImportSlot(slot.Value);

    /// <summary>把 block 中 index 处的调用换成 callee 的一份副本。返回新块与可选的续接块。</summary>
    private (List<Block> Blocks, Block? Continuation) Inline(Block block, int index, MachineFunction callee)
    {
        var call = (Call)block.Statements[index];
        var callerIsTail = call.Kind == CallKind.Tail;
        var hasContinuation = call.Kind == CallKind.Direct && !call.DoesNotReturn;
        var handler = block.Handler;
        Block? continuation = null;

        if (handler is not null) MachineFunction.RemoveEdgeAt(block, block.Successors.Count - 1);
        if (hasContinuation)
        {
            continuation = Fresh(block.End);
            continuation.Statements = [.. block.Statements.Skip(index + 1)];

            // 调用之后的语句和原有的正常后继归续接块；异常边属于这次调用，由副本里的调用继承。
            var normal = block.NormalSuccessors.ToArray();
            foreach (var successor in normal)
            {
                successor.Predecessors[successor.Predecessors.IndexOf(block)] = continuation;
                continuation.Successors.Add(successor);
            }
        }
        block.Successors.Clear();
        block.Statements.RemoveRange(index, block.Statements.Count - index);

        // 收集副本写入（及读取链接寄存器）的存储单元，按实际位宽分配专属临时存储。
        var sp = convention.StackPointer;
        var pushesReturnAddress = convention.ReturnAddressOnStack && call.Kind == CallKind.Direct;
        var written = new HashSet<Storage>();
        var touchesLink = false;
        var returnLink = convention.ReturnLink;
        foreach (var b in callee.Blocks)
            foreach (var s in b.Statements)
            {
                if (s.RegisterWrite is { } w)
                {
                    written.Add(w);
                    if (returnLink is { } rl && w == rl) touchesLink = true;
                }
                if (returnLink is { } link && !touchesLink
                    && ExprMap.Operands(s).SelectMany(ExprMap.Walk).Any(e => e is Read r && r.Storage == link))
                    touchesLink = true;
            }

        var renamed = new Dictionary<Storage, Storage>();
        var movesStack = pushesReturnAddress || call.StackPointer is not null || written.Contains(sp);
        Storage stack = default;
        if (movesStack)
        {
            stack = new Storage(Bank.Temp, temporaries++, sp.Width);
            renamed[sp] = stack;
            var callerSp = call.StackPointer ?? new Read(sp, sp.Width);
            Expr initialSp = pushesReturnAddress
                ? new Binary(BinOp.Sub, callerSp, Expr.C((ulong)layout.PointerSize, sp.Width), sp.Width)
                : callerSp;
            block.Statements.Add(new Assign(call.Address, stack, initialSp));
        }
        foreach (var register in written)
        {
            if (register == sp) continue;
            if (!convention.PreservedIntegers.Contains(register) && !convention.PreservedVectors.Contains(register)) continue;
            var temporary = new Storage(Bank.Temp, temporaries++, register.Width);
            renamed[register] = temporary;
            block.Statements.Add(new Assign(call.Address, temporary, new Read(register, register.Width)));
        }
        if (returnLink is { } linkReg && touchesLink)
        {
            var linkTemp = new Storage(Bank.Temp, temporaries++, linkReg.Width);
            renamed[linkReg] = linkTemp;
            Expr initialLink = call.Kind == CallKind.Direct
                ? Expr.C(call.Address, linkReg.Width)
                : new Read(linkReg, linkReg.Width);
            block.Statements.Add(new Assign(call.Address, linkTemp, initialLink));
        }

        Stmt Rename(Stmt statement)
        {
            var mapped = renamed.Count == 0
                ? statement
                : ExprMap.MapOperands(statement, e => ExprMap.Map(e, v => v is Read read && renamed.TryGetValue(read.Storage, out var temporary) ? new Read(temporary, read.Width) : null));
            if (mapped.RegisterWrite is not { } result || !renamed.TryGetValue(result, out var target)) return mapped with { };
            return mapped switch
            {
                Assign assign => assign with { Target = target },
                OrderedAccess access => access with { Result = target },
                _ => mapped with { },
            };
        }
        var callerExceptionSite = call.NativeExceptionSite ?? call.Address;
        Call Copied(Call original, bool inheritExceptionSite)
        {
            var copy = ((Call)Rename(original)).Duplicate();
            if (inheritExceptionSite) copy = copy with { NativeExceptionSite = callerExceptionSite };
            return movesStack ? copy with { StackPointer = new Read(stack, stack.Width) } : copy;
        }
        Call CopiedConvertedTail(Block targetBlock, Call tail, bool inheritExceptionSite)
        {
            var copy = ((Call)Rename(tail)).Duplicate() with
            {
                Kind = tail.Kind == CallKind.Tail ? CallKind.Direct : CallKind.Indirect,
            };
            if (inheritExceptionSite) copy = copy with { NativeExceptionSite = callerExceptionSite };
            if (!movesStack) return copy;
            if (!pushesReturnAddress) return copy with { StackPointer = new Read(stack, stack.Width) };
            // 返回地址在栈上的 ABI：被调方尾跳时栈顶停在压入返回地址处，转为普通调用时补回调用前栈顶。
            var preCallSp = new Storage(Bank.Temp, temporaries++, sp.Width);
            targetBlock.Statements.Add(new Assign(tail.Address, preCallSp,
                new Binary(BinOp.Add, new Read(stack, stack.Width), Expr.C((ulong)layout.PointerSize, sp.Width), sp.Width)));
            return copy with { StackPointer = new Read(preCallSp, preCallSp.Width) };
        }

        var clones = callee.Blocks.ToDictionary(b => b, b =>
        {
            var clone = Fresh(b.End);
            clone.IsLandingPad = b.IsLandingPad;
            return clone;
        });
        // 入口处于环上时，CfgBuilder 会插入与循环头同 Start 的空前置块；后遍历覆盖确保跳转指向循环头，入口边进入前置块。
        var starts = new Dictionary<ulong, ulong>(callee.Blocks.Count);
        foreach (var b in callee.Blocks) starts[b.Start] = clones[b].Start;

        var created = new List<Block>();
        foreach (var original in callee.Blocks)
        {
            var current = clones[original];
            created.Add(current);
            var inheritExceptionSite = original.Handler is null;
            var thrown = original.Handler is { } own ? clones[own] : handler;
            var statements = original.Statements.ToList();
            for (var i = 0; i < statements.Count; i++)
            {
                switch (statements[i])
                {
                    // selector 的取值由 LSDA 决定，副本的落地块不在调用方的异常表里：这里按被调函数的表定下。
                    case Assign { Value: Intrinsic { Name: "eh_selector" } } selector
                        when callee.Range.ExceptionSelectorAt(selector.Address) is { } filter:
                        current.Statements.Add(Rename(selector with { Value = Expr.C(unchecked((ulong)filter), selector.Value.Width) }));
                        break;
                    case Return:
                        if (callerIsTail) current.Statements.Add(Rename(statements[i]));
                        else Link(current, continuation!);
                        break;
                    case Call { Kind: CallKind.Tail or CallKind.TailIndirect } tail:
                        if (callerIsTail)
                        {
                            current.Statements.Add(Copied(tail, inheritExceptionSite));
                        }
                        else if (IsNoReturnCall(tail) || continuation is null)
                        {
                            var converted = CopiedConvertedTail(current, tail, inheritExceptionSite) with { DoesNotReturn = true };
                            current = Terminal(current, converted, thrown);
                        }
                        else
                        {
                            var converted = CopiedConvertedTail(current, tail, inheritExceptionSite);
                            current = thrown is null
                                ? Append(current, converted)
                                : Called(current, converted, thrown, created);
                            Link(current, continuation);
                        }
                        break;
                    case Call inner:
                        // 落地块只接在块末尾的调用上：调用点在 try 内时，副本里的每个调用各自结束一个块。
                        current = i == statements.Count - 1 && inner.DoesNotReturn
                            ? Terminal(current, Copied(inner, inheritExceptionSite), thrown)
                            : thrown is null ? Append(current, Copied(inner, inheritExceptionSite)) : Called(current, Copied(inner, inheritExceptionSite), thrown, created);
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

    private Block Fresh(ulong end) => new(nextLabel()) { End = end };

    /// <summary>
    /// 合并同一被调函数里以完全相同语句后缀结束、且以间接尾调用终结的无后继块。
    /// 该变换在寄存器 SSA 之前执行，仅做 (P; S) | (Q; S) -> (P | Q); S 的语义等价后缀提取，
    /// 把编译器尾复制的同一间接尾调用及其紧邻载入/尾声归并到单一合流块。
    /// </summary>
    private static void MergeIdenticalTailIndirectSuffixes(MachineFunction callee)
    {
        if (callee.Blocks.Count < 3) return;
        var allocLabel = MachineFunction.SyntheticLabels(callee.Blocks);
        var changed = false;

        while (true)
        {
            Block? first = null;
            Block? second = null;
            var bestSuffix = 0;

            for (var i = 0; i < callee.Blocks.Count; i++)
            {
                var a = callee.Blocks[i];
                if (!IsTailIndirectExitBlock(callee, a)) continue;
                for (var j = i + 1; j < callee.Blocks.Count; j++)
                {
                    var b = callee.Blocks[j];
                    if (!IsTailIndirectExitBlock(callee, b)) continue;
                    var len = CommonTailSuffixLength(a.Statements, b.Statements);
                    if (len > bestSuffix && len < a.Statements.Count && len < b.Statements.Count)
                    {
                        first = a;
                        second = b;
                        bestSuffix = len;
                    }
                }
            }

            if (first is null || second is null || bestSuffix <= 1) break;

            var aStart = first.Statements.Count - bestSuffix;
            var bStart = second.Statements.Count - bestSuffix;
            var suffix = first.Statements.Skip(aStart).ToList();
            var merge = new Block(allocLabel()) { End = first.End };
            merge.Statements.AddRange(suffix);

            var aJumpAddr = first.Statements[aStart].Address;
            var bJumpAddr = second.Statements[bStart].Address;
            first.Statements.RemoveRange(aStart, bestSuffix);
            second.Statements.RemoveRange(bStart, bestSuffix);
            first.Statements.Add(new Jump(aJumpAddr, merge.Start));
            second.Statements.Add(new Jump(bJumpAddr, merge.Start));
            Link(first, merge);
            Link(second, merge);
            callee.Blocks.Add(merge);
            changed = true;
        }

        if (changed) callee.Renumber();
    }

    private static bool IsTailIndirectExitBlock(MachineFunction callee, Block block) =>
        !ReferenceEquals(block, callee.EntryBlock)
        && block.Handler is null
        && !block.IsLandingPad
        && block.Successors.Count == 0
        && block.Statements.Count > 1
        && block.Statements[^1] is Call { Kind: CallKind.TailIndirect };

    private static int CommonTailSuffixLength(IReadOnlyList<Stmt> a, IReadOnlyList<Stmt> b)
    {
        var max = Math.Min(a.Count, b.Count);
        var count = 0;
        while (count < max)
        {
            var sa = a[a.Count - 1 - count];
            var sb = b[b.Count - 1 - count];
            if (count > 0 && sa is Call or Jump or Branch or IndirectJump or Return)
                break;
            if (!SamePreSsaStmt(sa, sb))
                break;
            count++;
        }
        return count;
    }

    private static bool SamePreSsaStmt(Stmt a, Stmt b) => (a, b) switch
    {
        (Assign x, Assign y) => x.Target == y.Target && x.Value == y.Value,
        (Store x, Store y) => x.Target == y.Target && x.Value == y.Value,
        (Nop, Nop) => true,
        (Call x, Call y) => x.Kind == y.Kind
            && x.Target == y.Target
            && x.DoesNotReturn == y.DoesNotReturn
            && Equals(x.Op, y.Op)
            && Equals(x.Resolved, y.Resolved)
            && Equals(x.DelegateReceiver, y.DelegateReceiver)
            && Equals(x.StackPointer, y.StackPointer)
            && x.Arguments.AsSpan().SequenceEqual(y.Arguments)
            && x.Sources.AsSpan().SequenceEqual(y.Sources)
            && x.Results.AsSpan().SequenceEqual(y.Results),
        _ => false,
    };
}
