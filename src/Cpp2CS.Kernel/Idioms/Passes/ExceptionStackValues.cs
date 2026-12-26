using Cpp2CS.Machine.Flow;
using Cpp2CS.Machine.Ssa;
using Cpp2CS.Machine.Storage;
using Cpp2CS.Ir;
using Cpp2CS.Recovery.Calls;
using Cpp2CS.Recovery.Memory;
using Convert = Cpp2CS.Ir.Convert;

namespace Cpp2CS.Idioms;

/// <summary>异常暂存栈的 push 后立即 peek：下标相同的栈数组写入与读取之间没有其他写入时，读取即写入的 SSA 值。</summary>
internal static class ExceptionStackValues
{
    /// <summary>栈数组的字节偏移对应的下标，元素大小为 8。不是这种形式时为 null。</summary>
    private static Expr? Element(Expr offset) => offset is Binary { Op: BinOp.Shl, Left: var index, Right: Const { Value: 3 } } ? index : null;

    /// <summary>
    /// 栈深是常量的路径：下标在帧提升之后才折叠成常量，读写都落在当时按整段登记、没有提升的固定帧槽上，留着就没有托管表达。
    /// 这时按帧模型再转发一次。没有这样的写入时不做；残留的读写碰到已提升的单元时也不做：
    /// 那个单元的写入已经变成 SSA 值，帧模型看不见，会转发到过期的写入。
    /// </summary>
    public static bool FixedSlots(MachineFunction function, MemoryLayout layout, IFrameCallEffects effects, (long Start, long End)? privateHome,
        Func<long, (LocalSpace Space, long Offset)>? resolve = null)
    {
        var statements = function.Blocks.SelectMany(b => b.Statements).ToArray();
        (LocalSpace Space, long Offset) At(long offset) => resolve?.Invoke(offset) ?? (LocalSpace.Frame, offset);
        bool Promoted(long offset, int bytes) => At(offset) is var (space, start)
            && layout.Cells.Any(c => c.Promoted && c.Space == space && c.Start < start + bytes && start < c.Start + c.Size);
        if (!statements.Any(s => s is Store { Target: FrameAddress target } store
            && At(target.Offset) is var (space, start) && layout.Find(space, start, store.Value.Width / 8) is not { Promoted: true })) return false;
        if (statements.OfType<Store>().Any(s => s.Target is FrameAddress target && Promoted(target.Offset, s.Value.Width / 8))
            || statements.SelectMany(ExprMap.Operands).SelectMany(ExprMap.Walk).Any(e => e is Load { Address: FrameAddress from } load && Promoted(from.Offset, load.Width / 8))) return false;
        return FrameForwarding.Run(function, effects, privateHome);
    }

    /// <summary>
    /// 活动异常栈的 top()：data[size - 1] 的下标是常量的 φ，读取按入边分别取到达的写入，换成值的 φ。
    /// 下标为负的入边上栈是空的，读到的是未定义内容，这条入边上取 0。
    /// </summary>
    public static bool SelectedSlots(MachineFunction function, IFrameCallEffects effects, Func<Variable> fresh)
    {
        var definitions = function.Blocks.SelectMany(b => b.Statements).OfType<Define>().ToDictionary(d => d.Target);
        ulong? Constant(Variable? variable) => variable is not null && definitions.TryGetValue(variable, out var d) && d.Value is Const c ? c.Value : null;
        FrameModel? model = null;
        var changed = false;
        HashSet<Block>? normal = null;
        foreach (var block in function.Blocks)
        {
            var phis = block.Statements.OfType<Phi>().ToDictionary(p => p.Target);
            for (var i = 0; i < block.Statements.Count; i++)
            {
                if (block.Statements[i] is not Define { Value: Load { Width: 64, Address: var address } } load
                    || Scaled(address, definitions) is not var (buffer, index) || !phis.TryGetValue(index, out var phi)
                    || phi.Sources.Any(source => Constant(source) is null)) continue;
                // 从块首到读取之间不能有改变内存的语句。
                if (block.Statements.Take(i).Any(s => s is Store or Call)) continue;
                model ??= new FrameModel(function, effects);
                var sources = new Variable?[phi.Sources.Length];
                var known = true;
                for (var k = 0; k < sources.Length && known; k++)
                {
                    var slot = unchecked((long)Constant(phi.Sources[k])!.Value);
                    if (slot < 0)
                    {
                        // 只有异常栈的下标可以为负（空栈）：它的内容只在 catch 路径上写入。
                        normal ??= NormalPaths(function);
                        known = !function.Blocks.Where(normal.Contains).SelectMany(b => b.Statements).OfType<Store>()
                            .Any(s => s.Value is not Const && (s.Target is FrameAddress at ? at.Offset == buffer : Scaled(s.Target, definitions)?.Buffer == buffer));
                        continue;
                    }
                    var predecessor = block.Predecessors[k];
                    var reach = model.Reach(predecessor, predecessor.Statements.Count, buffer + slot * 8, 8);
                    known = reach.Complete && reach.Stores is [{ Value: Use { Width: 64 } use }] && Available(use.Variable, predecessor);
                    if (known) sources[k] = ((Use)reach.Stores[0].Value).Variable;
                }
                if (!known || sources.All(s => s is null)) continue;
                for (var k = 0; k < sources.Length; k++)
                {
                    if (sources[k] is not null) continue;
                    var predecessor = block.Predecessors[k];
                    var undefined = fresh();
                    var at = predecessor.Statements.LastOrDefault() is Jump or Branch ? predecessor.Statements.Count - 1 : predecessor.Statements.Count;
                    predecessor.Statements.Insert(at, new Define(load.Address, undefined, Expr.C(0, 64)));
                    sources[k] = undefined;
                }
                var selected = fresh();
                block.Statements[i] = load with { Value = new Use(selected, 64) };
                block.Statements.Insert(block.Statements.TakeWhile(s => s is Phi).Count(), new Phi(load.Address, selected, sources!));
                changed = true;
                model = null;
                i++;
            }
        }
        return changed;

        bool Available(Variable variable, Block at)
        {
            var dominators = Dominators.Compute(function);
            var home = function.Blocks.FirstOrDefault(b => b.Statements.Any(s => s is Define d && d.Target == variable || s is Phi p && p.Target == variable || s is Call c && c.Defines.Contains(variable)));
            return home is not null && dominators.Dominates(home.Index, at.Index);
        }
    }

    /// <summary>frame + 常量 + 下标 × 8。常量加在哪一层都一样：寻址方式可以把数组的偏移写成位移，基址落在别的地方。</summary>
    private static (long Root, Expr Index)? Indexed(Expr address) =>
        Origin(address) is var (root, others) && others is [var offset] && Element(offset) is { } index ? (root, index) : null;

    /// <summary>唯一的帧地址与各常量之和，以及其余的加数。没有帧地址或有几个时为 null。</summary>
    private static (long Root, Expr[] Others)? Origin(Expr address)
    {
        var terms = TermsPass.Terms(address);
        return terms.OfType<FrameAddress>().ToArray() is [var root]
            ? (root.Offset + terms.OfType<Const>().Aggregate(0L, (sum, c) => sum + c.Signed), [.. terms.Where(t => t is not (Const or FrameAddress))]) : null;
    }

    /// <summary>frame + 下标 × 8，展开所有定义。</summary>
    private static (long Buffer, Variable Index)? Scaled(Expr address, IReadOnlyDictionary<Variable, Define> definitions)
    {
        Expr Expand(Expr e) => e is Use use && definitions.TryGetValue(use.Variable, out var d) ? Expand(d.Value) : e;
        if (Expand(address) is not Binary { Op: BinOp.Add, Left: var left, Right: var right }) return null;
        return Expand(left) is FrameAddress frame && Element(Expand(right)) is Use index ? (frame.Offset, index.Variable) : null;
    }

    /// <param name="layout">内存提升之后运行时的单元划分：长度槽通常已经提升成 SSA 值，数组的边界要从这里看。</param>
    public static bool Run(MachineFunction function, MemoryLayout? layout = null)
    {
        var definitions = function.Blocks.SelectMany(b => b.Statements).OfType<Define>().ToDictionary(d => d.Target);
        // 读取保留为各自的 SSA 变量：同一位置的两次读取不一定相等。
        Expr Expand(Expr expression) => ExprMap.Map(expression, e => e is Use use && definitions.TryGetValue(use.Variable, out var d)
            && !ExprMap.Walk(d.Value).Any(part => part is Load) ? Expand(d.Value) : null);
        static Expr Strip(Expr value) => value is Convert c ? Strip(c.Operand) : value;
        Expr Index(Expr value)
        {
            value = Strip(value);
            if (value is Binary { Op: BinOp.Sub, Right: Const after } sub
                && Strip(sub.Left) is Binary { Op: BinOp.Add, Right: Const before } add && before.Value == after.Value) return Index(add.Left);
            // 长度字段放在栈槽时每次使用都重新读取：同一个槽的读取是同一个下标，前提是两次读取之间没有写它（见下面的回溯）。
            return value is Use use && definitions.TryGetValue(use.Variable, out var read) && Strip(read.Value) is Load { Address: FrameAddress } field ? field : value;
        }
        (long Buffer, Expr Index)? Slot(Expr address) => Indexed(Expand(address)) is var (root, index) ? (root, Index(index)) : null;
        // 基址只能作为下标读写的基址出现。
        bool Exposed(Expr expression, long buffer)
        {
            if (expression is Load read && Slot(read.Address) is { } slot && slot.Buffer == buffer) return false;
            return expression is FrameAddress frame ? frame.Offset == buffer : ExprMap.Children(expression).Any(e => Exposed(e, buffer));
        }
        // 固定偏移的写入（长度已知时折叠的 push）也只是写入，不暴露基址。
        bool Private(long buffer) => !function.Blocks.SelectMany(b => b.Statements).Any(s => s is Store store && (Slot(store.Target) is { } slot && slot.Buffer == buffer || store.Target is FrameAddress)
            ? Exposed(store.Value, buffer) : ExprMap.Operands(s).Any(e => Exposed(e, buffer)));
        var changed = false;
        var buffers = new HashSet<long>();
        HashSet<long>? lengths = null;
        foreach (var block in function.Blocks)
            for (var i = 0; i < block.Statements.Count; i++)
            {
                var statement = block.Statements[i];
                foreach (var load in ExprMap.Operands(statement).SelectMany(ExprMap.Walk).OfType<Load>().ToArray())
                {
                    if (load.Width != 64 || Slot(load.Address) is not { } slot || !Private(slot.Buffer)) continue;
                    var current = block;
                    var at = i - 1;
                    Store? push = null;
                    var seen = new HashSet<Block>();
                    var steps = 0;
                    var stale = false;
                    lengths ??= Lengths(function, Slot);
                    // 写入可能改到这个数组：数组之内或之上的固定偏移（长度槽除外），或带其他下标的帧地址。
                    bool MayWrite(Store store) => store.Target is FrameAddress fixedAt
                        ? fixedAt.Offset + store.Value.Width / 8 > slot.Buffer && !lengths.Contains(fixedAt.Offset)
                        : ExprMap.Walk(Expand(store.Target)).Any(e => e is FrameAddress);
                    while (push is null && !stale && steps < 32 && seen.Add(current))
                    {
                        for (; at >= 0 && push is null && !stale; at--, steps++)
                        {
                            if (current.Statements[at] is not Store store) continue;
                            if (Slot(store.Target) is { } candidate && candidate.Buffer == slot.Buffer) push = store;
                            else if (slot.Index is Load { Address: FrameAddress length } && store.Target is FrameAddress written && written.Offset == length.Offset) stale = true;
                            else if (MayWrite(store)) stale = true;
                        }
                        if (stale) break;
                        if (push is not null || current.Predecessors is not [var previous] || !previous.NormalSuccessors.Contains(current)) break;
                        current = previous;
                        at = current.Statements.Count - 1;
                    }
                    if (push is not { Value.Width: 64 } || Slot(push.Target)!.Value.Index != slot.Index
                        || ExprMap.Walk(push.Value).Any(e => e is Load)) continue;
                    statement = ExprMap.MapOperands(statement, e => ExprMap.Map(e, part => part == load ? push.Value : null));
                    block.Statements[i] = statement;
                    buffers.Add(slot.Buffer);
                    changed = true;
                }
            }
        changed |= RemoveUnreadPushes(function, Slot, layout: layout);
        return changed;
    }

    /// <summary>
    /// 活动异常栈的内容只有 top() 才读取；所有读取都换成值或根本没有读取时，push 不再被观察。数组的范围取到它上方第一个被读取的位置。
    /// 下标写入和长度已知时折叠成固定偏移的写入都算 push；top() 的下标是长度减一，基址可能被折叠到更低的地址，也算读取。
    /// </summary>
    private static bool RemoveUnreadPushes(MachineFunction function, Func<Expr, (long Buffer, Expr Index)?> slot, IEnumerable<long>? known = null,
        MemoryLayout? layout = null)
    {
        var statements = function.Blocks.SelectMany(b => b.Statements).ToArray();
        IEnumerable<Expr> Observations(Stmt statement) => statement switch
        {
            Store store when slot(store.Target) is not null || store.Target is FrameAddress => [store.Value],
            Call call => [call.Target, .. call.Arguments, .. call.DelegateReceiver is { } receiver ? [receiver] : Array.Empty<Expr>()],
            _ => ExprMap.Operands(statement),
        };
        var observed = statements.SelectMany(Observations).SelectMany(ExprMap.Walk).ToArray();
        var offsets = observed.OfType<FrameAddress>().Select(f => f.Offset).ToHashSet();
        // 带下标的读取从哪里起，看基址与位移之和，不看写在式子里的那个帧地址。
        var indexedRoots = observed.OfType<Load>().Select(l => slot(l.Address)?.Buffer).Concat(observed.OfType<Binary>().Where(b => b.Op == BinOp.Add).Select(b => Origin(b) is var (root, others) && others.Length > 0 ? root : (long?)null))
            .OfType<long>().ToHashSet();
        offsets.UnionWith(indexedRoots);
        var removed = false;
        HashSet<Block>? normal = null;
        HashSet<long>? lengths = null;
        foreach (var buffer in statements.OfType<Store>().Select(s => slot(s.Target)?.Buffer).OfType<long>().Concat(known ?? []).Distinct().ToArray())
        {
            if (offsets.Contains(buffer) || indexedRoots.Any(r => r >= buffer - 16 && r < buffer)) continue;
            var above = offsets.Where(o => o > buffer).DefaultIfEmpty(0).Min();
            // 已提升的单元不再以帧地址出现，对它的读取在这里看不见，同样算数组上方被读取的位置。没有被读取的位置时数组止于入口 SP，那之上的单元不算。
            if (layout?.Cells.Where(c => c.Promoted && c.Space == LocalSpace.Frame && c.Start > buffer && c.Start < above).MinBy(c => c.Start) is { } promoted)
                above = promoted.Start;
            bool Written(Store store) => slot(store.Target)?.Buffer == buffer || store.Target is FrameAddress field && field.Offset >= buffer && field.Offset < above;
            var writes = function.Blocks.SelectMany(b => b.Statements.OfType<Store>().Where(Written).Select(s => (Store: s, Block: b))).ToArray();
            // 异常栈的 push 只在 catch 路径上，正常路径上只有清零；其他写法是普通的栈上数组，内容可能被固定偏移读取。
            normal ??= NormalPaths(function);
            if (writes.Any(w => w.Store.Value is not Const && normal.Contains(w.Block))) continue;
            if (known?.Contains(buffer) != true && !writes.Any(w => w.Store.Value is not Const)) continue;
            // 数组止于它上方的长度槽。上方最近的被读位置不是长度槽时，它可能就是数组的一个元素。
            if (above != 0 && writes.Any(w => slot(w.Store.Target) is not null) && !(lengths ??= Lengths(function, slot, layout)).Contains(above)) continue;
            // 跨过上方被读取位置的宽写入，不只是这个数组的内容。
            if (writes.Any(w => w.Store.Target is FrameAddress field && field.Offset + w.Store.Value.Width / 8 > above)) continue;
            foreach (var block in function.Blocks) removed |= block.Statements.RemoveAll(s => s is Store store && Written(store)) > 0;
        }
        return removed;
    }

    /// <summary>保存数组下标或长度的帧槽：数组的下标读自这个槽，或者由下标算出的值写入这个槽。槽已提升时，下标的来源里有这个单元的版本。</summary>
    private static HashSet<long> Lengths(MachineFunction function, Func<Expr, (long Buffer, Expr Index)?> slot, MemoryLayout? layout = null)
    {
        var statements = function.Blocks.SelectMany(b => b.Statements).ToArray();
        var definitions = statements.OfType<Define>().ToDictionary(d => d.Target);
        var phis = statements.OfType<Phi>().ToDictionary(p => p.Target);
        var found = new HashSet<long>();
        var indexes = new HashSet<Variable>();
        var sources = new HashSet<Variable>();
        void Trace(Expr index)
        {
            foreach (var part in ExprMap.Walk(index))
                if (part is Load { Address: FrameAddress held }) found.Add(held.Offset);
                else if (part is Use use)
                {
                    Read(use.Variable);
                    if (indexes.Add(use.Variable) && definitions.TryGetValue(use.Variable, out var definition)) Trace(definition.Value);
                }
        }
        // 来源可以经过合流。合流的一个来源不是下标本身，把它写入某个槽不说明那是长度槽，所以不进 indexes。
        void Read(Variable variable)
        {
            if (layout is null || !sources.Add(variable)) return;
            if (layout.Of(variable.Storage) is { } cell && cell.Space == LocalSpace.Frame) found.Add(cell.Start);
            if (definitions.TryGetValue(variable, out var definition))
                foreach (var use in ExprMap.Walk(definition.Value).OfType<Use>()) Read(use.Variable);
            else if (phis.TryGetValue(variable, out var phi))
                foreach (var source in phi.Sources) Read(source);
        }
        foreach (var address in statements.OfType<Store>().Select(s => s.Target).Concat(statements.SelectMany(ExprMap.Operands).SelectMany(ExprMap.Walk).OfType<Load>().Select(l => l.Address)))
            if (slot(address) is { } element) Trace(element.Index);
        foreach (var store in statements.OfType<Store>())
            if (store.Target is FrameAddress held && ExprMap.Walk(store.Value).Any(e => e is Use use && indexes.Contains(use.Variable))) found.Add(held.Offset);
        return found;
    }

    /// <summary>从入口不经过落地块就能到达的块。</summary>
    private static HashSet<Block> NormalPaths(MachineFunction function)
    {
        var reached = new HashSet<Block>();
        var pending = new Stack<Block>([function.Blocks[0]]);
        while (pending.TryPop(out var block))
            if (reached.Add(block))
                foreach (var next in block.NormalSuccessors)
                    if (!next.IsLandingPad) pending.Push(next);
        return reached;
    }

    /// <summary>
    /// 活动异常栈的 top()：读取 data[i]，i 沿路径由常量、加减常量和 φ 给出（不同路径上栈深不同）。沿这个网络求出每条到达路径上栈顶的值，读取换成这些值的 φ。
    /// 地址要么直接以数组为基址，要么把 size - 1 的 -1 折叠进基址，两者由 push 写入的基址区分。下标为 -1 的路径上栈是空的，读到的是未定义内容，取 0。
    /// 长度字段可能在栈槽里，所以放在内存提升之后运行。
    /// </summary>
    public static bool TopValues(MachineFunction function, IFrameCallEffects effects, Func<Variable> fresh, MemoryLayout? layout = null)
    {
        var definitions = function.Blocks.SelectMany(b => b.Statements).OfType<Define>().ToDictionary(d => d.Target);
        var phis = function.Blocks.SelectMany(b => b.Statements.OfType<Phi>().Select(p => (Phi: p, Block: b))).ToDictionary(p => p.Phi.Target);
        var dominators = Dominators.Compute(function);
        static Expr Strip(Expr value) => value is Convert c ? Strip(c.Operand) : value;
        Expr Expand(Expr e) => ExprMap.Map(e, v => v is Use use && definitions.TryGetValue(use.Variable, out var d) && !ExprMap.Walk(d.Value).Any(p => p is Load) ? Expand(d.Value) : null);
        // frame + c + 下标 × 8。
        (long Base, Expr Index)? Scaled(Expr address) => Indexed(Expand(address)) is var (root, index) ? (root, Strip(index)) : null;
        (long Buffer, Expr Index)? Pushes(Expr address) => Scaled(address) is var (root, index) ? (root, index) : null;
        var stores = function.Blocks.SelectMany(b => b.Statements).OfType<Store>().ToArray();
        var caught = function.Blocks.SelectMany(b => b.Statements).OfType<Call>().Where(c => c.Op?.Kind == OpKind.BeginCatch).SelectMany(c => c.Defines).ToHashSet();
        var pushRoots = stores.Select(store => Pushes(store.Target)?.Buffer ?? (store.Target is FrameAddress field ? field.Offset : null)).OfType<long>().ToHashSet();
        FrameModel? model = null;
        var changed = false;
        var buffers = new HashSet<long>();
        HashSet<Block>? normal = null;
        HashSet<long>? lengths = null;
        foreach (var block in function.Blocks.ToArray())
            for (var i = 0; i < block.Statements.Count; i++)
            {
                if (block.Statements[i] is not Define { Value: Load { Width: 64, Address: var address } } load || Scaled(address) is not var (root, index)) continue;
                // 直接以数组为基址时变量就是下标；基址低一格时变量是 size，下标是它减一。
                long buffer;
                int initial;
                if (pushRoots.Contains(root + 8) && !pushRoots.Contains(root)) (buffer, initial) = (root + 8, -1);
                else if (pushRoots.Contains(root)) (buffer, initial) = (root, 0);
                else continue;
                if (function.Blocks.SelectMany(b => b.Statements).OfType<Call>().SelectMany(c => c.Arguments).SelectMany(ExprMap.Walk).OfType<FrameAddress>().Any(f => f.Offset >= Math.Min(root, buffer) && f.Offset < buffer + 16)) continue;
                model ??= new FrameModel(function, effects);
                var plannedPhis = new List<(Block Block, Phi Phi)>();
                var plannedDefines = new List<(Block Block, Define Define)>();
                var memo = new Dictionary<(Variable, int), Variable?>();
                var chosen = new Dictionary<(Block, long, int), Variable>();
                // 按同一个下标压入、支配这里、之后到这里没有再写数组：这里读到的就是它写入的值。
                Variable? Pushed(Expr pushedIndex, Block at, int end) => function.Blocks.Where(b => dominators.Dominates(b.Index, at.Index))
                    .SelectMany(home => home.Statements.Take(ReferenceEquals(home, at) ? end : home.Statements.Count).Select((s, k) => (Home: home, Index: k, Store: s as Store)))
                    .Where(p => p.Store is { Value: Use { Width: 64 } } store && Pushes(store.Target) is var (root, index) && root == buffer && index == pushedIndex && !WrittenBetween(p.Home, p.Index + 1, at, end))
                    .Select(p => ((Use)p.Store!.Value).Variable).FirstOrDefault();
                // 数组内容的写入。长度和下标是 32 位的，按整数运算或常量写入；元素都是 64 位。
                bool WritesWithin(Stmt statement, long limit) => statement is Store store
                    && (Pushes(store.Target)?.Buffer == buffer || store.Target is FrameAddress field && field.Offset >= buffer && field.Offset < limit)
                    && !(store.Value.Width == 32 && Strip(Expand(store.Value)) is Const or Binary { Op: BinOp.Add or BinOp.Sub });
                bool Constant(Stmt statement) => statement is Store store && Strip(Expand(store.Value)) is Const;
                // 数组止于上方的 32 位长度槽，条件是长度之前确实在异常路径上压过栈：普通数组的元素里也可以存着下标。其余按最多九格算。
                normal ??= NormalPaths(function);
                lengths ??= Lengths(function, Pushes, layout);
                var length = stores.Where(s => s is { Value.Width: 32, Target: FrameAddress held } && held.Offset > buffer && held.Offset < buffer + 72 && lengths.Contains(held.Offset))
                    .Select(s => ((FrameAddress)s.Target).Offset).DefaultIfEmpty(buffer).Min();
                var above = function.Blocks.Where(b => !normal.Contains(b)).SelectMany(b => b.Statements).Any(s => !Constant(s) && WritesWithin(s, length)) && length > buffer ? length : buffer + 72;
                // 装着托管引用的数组放不到栈上：压进去的是刚捕获的异常时，它只能是异常栈，正常路径上写过非常量内容的那一格已经是别的局部。
                if (stores.Any(s => (Pushes(s.Target)?.Buffer ?? (s.Target as FrameAddress)?.Offset) == buffer && s.Value is Use pushed
                    && definitions.TryGetValue(pushed.Variable, out var d) && d.Value is Load { Address: Use thrown } && caught.Contains(thrown.Variable)))
                    above = function.Blocks.Where(normal.Contains).SelectMany(b => b.Statements).Where(s => !Constant(s)).OfType<Store>()
                        .Select(s => s.Target).OfType<FrameAddress>().Select(f => f.Offset).Where(o => o > buffer).Append(above).Min();
                bool WritesData(Stmt statement) => WritesWithin(statement, above);
                // 空栈的内容取 0、把 -1 折叠进基址，都只对异常栈成立：它的内容只在 catch 路径上写入，正常路径上只写常量。普通数组从第一个元素读起。
                if (function.Blocks.Where(normal.Contains).SelectMany(b => b.Statements).Any(s => !Constant(s) && WritesData(s))) continue;
                // 从 from 的第 start 条语句起，不再经过 from，到 to 的第 end 条语句之前，某条路径上写了数组内容。to 自己在回路上时整块都算。
                bool WrittenBetween(Block from, int start, Block to, int end)
                {
                    if (ReferenceEquals(from, to)) return to.Statements.Take(end).Skip(start).Any(WritesData);
                    HashSet<Block> Reach(IEnumerable<Block> starts, Func<Block, IEnumerable<Block>> next)
                    {
                        var reached = new HashSet<Block>();
                        var pending = new Stack<Block>(starts);
                        while (pending.TryPop(out var current))
                            if (!ReferenceEquals(current, from) && reached.Add(current))
                                foreach (var following in next(current)) pending.Push(following);
                        return reached;
                    }
                    var between = Reach(from.Successors, b => b.Successors);
                    between.IntersectWith(Reach(to.Predecessors, b => b.Predecessors));
                    return from.Statements.Skip(start).Any(WritesData) || to.Statements.Take(end).Any(WritesData) || between.Any(b => b.Statements.Any(WritesData));
                }
                // 下标取 value + delta 时、在 pred 的第 end 条语句之前可用的栈顶值。
                Variable? AtEnd(Expr value, int delta, Block pred, int end, int depth)
                {
                    if (depth > 32) return null;
                    value = Strip(value);
                    // 刚按这个下标压进去的就是栈顶。
                    if (delta == 0 && value is Use && Pushed(value, pred, end) is { } latest) return latest;
                    // φ 之后又写了数组时，入边上的内容不是这里的栈顶。
                    if (value is Use merged && phis.TryGetValue(merged.Variable, out var merge) && WrittenBetween(merge.Block, 0, pred, end)) return null;
                    switch (value)
                    {
                        case Const constant:
                            {
                                var slot = unchecked((int)constant.Signed) + delta;
                                // 下标越过了长度槽，说明那不是长度。
                                if (slot < -1 || slot >= 0 && buffer + slot * 8L + 8 > above) return null;
                                if (slot == -1)
                                {
                                    var undefined = fresh();
                                    plannedDefines.Add((pred, new Define(load.Address, undefined, Expr.C(0, 64))));
                                    return undefined;
                                }
                                // 数组的地址没有传给任何调用，调用改不了它。
                                var reach = model.Reach(pred, end, buffer + slot * 8L, 8, throughCalls: true);
                                return reach is { Complete: true, Stores: [{ Value: Use { Width: 64 } pushed }] } && Defining(pushed.Variable) is { } home && dominators.Dominates(home.Index, pred.Index)
                                    ? pushed.Variable : null;
                            }
                        case Binary { Op: BinOp.Add, Right: Const { Value: 1 } } increment:
                            // 下标正好是这次 push 的位置：值就是 push 写入的值。
                            if (delta == -1 && Pushed(Strip(Expand(increment.Left)), pred, end) is { } written) return written;
                            return AtEnd(increment.Left, delta + 1, pred, end, depth + 1);
                        case Binary { Op: BinOp.Sub, Right: Const { Value: 1 } } decrement:
                            return AtEnd(decrement.Left, delta - 1, pred, end, depth + 1);
                        case Binary { Op: BinOp.Add, Right: Const { Value: 0xffffffff or ulong.MaxValue } } wrapped:
                            return AtEnd(wrapped.Left, delta - 1, pred, end, depth + 1);
                        case Use use when memo.TryGetValue((use.Variable, delta), out var known):
                            return known;
                        case Use use when phis.TryGetValue(use.Variable, out var source):
                            {
                                var top = fresh();
                                memo[(use.Variable, delta)] = top;
                                var sources = new Variable?[source.Phi.Sources.Length];
                                for (var k = 0; k < sources.Length; k++)
                                    if ((sources[k] = AtEnd(new Use(source.Phi.Sources[k], use.Variable.Width), delta, source.Block.Predecessors[k], source.Block.Predecessors[k].Statements.Count, depth + 1)) is null) return memo[(use.Variable, delta)] = null;
                                plannedPhis.Add((source.Block, new Phi(source.Phi.Address, top, sources!)));
                                return top;
                            }
                        case Use use when definitions.TryGetValue(use.Variable, out var definition):
                            if (Strip(definition.Value) is Load { Width: 32, Address: FrameAddress held })
                            {
                                // 长度读自栈槽：读取之后又写了数组时，那时的栈顶不是这里的。
                                var home = Defining(use.Variable)!;
                                var at = home.Statements.IndexOf(definition);
                                return WrittenBetween(home, at, pred, end) ? null : Held(held.Offset, delta, home, at, depth + 1);
                            }
                            return AtEnd(definition.Value, delta, pred, end, depth + 1);
                        default:
                            return null;
                    }
                }
                // 长度留在栈槽 slot 里、下标取它加 delta 时，at 的第 end 条语句之前的栈顶值。几条路径各写各的长度时，在它们合流的地方选。
                Variable? Held(long slot, int delta, Block at, int end, int depth)
                {
                    if (depth > 32 || !(model!.Reach(at, end, slot, 4) is { Complete: true, Stores: { Count: > 0 } reached })) return null;
                    if (reached is [{ Value.Width: 32 } written]) return AtEnd(written.Value, delta, at, end, depth + 1);
                    var merge = at;
                    for (var visited = new HashSet<Block>(); merge.Predecessors is [var only]; merge = only)
                        if (!visited.Add(merge)) return null;
                    if (chosen.TryGetValue((merge, slot, delta), out var known)) return known;
                    if (merge.Predecessors.Count == 0 || WrittenBetween(merge, 0, at, end)) return null;
                    var top = fresh();
                    chosen[(merge, slot, delta)] = top;
                    var sources = merge.Predecessors.Select(p => Held(slot, delta, p, p.Statements.Count, depth + 1)).ToArray();
                    if (sources.Any(v => v is null)) return null;
                    plannedPhis.Add((merge, new Phi(load.Address, top, sources!)));
                    return top;
                }
                Block? Defining(Variable variable) => function.Blocks.FirstOrDefault(b => b.Statements.Any(s => s is Define d && d.Target == variable || s is Phi p && p.Target == variable || s is Call c && c.Defines.Contains(variable)));
                if (AtEnd(index, initial, block, i, 0) is not { } value) continue;
                foreach (var (target, define) in plannedDefines)
                    target.Statements.Insert(target.Statements.LastOrDefault() is Jump or Branch or Call ? target.Statements.Count - 1 : target.Statements.Count, define);
                foreach (var (target, phi) in plannedPhis) target.Statements.Insert(0, phi);
                i = block.Statements.IndexOf(load);
                block.Statements[i] = load with { Value = new Use(value, 64) };
                buffers.Add(buffer);
                changed = true;
                model = null;
            }
        // 所有读取换掉之后，长度已知时折叠成固定偏移的 push 就没有下标写入可供识别了，按这里求出的数组删除。
        if (changed) RemoveUnreadPushes(function, address => Pushes(address), buffers, layout);
        return changed;
    }
}
