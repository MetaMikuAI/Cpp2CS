using System.Runtime.CompilerServices;
using Cpp2CS.Ir;
using Cpp2CS.Machine.Flow;
using Cpp2CS.Machine.Ssa;
using Cpp2CS.Recovery.Control;
using Cpp2CS.Recovery.Runtime;
using Cpp2CS.Recovery.Typing;
using Cpp2CS.Recovery.Values;

namespace Cpp2CS.Recovery.Shape;

using Storage = Cpp2CS.Ir.Storage;

/// <summary>
/// 通用路径拆分：clang 把不同路径上的同构访问合并为“φ 出的地址 + 一次访问”。合流块中某条语句在需要单一实体的位置
/// （读写地址的根、调用目标、调用经指针访问的实参）使用本块的 φ，而 φ 的来源是不同的实体（不同对象或字段的地址、
/// 不同的局部地址、不同的元数据实体）时，把合流块复制回各入边，使每条路径上的访问各自指向一个实体。
/// 这里只判断哪些块需要拆，复制由 <see cref="MergeSplitting"/> 完成。
/// </summary>
internal static class PathSplitting
{
    public static int Run(MachineFunction function, Func<MachineFunction, ValueModel> evaluate, Func<ValueModel, TypeOracle> typing, ICallModel calls,
        SplitLabels labels, Func<MachineFunction, bool>? recognize = null, EdgeTrace? trace = null) =>
        MergeSplitting.Run(function, () =>
        {
            var model = evaluate(function);
            var oracle = typing(model);
            oracle.MergedAddresses = false;
            return Demands(model, oracle).Select(block => new MergeSplitting.Demand(block));
        }, calls, labels, recognize is null ? null : () => recognize(function), trace is null ? null : name => trace.Machine(name, function));

    /// <summary>需要拆分的合流块。</summary>
    private static IEnumerable<Block> Demands(ValueModel model, TypeOracle oracle)
    {
        foreach (var block in model.Function.Blocks)
        {
            // φ 选出的实体要求本块有 φ；类型判断的视图不要求。
            if (block.Predecessors.Count < 2) continue;
            var phis = block.Statements.Any(s => s is Phi);
            // 访问可能在合流块之后的直线路径上（判空把块切开了），或在按本块 φ 判空的分支之后（x?.f）：先拆合流块，φ 随之下移，下一轮再拆。
            // 只沿唯一前驱的后继查找，这些块都只经合流块到达；判空分支之后只认经 φ 的字段读写（x?.f 本身）。
            var pending = new Queue<(Block Block, bool Guarded)>([(block, false)]);
            for (var steps = 0; steps < 8 && pending.TryDequeue(out var entry); steps++)
            {
                var (current, guarded) = entry;
                if (current.Statements.Any(statement => phis && (guarded
                        ? FieldAccesses(model, oracle, statement).Any(access => LocatedPerSource(access.Address, access.Width, block, oracle))
                        : Singletons(model, oracle, statement).Any(sym => Distinct(sym, block, oracle)))
                    || phis && Slotted(model, statement, block)
                    || Viewed(model, oracle, statement, block)))
                {
                    yield return block;
                    break;
                }
                var successors = current.NormalSuccessors.Distinct().ToArray();
                var tested = successors.Length > 1;
                if (tested && !(current.Statements.LastOrDefault() is Branch branch && NullTestOfPhi(model, branch, block))) continue;
                foreach (var next in successors)
                    if (next.Predecessors.Count == 1 && next != block) pending.Enqueue((next, guarded || tested));
            }
        }
    }

    /// <summary>接口查找的槽号由本块的 φ 选出：各路径各是一次调用。槽号可以是零，不能按地址的身份比较。</summary>
    private static bool Slotted(ValueModel model, Stmt statement, Block merge)
    {
        if (statement is not Call { Op: { Kind: OpKind.InterfaceInvokeData, Operand: ValueTuple<object?, int> { Item2: Idioms.InterfaceLookups.ChosenSlot } }, Arguments.Length: > 2 } lookup) return false;
        var number = SymTable.Resolve(model.Operands(lookup)[3]);
        if (number is ConcatSym concat) number = SymTable.Resolve(concat.Parts[0]);
        return (number is PhiSym { Projection: { } part } ? part.Whole : number) is PhiSym phi && ReferenceEquals(phi.Block, merge);
    }

    /// <summary>语句中要求单一实体的符号值：尚不能表示为托管位置的地址、调用目标与经指针访问的实参。</summary>
    private static IEnumerable<Sym> Singletons(ValueModel model, TypeOracle oracle, Stmt statement)
    {
        var operands = model.Operands(statement);
        switch (statement)
        {
            case Store store:
                if (oracle.Locate(operands[0], store.Value.Width) is null) yield return operands[0];
                break;
            case Call call:
                yield return operands[0];
                // 没有解析的间接调用：目标从 φ 选出的对象上读取时也按路径处理（不同类型的委托合流后共用一次调用）。
                if (call is { Op: null, Resolved: null, Kind: CallKind.Indirect or CallKind.TailIndirect })
                    foreach (var read in Reads(operands[0]))
                        yield return read.Address;
                // 局部地址、方法实体及运行时操作的类元数据都要求单一实体。
                for (var i = 0; i < call.Arguments.Length; i++)
                    if (SymTable.Resolve(operands[1 + i]) is PhiSym phi && (phi.Sources.All(s => s is not null
                        && (SymTable.Resolve(s) is LocalSym or EntitySym { Symbol.Kind: SymbolKind.Method }
                            || call.Op is not null && SymTable.Resolve(s) is EntitySym { Symbol.Kind: SymbolKind.Class }))
                        || Entities(phi, call.Op is not null) is { Count: > 1 }))
                        yield return phi;
                // 运行时操作按位置访问的输入。
                if (call.Op is { } op)
                    foreach (var input in RuntimeOps.Of(op.Kind)?.Inputs?.Invoke(call, [.. operands.Skip(1).Take(call.OriginalArgumentCount)], oracle) ?? [])
                        if (input.Kind == RuntimeInputKind.Location && oracle.Locate(input.Value, -1) is null) yield return input.Value;
                break;
        }
        foreach (var operand in operands)
            foreach (var read in Reads(operand))
                if (oracle.Locate(read.Address, read.Width) is null) yield return read.Address;
        // 几次内联的类型检查共用最后那次比较时，要找的类由 φ 选出：各路径各检查一个类。
        foreach (var tested in Tested(operands))
            if (Entities(tested, runtime: true) is { Count: > 1 }) yield return tested;
    }

    /// <summary>拿来比较的合流值，比较可以是选择的条件或逻辑运算的一部分。</summary>
    private static IEnumerable<PhiSym> Tested(IEnumerable<Sym> operands)
    {
        foreach (var operand in operands.Select(SymTable.Resolve))
            if (operand is OpSym { Op.Kind: OperatorKind.Compare } compare)
                foreach (var side in compare.Args.Select(SymTable.Resolve).OfType<PhiSym>()) yield return side;
            else if (operand is OpSym { Width: 1 } logic)
                foreach (var side in Tested(logic.Args)) yield return side;
            else if (operand is OpSym { Op.Kind: OperatorKind.Select, Args: [var condition, ..] })
                foreach (var side in Tested([condition])) yield return side;
    }

    /// <summary>
    /// φ 选出的元数据实体，来源可以是同样的 φ（多层合流）；有来源不是实体时为 null。
    /// 经回边转传的 φ 不增加实体：只有一个实体时各路径相同，不需要拆分。
    /// </summary>
    private static HashSet<Sym>? Entities(PhiSym phi, bool runtime, bool addresses = false)
    {
        var entities = new HashSet<Sym>();
        var seen = new HashSet<PhiSym>();
        var pending = new Stack<PhiSym>();
        pending.Push(phi);
        while (pending.TryPop(out var current))
        {
            if (!seen.Add(current)) continue;
            foreach (var source in current.Sources)
                switch (source is null ? null : SymTable.Resolve(source))
                {
                    case EntitySym { Symbol.Kind: SymbolKind.Method } entity: entities.Add(entity); break;
                    case EntitySym { Symbol.Kind: SymbolKind.Class } entity when runtime: entities.Add(entity); break;
                    case EntitySym { Symbol.Kind: SymbolKind.StaticFields } entity when addresses: entities.Add(entity); break;
                    case ConstSym { Value: not 0 } constant when addresses: entities.Add(constant); break;
                    case PhiSym nested: pending.Push(nested); break;
                    default: return null;
                }
        }
        return entities;
    }

    private static IEnumerable<ReadSym> Reads(Sym sym)
    {
        var stack = new Stack<Sym>();
        var seen = new HashSet<Sym>();
        stack.Push(sym);
        while (stack.Count > 0)
        {
            var current = SymTable.Resolve(stack.Pop());
            if (!seen.Add(current)) continue;
            switch (current)
            {
                case ReadSym read: yield return read; stack.Push(read.Address); break;
                case SliceSym slice: stack.Push(slice.Base); break;
                case ConcatSym concat: foreach (var part in concat.Parts) stack.Push(part); break;
                case OpSym op: foreach (var arg in op.Args) stack.Push(arg); break;
            }
        }
    }

    /// <summary>语句中定位不到的对象字段读写（根加对象头之后的常量偏移）；不含类指针等偏移 0 的读取。</summary>
    private static IEnumerable<(Sym Address, int Width)> FieldAccesses(ValueModel model, TypeOracle oracle, Stmt statement)
    {
        var accesses = model.ReadsAt(statement).Select(r => (r.Address, r.Width))
            .Concat(statement is Store store ? [(model.Operands(store)[0], store.Value.Width)] : []);
        foreach (var (address, width) in accesses)
            if (oracle.Decompose(address) is (_, var offset, null, _) && offset >= oracle.Layout.ObjectHeaderSize && oracle.Locate(address, width) is null)
                yield return (address, width);
    }

    /// <summary>
    /// 拆分能让这次访问定位：地址是本块 φ 加常量偏移，各来源的类型都已知、在这个偏移处都有字段，且类型不全相同
    /// （不同类型的对象合流，合流值上的访问没有单一解释，拆开后各自按来源的类型解释）。
    /// </summary>
    private static bool LocatedPerSource(Sym address, int width, Block block, TypeOracle oracle)
    {
        if (oracle.Decompose(address) is not (var root, var offset, null, _) || root is not PhiSym phi
            || !ReferenceEquals(phi.Block, block) || phi.Sources.Any(s => s is null)) return false;
        var types = phi.Sources.Select(s => oracle.TypeOf(SymTable.Resolve(s!))).ToArray();
        return types.Distinct().Count() > 1 && types.All(t => t is not null && oracle.FieldAt(t, (int)offset, width, false, false) is not null);
    }

    /// <summary>分支条件是本块 φ（或其上加常量的地址）与零的比较。</summary>
    private static bool NullTestOfPhi(ValueModel model, Branch branch, Block merge) =>
        model.Operands(branch) is [OpSym { Op.Kind: OperatorKind.Compare, Args: [var tested, ConstSym { Value: 0 }] } compare]
        && compare.Op.Cond is Cond.Eq or Cond.Ne
        && Root(SymTable.Resolve(tested)) is PhiSym phi && ReferenceEquals(phi.Block, merge);

    /// <summary>
    /// 定位不到的读写在合流块之后没有共同的类型判断视图，而在各来源可按数组元素或判断视图定位（<see cref="TypeOracle.ViewLocate(Sym, int, Stmt)"/>）：
    /// 各条判断路径的尾部被合并，拆开后每条路径上的访问各自按自己的判断类型解释。
    /// </summary>
    private static bool Viewed(ValueModel model, TypeOracle oracle, Stmt statement, Block merge)
    {
        var accesses = model.ReadsAt(statement).Select(r => (r.Address, r.Width))
            .Concat(statement is Store store ? [(model.Operands(store)[0], store.Value.Width)] : []);
        foreach (var (address, width) in accesses)
            if (oracle.Locate(address, width) is null && oracle.ViewLocate(address, width, statement) is null
                && (IndexedArrays(address, width, merge, oracle)
                    || merge.Predecessors.All(p => oracle.ViewLocate(address, width, p, p.Statements.Count) is not null)))
                return true;
        return false;
    }

    /// <summary>
    /// 编译器将不同数组的 GetAt/SetAt 下沉为一次变址访问，合流后丢失元素类型。
    /// 各来源均为整元素访问才拆分，原块中的基址、下标及检查随同一条边一起代入。
    /// </summary>
    internal static bool IndexedArrays(Sym address, int width, Block merge, TypeOracle oracle)
    {
        if (oracle.Decompose(address) is not (PhiSym { Projection: null } root, var offset, not null, var scale)
            || root.Block != merge || offset != oracle.Layout.ArrayData || scale * 8 != width) return false;
        var elements = new HashSet<TypeRef>();
        foreach (var source in root.Sources)
        {
            if (source is null || oracle.TypeOf(source) is not ArrayRef { IsVector: true } array
                || oracle.StorageBits(array.Element) != width) return false;
            elements.Add(array.Element);
        }
        return elements.Count > 1;
    }

    /// <summary>地址（或实体）由本块的 φ 选出，且各来源的身份不全相同。</summary>
    private static bool Distinct(Sym sym, Block block, TypeOracle oracle)
    {
        var root = Root(SymTable.Resolve(sym));
        // 同一个对象或静态区，偏移由本块的 φ 选出：各路径访问的是它的不同字段。
        if (root is OpSym { Op.Kind: OperatorKind.Binary, Args: [var left, var right] } sum && sum.Op.Binary == BinOp.Add
            && (Chosen(left) ?? Chosen(right)) is { } offsets) return offsets.Count > 1;
        HashSet<ulong>? Chosen(Sym part) => SymTable.Resolve(part) is PhiSym chosen && ReferenceEquals(chosen.Block, block) && Constants(chosen, []) is { } values ? values : null;
        if (root is not PhiSym phi || !ReferenceEquals(phi.Block, block) || phi.Sources.Any(s => s is null)) return false;
        // 多层合流的实体选择：先拆外层，φ 随之下移到前驱，下一轮再拆。
        if (phi.Sources.Any(s => SymTable.Resolve(s!) is PhiSym) && Entities(phi, true, addresses: true) is { } entities) return entities.Count > 1;
        // 来源是另一个合流的 φ（多层合流）时展开到它的各个来源：确有不同的来源才拆，先拆外层，φ 随之下移，下一轮再看内层。
        // 经回边回到本 φ（循环中的步进）时身份未知，与不展开时相同；重复到达同一个内层 φ 不增加身份。
        // 内层来源是读取时身份未知：不同时刻对同一位置的读取（如溢出到栈上的 this 重新读回）多半是同一个值，不能据此拆分。
        var identities = new HashSet<object>();
        var expanded = new HashSet<PhiSym>();
        return phi.Sources.All(s => Leaves(SymTable.Resolve(s!), 0, phi, oracle, expanded, identities)) && identities.Count > 1;
    }

    /// <summary>合流值可能是哪几个常量，来源可以又是合流；有来源不是常量时为 null。</summary>
    private static HashSet<ulong>? Constants(PhiSym phi, HashSet<ulong> values, int depth = 0)
    {
        if (depth > 4) return null;
        foreach (var source in phi.Sources)
            if ((source is null ? null : SymTable.Resolve(source)) is ConstSym constant) values.Add(constant.Value);
            else if (source is null || SymTable.Resolve(source) is not PhiSym nested || Constants(nested, values, depth + 1) is null) return null;
        return values;
    }

    /// <summary>把来源的身份（经嵌套 φ 展开，计入沿途的常量偏移）加入 identities；有来源的身份未知时为 false。</summary>
    private static bool Leaves(Sym source, long offset, PhiSym outer, TypeOracle oracle, HashSet<PhiSym> expanded, HashSet<object> identities, bool inner = false)
    {
        if (Root(source) is PhiSym nested)
        {
            if (ReferenceEquals(nested, outer)) return false;
            if (!expanded.Add(nested)) return true;
            var shifted = offset + Offset(source);
            return nested.Sources.All(s => s is not null && Leaves(SymTable.Resolve(s), shifted, outer, oracle, expanded, identities, inner: true));
        }
        if (inner && Root(source) is ReadSym) return false;
        switch (Identity(source, oracle))
        {
            case null:
                return false;
            case ITuple { Length: 2 } pair when pair[1] is long at:
                identities.Add((pair[0], at + offset));
                return true;
            case { } other when offset == 0:
                identities.Add(other);
                return true;
            default:
                return false;
        }
    }

    private static long Offset(Sym sym)
    {
        long offset = 0;
        while (sym is OpSym { Op.Kind: OperatorKind.Binary, Args: [var left, ConstSym c] } add && add.Op.Binary == BinOp.Add)
        {
            offset += c.Signed;
            sym = SymTable.Resolve(left);
        }
        return offset;
    }

    /// <summary>地址的根：去掉加常量。</summary>
    private static Sym Root(Sym sym)
    {
        while (sym is OpSym { Op.Kind: OperatorKind.Binary, Args: [var left, ConstSym] } add && add.Op.Binary == BinOp.Add) sym = SymTable.Resolve(left);
        return sym is PhiSym { Projection: { } projection } ? projection.Whole : sym;
    }

    /// <summary>来源的身份：实体、局部地址，或去掉常量偏移后的根与偏移。</summary>
    private static object? Identity(Sym sym, TypeOracle oracle)
    {
        var address = oracle.Decompose(sym);
        if (address.Index is not null && oracle.TypeOf(address.Root) is ArrayRef or PointerRef) return address;
        long offset = 0;
        while (sym is OpSym { Op.Kind: OperatorKind.Binary, Args: [var left, ConstSym c] } add && add.Op.Binary == BinOp.Add)
        {
            offset += c.Signed;
            sym = SymTable.Resolve(left);
        }
        return sym switch
        {
            EntitySym or ArgSym or ReadSym or ResultSym or OutSym => (sym, offset),
            // 非零常量是全局地址，如字符串字面量的槽。
            ConstSym { Value: not 0 } => (sym, offset),
            LocalSym local => (local.Space, local.Offset + offset),
            _ => null,
        };
    }
}
