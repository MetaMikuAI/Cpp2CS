using System.Reflection;
using Cpp2CS.Facts;
using Cpp2CS.Ir;
using Cpp2CS.Machine.Ssa;
using Cpp2CS.Recovery.Runtime;
using Cpp2CS.Recovery.Typing;
using Cpp2CS.Recovery.Values;

namespace Cpp2CS.Recovery.Lowering;

/// <summary>没有越界检查的数组元素访问：写成数组下标会多出一次检查，改成按引用取。</summary>
internal sealed partial class BodyBuilder
{
    /// <summary>
    /// 函数里对各数组长度的使用。Checks：对哪些下标做过越界检查（检查所在的块与次序，Of 是长度取自哪一次读到的数组，说不清时为 null）；Compared：长度还参与别的比较的数组，
    /// 循环里省去的检查就由那些比较保证。数组按从哪里读出来的认：同一个字段读两次，比较和访问可以各用一次。Arrays：取过长度的各次读取。
    /// </summary>
    private sealed record LengthUses(IReadOnlyDictionary<string, List<(Sym Index, Block Block, int At, Sym? Of)>> Checks, IReadOnlySet<string> Compared, IReadOnlyDictionary<string, HashSet<Sym>> Arrays, Dominators Order);

    private LengthUses? lengthUses;

    /// <summary>
    /// 数组元素的访问没有越界检查时的写法：Base 是检查过的下标（没有就从数据区的开头起），Distance 是从它往后的元素个数。
    /// 有检查管着它、说不清有没有时为 null，写数组下标；引用不到核心库的内部方法时，读写也只能写数组下标，界外才不同。
    /// reference：只取地址，不访问。这时恰好指到末尾之后也合法，写成数组下标会多抛异常，所以要证明了在界内才写。
    /// </summary>
    private (Sym? Base, Sym Distance)? Unchecked(Location location, TypeRef element, bool store, bool reference)
    {
        if (!reference && !Unsafely(element)) return null;
        // 写入之前核对过元素类型：源码写的就是数组元素，换成引用会丢掉这次核对。
        if (store && !reference && checkedArrays.Contains(SymTable.Resolve(location.Base!))) return null;
        var uses = lengthUses ??= MeasureLengths();
        var array = Origin(location.Base!);
        var syms = values.Syms;
        var index = location.Index is { } variable ? syms.Convert(ConvKind.SignExtend, SymTable.Resolve(variable), 64) : syms.Const((ulong)location.ConstantIndex, 64);
        if (currentBlock is not { } here) return null;
        bool Reached(Block block, int at) => block == here ? at < currentIndex : uses.Order.Dominates(block.Index, here.Index) && Completed(block, here);
        var checks = uses.Checks.GetValueOrDefault(array) ?? [];
        if (reference)
        {
            // 只看地址分不出隔着调用读了两次同一个字段：两次可以是不同的数组，对前一个的检查说明不了后一个。只认对着这一次读到的数组做的检查。
            var held = SymTable.Resolve(location.Base!);
            if (uses.Arrays.TryGetValue(array, out var read) && read.Any(a => a != held))
                return checks.Any(c => c.Of == held && Reached(c.Block, c.At) && Covers(c.Index, index, "")) ? null : (null, index);
            // 源码里写的就是 ref a[i] 时，原生和它一样检查；由别的条件推出在界内的，不能多出元素类型的核对。
            if (checks.Where(c => Reached(c.Block, c.At)).Any(c => Covers(c.Index, index, array))
                || Exact(element) && (Divided(index, array) || Passed(array, here, uses.Order).Any(known => Covers(known, index, array)))) return null;
        }
        // 下标由这个数组自己的长度算出来（a[a.Length - 1]、a[h % a.Length]）时，检查已经化简成别的条件，或者根本不用检查。
        else if (uses.Compared.Contains(array) || Measures(index, array, []) || checks.Any(c => Covers(c.Index, index, array))) return null;
        // 数组本身是合流的值：检查可能在合流之前，对着各个来源做过。只取地址时说不清就按没有检查过写。
        if (!reference && Sources(location.Base!, []).Any(s => uses.Compared.Contains(s) || uses.Checks.ContainsKey(s))) return null;
        (Sym Base, Sym Distance)? nearest = null;
        foreach (var (known, block, at, _) in checks)
        {
            var distance = LinearForm.Of(syms, syms.Binary(BinOp.Sub, index, syms.Convert(ConvKind.SignExtend, known, 64), 64));
            if (!reference)
            {
                // 检查的是另一个变量：循环里检查和寻址常常各用一个计数器，说不清检查管不管这次访问。
                if (known is not ConstSym && distance.Terms.Count > 0) return null;
                // 检查过更大的下标：这次的检查是由它省掉的。
                if (distance.Terms.Count == 0 && (long)distance.Constant < 0) return null;
            }
            if (!Reached(block, at)) continue;
            if (distance.Terms.Count == 0 && (long)distance.Constant >= 0) nearest = (known, syms.Const(distance.Constant, 64));
            else if (known is ConstSym { Value: 0 }) nearest ??= (known, index);
        }
        // 取数组元素的引用时核对元素类型（ldelema，III.4.9）：object[] 里装的是 string[] 就抛异常，原生没有这个核对。
        return nearest is { } from && Exact(element) ? (from.Base, from.Distance) : (null, index);
    }

    /// <summary>block 支配 here 时，走到 here 之前 block 一定做完了：里面的检查抛出之后，经处理块也走得到 here 的不算。</summary>
    private static bool Completed(Block block, Block here)
    {
        if (block.Handler is not { } handler) return true;
        var pending = new Stack<Block>([handler]);
        var seen = new HashSet<Block> { block };
        while (pending.TryPop(out var at))
        {
            if (at == here) return false;
            if (seen.Add(at)) foreach (var next in at.Successors) pending.Push(next);
        }
        return true;
    }

    /// <summary>能不能经核心库的内部方法按引用取这种元素；指针不能作泛型实参。</summary>
    private bool Unsafely(TypeRef element) => element is not PointerRef && UnsafeMethods.Reaches(types, analysis.Method.Method.Owner, element);

    /// <summary>元素声明为 element 的数组，实际的元素类型只能是它。引用类型的数组可以协变，泛型的密封委托也有协变和逆变。</summary>
    private static bool Exact(TypeRef element) => element is DefinitionRef { Definition: var definition, Arguments.Count: var arguments }
        && (definition.IsValueType || arguments == 0 && (definition.Attributes & TypeAttributes.Sealed) != 0);

    /// <summary>检查过 known 就说明 index 也在 array 的界内：同一个下标、更小的常量，或从长度往回数不超过 known + 1 个。</summary>
    private bool Covers(Sym known, Sym index, string array)
    {
        if (TypeOracle.SameIndex(values.Syms, index, known)) return true;
        // 检查的是 64 位的值，访问只用低 32 位：通过检查的值不超过长度，低 32 位就是它。
        if (TypeOracle.ArrayIndex(values.Syms, index) is { Width: 32 } low && SymTable.Resolve(known) is { Width: 64 } wide && ReferenceEquals(SymTable.Resolve(values.Syms.Slice(wide, 0, 32)), low)) return true;
        if (SymTable.Resolve(known) is not ConstSym upper) return false;
        if (SymTable.Resolve(index) is ConstSym constant) return constant.Value <= upper.Value;
        return LinearForm.Of(values.Syms, index) is { Terms: [(var length, 1)], Constant: var back } && Measured(length) == array && (long)back < 0 && (ulong)-(long)back <= upper.Value + 1;
    }

    /// <summary>按无符号除以这个数组的长度，余数总在界内；长度为零时除法先抛异常。有符号的余数可以是负数。</summary>
    private bool Divided(Sym index, string array) => TypeOracle.ArrayIndex(values.Syms, index) switch
    {
        OpSym { Op: { Kind: OperatorKind.Binary, Binary: BinOp.URem }, Args: [_, var divisor] } => Measured(divisor) == array,
        _ => false,
    };

    /// <summary>值里用到了这个数组的长度。</summary>
    private bool Measures(Sym value, string array, HashSet<Sym> visited) => visited.Add(value = SymTable.Resolve(value)) && (Measured(value) == array || Parts(value).Any(p => Measures(p, array, visited)));

    /// <summary>走到 here 时，路上的条件说明小于 array 长度的各个值。</summary>
    private IEnumerable<Sym> Passed(string array, Block here, Dominators order)
    {
        for (var block = here; ;)
        {
            for (var i = 0; i < (block == here ? Math.Min(currentIndex, block.Statements.Count) : Completed(block, here) ? block.Statements.Count : 0); i++)
                if (block.Statements[i] is Call { Op.Kind: OpKind.ThrowIf } guard && values.Operands(guard) is [_, var thrown, ..] && Below(thrown, false) is var (tested, measured) && measured == array) yield return tested;
            if (block.Predecessors is [var before] && !block.IsLandingPad && before.Statements.LastOrDefault() is Ir.Branch branch && branch.Target != branch.Fallthrough
                && Below(values.Operands(branch)[0], branch.Target == block.Start) is var (passed, length) && length == array) yield return passed;
            var parent = order.Idom[block.Index];
            if (parent < 0 || parent == block.Index) yield break;
            block = values.Function.Blocks[parent];
        }
    }

    /// <summary>
    /// condition 取值为 truth 时，说明哪个值小于哪个数组的长度；长度不为零就是下标 0 在界内。有符号比较还要另外知道不为负，只认常量。
    /// </summary>
    private (Sym Index, string Array)? Below(Sym condition, bool truth)
    {
        if (SymTable.Resolve(condition) is not OpSym { Op: { Kind: OperatorKind.Compare, Cond: var held }, Args: [var left, var right] }) return null;
        if (!truth) held = Fold.Invert(held);
        if (Measured(left) is { } array)
            return held switch
            {
                Cond.Ugt => (SymTable.Resolve(right), array),
                Cond.Sgt when SymTable.Resolve(right) is ConstSym { Signed: >= 0 } bound => (bound, array),
                Cond.Uge or Cond.Sge when SymTable.Resolve(right) is ConstSym { Signed: > 0 } bound => (values.Syms.Const(bound.Value - 1, bound.Width), array),
                Cond.Ne when SymTable.IsZero(right) => (SymTable.Resolve(right), array),
                _ => null,
            };
        if (Measured(right) is not { } other) return null;
        return held switch
        {
            Cond.Ult => (SymTable.Resolve(left), other),
            Cond.Slt when SymTable.Resolve(left) is ConstSym { Signed: >= 0 } bound => (bound, other),
            Cond.Ule or Cond.Sle when SymTable.Resolve(left) is ConstSym { Signed: > 0 } bound => (values.Syms.Const(bound.Value - 1, bound.Width), other),
            Cond.Ne when SymTable.IsZero(left) => (SymTable.Resolve(left), other),
            _ => null,
        };
    }

    /// <summary>
    /// 值是哪个数组的长度。循环里每轮重读长度，检查用的是合流的值：各个来源是同一个数组的长度时就是它。
    /// </summary>
    private string? Measured(Sym length, HashSet<PhiSym>? merging = null) => TypeOracle.LengthSource(length) switch
    {
        ReadSym read => oracle.Locate(read.Address, read.Width) is { Kind: LocationKind.Length, Base: { } array } ? Origin(array) : null,
        PhiSym phi when (merging ??= []).Add(phi) => phi.Sources.OfType<Sym>().Where(s => SymTable.Resolve(s) is not PhiSym inner || !merging.Contains(inner))
            .Select(s => Measured(s, merging)).Distinct().ToArray() is [{ } only] ? only : null,
        _ => null,
    };

    /// <summary>值由哪些值算出来；不看读取的地址。</summary>
    private static IEnumerable<Sym> Parts(Sym value) => value switch
    {
        SliceSym slice => [slice.Base],
        ConcatSym concat => concat.Parts,
        OpSym op => op.Args,
        PhiSym phi => phi.Sources.OfType<Sym>(),
        _ => [],
    };

    /// <summary>合流或选择的值的各个来源；不是合流的值时没有。</summary>
    private static IEnumerable<string> Sources(Sym value, HashSet<Sym> visited)
    {
        value = SymTable.Resolve(value);
        if (!visited.Add(value)) return [];
        var parts = value switch { PhiSym phi => phi.Sources.OfType<Sym>(), OpSym { Op.Kind: OperatorKind.Select } select => select.Args.Skip(1), _ => [] };
        return parts.SelectMany(p => Sources(p, visited).Append(Origin(p))).ToArray();
    }

    /// <summary>值从哪里来：读取只看地址，不看是哪一次读。</summary>
    private static string Origin(Sym value) => SymTable.Resolve(value) switch
    {
        ReadSym read => $"[{Origin(read.Address)}:{read.Width}]",
        OpSym { Op.Kind: OperatorKind.Binary, Args: [var left, var right] } sum => $"({Origin(left)}{sum.Op.Binary}{Origin(right)})",
        ConstSym constant => constant.Value.ToString("x"),
        EntitySym entity => entity.ToString(),
        var other => $"#{other.Id}",
    };

    private LengthUses MeasureLengths()
    {
        var checks = new Dictionary<string, List<(Sym, Block, int, Sym?)>>();
        var compared = new HashSet<string>();
        var visited = new HashSet<(Sym, bool)>();
        var (arrays, collected) = (new Dictionary<string, HashSet<Sym>>(), new HashSet<Sym>());
        foreach (var block in analysis.Function.Blocks)
            for (var i = 0; i < block.Statements.Count; i++)
            {
                var statement = block.Statements[i];
                if (statement is Define or Phi) continue;
                var operands = values.Operands(statement);
                foreach (var operand in operands) Collect(operand);
                if (statement is Call call && Tested(call, operands) is var (position, array, of))
                {
                    if (!checks.TryGetValue(array, out var known)) checks[array] = known = [];
                    known.Add((SymTable.Resolve(position), block, i, of));
                }
                // 说不清检查的是哪个数组的长度时，里面出现的各个长度都按参与过比较算。
                else foreach (var operand in operands) Visit(operand, statement is Call { Op.Kind: OpKind.BoundsCheck });
            }
        return new(checks, compared, arrays, Dominators.Compute(analysis.Function));

        void Collect(Sym value)
        {
            value = SymTable.Resolve(value);
            if (!collected.Add(value)) return;
            if (value is ReadSym length && oracle.Locate(length.Address, length.Width) is { Kind: LocationKind.Length, Base: { } measured })
            {
                if (!arrays.TryGetValue(Origin(measured), out var known)) arrays[Origin(measured)] = known = [];
                known.Add(SymTable.Resolve(measured));
            }
            foreach (var part in value is ReadSym read ? [read.Address] : Parts(value)) Collect(part);
        }

        (Sym Index, string Array, Sym? Of)? Tested(Call call, IReadOnlyList<Sym> operands) => call.Op switch
        {
            { Kind: OpKind.BoundsCheck } when operands is [_, var position, var length, ..] => Measured(length) is { } array ? (position, array, Read(length)) : null,
            { Kind: OpKind.ThrowIf, Operand: "System.IndexOutOfRangeException" } when operands is [_, var condition, ..] => Below(condition, false) is var (index, of) ? (index, of, null) : null,
            _ => null,
        };

        // 长度直接取自哪个数组；合流过的说不清。
        Sym? Read(Sym length) => TypeOracle.LengthSource(length) is ReadSym read && oracle.Locate(read.Address, read.Width) is { Kind: LocationKind.Length, Base: { } from } ? SymTable.Resolve(from) : null;

        void Visit(Sym value, bool comparing)
        {
            value = SymTable.Resolve(value);
            if (!visited.Add((value, comparing))) return;
            if (comparing && value is ReadSym && Measured(value) is { } array) compared.Add(array);
            foreach (var part in value is ReadSym read ? [read.Address] : Parts(value)) Visit(part, comparing || value is OpSym { Op.Kind: OperatorKind.Compare });
        }
    }

    /// <summary>数组元素的值或它的位置；reference 见 <see cref="Unchecked"/>。</summary>
    private ManagedValue ElementAccess(Location location, bool store, bool reference, ulong address)
    {
        var array = View(location.Base!, location.Through ?? oracle.TypeOf(location.Base!), address);
        var element = array.Type is ArrayRef a ? a.Element : location.Type;
        if (Unchecked(location, element, store, reference) is var (from, distance))
        {
            // 只取地址时空数组也合法，写成 ref a[0] 会多抛异常。从数据区开头取的多半是内联进来的库方法（由数组构造 Span），等内联的逆来认。
            const string internals = "内存 取没有检查过下标的元素的地址要用核心库的内部方法，这里引用不到";
            var reached = Unsafely(element);
            if (!reached && from is not null) return Hole(address, internals, element);
            ManagedValue start = from is null ? new ArrayDataValue(array, element) { Pending = reached ? null : new PendingAccess(address, internals, false) } : new AddressValue(new ArrayElementValue(array, ElementIndex(from, address), element, Width(element)));
            return new IndirectValue(SymTable.IsZero(distance) ? start : new PointerOffsetValue(start, Elements(distance, element, address)), element, Width(element));
        }
        var index = location.Index is { } i ? ElementIndex(i, address) : new ConstantValue((ulong)location.ConstantIndex, types.Int32, 32);
        return new ArrayElementValue(array, index, element, Width(element))
        {
            Checked = !store || (location.Base is { } checkedBase && checkedArrays.Contains(SymTable.Resolve(checkedBase))),
        };
    }

    /// <summary>位置的地址，作 ref 用。</summary>
    private AddressValue AddressOf(Location location, ulong address, bool store = false) => new(LocationValue(location, address, store, reference: true));
}
