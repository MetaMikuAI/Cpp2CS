namespace Cpp2CS.Recovery.Lowering;

/// <summary>
/// 源码里把对象转换成类型形参的 (T)x 编译成 unbox.any T。引用共享的代码里它就是 castclass：空引用原样通过，否则测试类型，不是就抛出 InvalidCastException。
/// 下降后是“x 为空时取空，否则取 isinst T 的结果，失败抛出”，用到结果处再写成“为空取 default(T)，否则拆箱”。
/// 对引用类型的实参两种写法相同；对值类型的实参，空引用应当抛出 NullReferenceException，不是取 default(T)。整段换回一次 unbox.any。
/// </summary>
internal static class ParameterCasts
{
    public static ManagedBody Run(ManagedBody body, ManagedTypes types)
    {
        while (Fold(body, types) is { } folded) body = folded;
        return body;
    }

    private static ManagedBody? Fold(ManagedBody body, ManagedTypes types)
    {
        var blocks = body.Blocks.ToDictionary(b => b.Address);
        bool SameRegions(ulong one, ulong other) => body.Regions.All(r => r.Try.Contains(one) == r.Try.Contains(other) && r.Handler.Contains(one) == r.Handler.Contains(other));
        // 只抛出 InvalidCastException 的块，中间可以隔着跳转。转换自己抛出的由运行时新建，没有实参：带消息的是源码写的另一次抛出。
        // 换回之后在 from 抛出，接住它的处理块要一样。
        bool Throws(ulong from, ulong at)
        {
            for (var passed = new HashSet<ulong>(); passed.Add(at) && SameRegions(from, at);)
                switch (blocks[at].Statements)
                {
                    case [ManagedThrow { Exception: NewObjectValue { Transparent: false, Arguments.Count: 0, Constructor.Method.Owner.FullName: "System.InvalidCastException" } }]: return true;
                    case [ManagedJump { Edge: { Copies.Count: 0, Target: var next } }]: at = next; break;
                    default: return false;
                }
            return false;
        }
        // 测试成功之后去哪里：失败写成检查，或跳到抛出的块。
        ManagedEdge? Succeeds(ulong from, IEnumerable<ManagedStatement> after, Variable result) => after.ToArray() switch
        {
            [ManagedCheck { Condition: ComparisonValue { Condition: Cond.Eq, Left: LocalValue failed, Right: ConstantValue { Bits: 0 } }, Exception.Method.Owner.FullName: "System.InvalidCastException" }, ManagedJump { Edge: var edge }] when failed.Variable == result => edge,
            [ManagedBranch { Condition: ComparisonValue { Condition: Cond.Eq or Cond.Ne, Left: LocalValue failed, Right: ConstantValue { Bits: 0 } } test } b] when failed.Variable == result
                && (test.Condition == Cond.Eq ? (b.Taken, b.Fallthrough) : (b.Fallthrough, b.Taken)) is ({ Copies.Count: 0 } fails, var edge) && Throws(from, fails.Target) => edge,
            _ => null,
        };
        // 结果以“为空取 default(T)，否则拆箱”的样子用到。
        (Variable Held, TypeRef Parameter)? Cast(ManagedValue value) => value is ChoiceValue { Condition: ComparisonValue { Condition: Cond.Ne, Left: LocalValue tried, Right: ConstantValue { Bits: 0 } }, True: UnboxValue { Operand: LocalValue unboxed, Target: GenericParameterRef target }, False: ComposedValue { Leaves.Count: 0 } or ConstantValue { Bits: 0 } }
            && tried.Variable == unboxed.Variable ? (tried.Variable, target) : null;
        var all = body.Blocks.SelectMany(b => b.Statements).ToArray();
        var values = all.SelectMany(s => (s is ManagedAssignment a ? [a.Value] : ManagedValues.Of(s)).Concat(ManagedValues.CopiedValues(s))).SelectMany(ManagedValues.Walk).ToArray();
        int Counted(Variable variable) => values.Count(v => v is LocalValue l && l.Variable == variable);
        foreach (var (held, parameter) in values.Select(Cast).OfType<(Variable, TypeRef)>().Distinct())
        {
            var conversions = body.Blocks.Select(b => Conversion(b, held, parameter)).OfType<(ulong Block, ManagedValue Source, Variable Result, ManagedEdge Tail)>().ToDictionary(c => c.Block);
            // 局部只由这些转换和 default(T) 放入，只以那个样子用到；测试的局部没有别的用处。
            if (conversions.Count == 0 || Definitions(all, held) != conversions.Count + all.SelectMany(ManagedValues.Edges).SelectMany(e => e.Copies).Count(c => c.Target.Variable == held && c.Value is ConstantValue { Bits: 0 })
                || Counted(held) != 2 * values.Count(v => Cast(v) == (held, parameter)) + conversions.Values.Count(c => c.Result == held)
                || conversions.Values.Any(c => c.Result != held && (Counted(c.Result) != 2 || Definitions(all, c.Result) != 1))) continue;
            var value = new LocalValue(held, parameter, types.ValueWidth(parameter));
            ManagedValue Replace(ManagedValue v) => Cast(v) == (held, parameter) ? value : ManagedValues.Map(v, Replace);
            ManagedEdge Default(ManagedEdge edge) => edge with { Copies = edge.Copies.Select(c => c.Target.Variable == held ? new(value, new ConstantValue(0, parameter, value.Width)) : c).ToArray() };
            var kept = body with
            {
                Blocks = body.Blocks.Select(b => b with
                {
                    Statements = (conversions.TryGetValue(b.Address, out var c)
                        ? [.. b.Statements.SkipLast(1), new ManagedAssignment(b.Statements[^1].Address, value, new UnboxValue(c.Source.Type is GenericParameterRef ? new BoxValue(c.Source, parameter, types.Object) : c.Source, parameter, value.Width)), new ManagedJump(b.Statements[^1].Address, c.Tail)]
                        : b.Statements).Select(s => ManagedValues.MapEdges(ManagedValues.Map(s, Replace), Default)).ToArray()
                }).ToArray()
            };
            // 只为这些测试留着的块一并去掉。
            while (kept.Blocks.Where(b => Predecessors(kept, b.Address) == 0 && Predecessors(body, b.Address) > 0).Select(b => b.Address).ToHashSet() is { Count: > 0 } removed)
                kept = kept with
                {
                    Blocks = kept.Blocks.Where(b => !removed.Contains(b.Address)).ToArray(),
                    Regions = kept.Regions.Select(r => r with { Try = r.Try.Where(a => !removed.Contains(a)).ToArray(), Handler = r.Handler.Where(a => !removed.Contains(a)).ToArray() }).ToArray(),
                };
            return kept;
        }
        return null;

        // 块末是 if (x == null) goto 空 else 测试，两路在合流处放入 held；Tail 是到合流处的边，不含 held。
        (ulong, ManagedValue, Variable, ManagedEdge)? Conversion(ManagedBlock block, Variable held, TypeRef parameter)
        {
            if (block.Statements[^1] is not ManagedBranch { Condition: ComparisonValue { Condition: Cond.Eq or Cond.Ne, Left: LocalValue or ArgumentValue, Right: ConstantValue { Bits: 0 } } test } branch) return null;
            var (absent, present) = test.Condition == Cond.Eq ? (branch.Taken, branch.Fallthrough) : (branch.Fallthrough, branch.Taken);
            if (present.Copies.Count > 0 || blocks[present.Target].Statements is not [ManagedAssignment { Target.Variable: var result, Value: IsInstValue { Target: var target, Operand: var tested } }, ..]
                || !target.Equals(parameter) || !tested.Equals(test.Left) || test.Left.Type is GenericParameterRef && !test.Left.Type.Equals(parameter) || Succeeds(block.Address, blocks[present.Target].Statements.Skip(1), result) is not { } tail || Predecessors(body, present.Target) != 1) return null;
            // 空的一路：直接到合流处，或经过一个只有跳转的块。
            if (absent.Target != tail.Target && absent.Copies.Count == 0 && blocks[absent.Target].Statements is [ManagedJump { Edge: var onward }]) absent = onward;
            if (absent.Target != tail.Target || !SameRegions(block.Address, present.Target)) return null;
            // 空的一路放入空引用，另一路放入测试的结果；别的局部两路放入的值相同。
            var others = tail.Copies.Where(c => c.Target.Variable != held).ToArray();
            return absent.Copies.Any(c => c.Target.Variable == held && c.Value is ConstantValue { Bits: 0 })
                && (tail.Copies.FirstOrDefault(c => c.Target.Variable == held) is { } passed ? passed.Value is LocalValue l && l.Variable == result : held == result)
                && absent.Copies.Count == others.Length + 1 && others.All(c => absent.Copies.Any(o => o.Target.Variable == c.Target.Variable && o.Value.Equals(c.Value)))
                ? (block.Address, test.Left, result, new(tail.Target, others)) : null;
        }
    }

    private static int Predecessors(ManagedBody body, ulong address) => body.Blocks.SelectMany(b => b.Statements).SelectMany(ManagedValues.Edges).Count(e => e.Target == address)
        + (body.Blocks[0].Address == address ? 1 : 0) + body.Regions.Count(r => r.HandlerEntry == address);

    private static int Definitions(IEnumerable<ManagedStatement> statements, Variable variable) => statements.Sum(s => (s is ManagedAssignment a && a.Target.Variable == variable ? 1 : 0)
        + (s is ManagedCall { Result: { } result } && result.Variable == variable ? 1 : 0) + ManagedValues.Edges(s).SelectMany(e => e.Copies).Count(c => c.Target.Variable == variable));
}
