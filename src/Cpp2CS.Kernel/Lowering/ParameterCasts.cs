namespace Cpp2CS.Recovery.Lowering;

/// <summary>
/// 源码里把对象转换成类型形参的 (T)x 编译成 unbox.any T。引用共享的代码里它就是 castclass：空引用原样通过，否则测试类型，不是就抛出 InvalidCastException。
/// 下降后是“x 为空时取空，否则取 isinst T 的结果，失败抛出”，用到结果处再写成“为空取 default(T)，否则拆箱”。
/// 对引用类型的实参两种写法相同；对值类型的实参，空引用应当抛出 NullReferenceException，不是取 default(T)。整段换回一次 unbox.any。
/// </summary>
internal static class ParameterCasts
{
    /// <param name="closed">实参已经代入的方法体：目标是具体的引用类型时，同样的一段就是 castclass。</param>
    public static ManagedBody Run(ManagedBody body, ManagedTypes types, bool closed = false)
    {
        while (Fold(body, types, closed) is { } folded) body = folded;
        return body;
    }

    private static ManagedBody? Fold(ManagedBody body, ManagedTypes types, bool closed)
    {
        var blocks = body.Blocks.ToDictionary(b => b.Address);
        foreach (var block in body.Blocks)
        {
            // if (x == null) goto 空 else 测试
            if (block.Statements[^1] is not ManagedBranch { Condition: ComparisonValue { Condition: Cond.Eq or Cond.Ne, Left: var source, Right: ConstantValue { Bits: 0 } } test } branch || !Stable(source)) continue;
            var (absent, present) = test.Condition == Cond.Eq ? (branch.Taken, branch.Fallthrough) : (branch.Fallthrough, branch.Taken);
            if (present.Copies.Count > 0 || blocks[present.Target].Statements is not [ManagedAssignment { Target: var result, Value: IsInstValue { Target: var parameter, Operand: var tested } },
                    ManagedCheck { Condition: ComparisonValue { Condition: Cond.Eq, Left: LocalValue failed, Right: ConstantValue { Bits: 0 } }, Exception.Method.Owner.FullName: "System.InvalidCastException" }, ManagedJump { Edge: var tail }]
                || !(parameter is GenericParameterRef || closed && ManagedTypes.IsReferenceType(parameter)) || !tested.Equals(source) || failed.Variable != result.Variable || Predecessors(body, present.Target) != 1) continue;
            // 空的一路：直接到合流处，或经过一个只有跳转的块。
            if (absent.Target != tail.Target)
            {
                if (absent.Copies.Count > 0 || blocks[absent.Target].Statements is not [ManagedJump { Edge: var onward }] || onward.Target != tail.Target || Predecessors(body, absent.Target) != 1) continue;
                absent = onward;
            }
            if (absent.Target != tail.Target || Predecessors(body, tail.Target) != 2 || body.Regions.Any(r => r.Try.Contains(block.Address) != r.Try.Contains(present.Target) || r.Handler.Contains(block.Address) != r.Handler.Contains(present.Target))) continue;
            // 合流处的局部：空的一路是空引用，另一路是测试的结果。
            Variable? merged = null;
            var others = new List<ManagedCopy>();
            var consistent = true;
            foreach (var copy in absent.Copies)
            {
                var passed = tail.Copies.FirstOrDefault(c => c.Target.Variable == copy.Target.Variable)?.Value ?? (copy.Target.Variable == result.Variable ? result : null);
                if (copy.Value is ConstantValue { Bits: 0 } && passed is LocalValue kept && kept.Variable == result.Variable && merged is null) merged = copy.Target.Variable;
                else if (passed is not null && passed.Equals(copy.Value)) others.Add(copy);
                else consistent = false;
            }
            if (!consistent || merged is not { } held || tail.Copies.Count(c => c.Target.Variable != held) != others.Count) continue;
            var all = body.Blocks.SelectMany(b => b.Statements).ToArray();
            // 结果只以“为空取 default(T)，否则拆箱”的样子用到；测试的局部没有别的用处。
            bool Cast(ManagedValue value) => value is ChoiceValue { Condition: ComparisonValue { Condition: Cond.Ne, Left: LocalValue tried, Right: ConstantValue { Bits: 0 } }, True: UnboxValue { Operand: LocalValue unboxed, Target: var target }, False: ComposedValue { Leaves.Count: 0 } or ConstantValue { Bits: 0 } }
                && tried.Variable == held && unboxed.Variable == held && target.Equals(parameter);
            int Counted(Variable variable) => all.SelectMany(s => (s is ManagedAssignment a ? [a.Value] : ManagedValues.Of(s)).Concat(ManagedValues.CopiedValues(s))).SelectMany(ManagedValues.Walk).Count(v => v is LocalValue l && l.Variable == variable);
            var direct = parameter is not GenericParameterRef;
            var casts = direct ? 0 : all.SelectMany(s => (s is ManagedAssignment a ? [a.Value] : ManagedValues.Of(s)).Concat(ManagedValues.CopiedValues(s))).SelectMany(ManagedValues.Walk).Count(Cast);
            if (!direct && (casts == 0 || Counted(held) != 2 * casts + (held == result.Variable ? 1 : 0)) || held != result.Variable && Counted(result.Variable) != 2
                || Definitions(all, held) != 2 || held != result.Variable && Definitions(all, result.Variable) != 1) continue;
            var value = new LocalValue(held, parameter, types.ValueWidth(parameter));
            ManagedValue Replace(ManagedValue v) => direct ? v is LocalValue l && l.Variable == held ? value : ManagedValues.Map(v, Replace) : Cast(v) ? value : ManagedValues.Map(v, Replace);
            var removed = new HashSet<ulong> { present.Target };
            if ((test.Condition == Cond.Eq ? branch.Taken : branch.Fallthrough).Target is var via && via != tail.Target) removed.Add(via);
            return body with
            {
                Blocks = body.Blocks.Where(b => !removed.Contains(b.Address)).Select(b => b with
                {
                    Statements = (b.Address == block.Address
                        ? [.. b.Statements.SkipLast(1), new ManagedAssignment(branch.Address, value, new UnboxValue(source, parameter, value.Width)), new ManagedJump(branch.Address, new(tail.Target, others))]
                        : b.Statements).Select(s => ManagedValues.Map(s, Replace)).ToArray()
                }).ToArray(),
                Regions = body.Regions.Select(r => r with { Try = r.Try.Where(a => !removed.Contains(a)).ToArray(), Handler = r.Handler.Where(a => !removed.Contains(a)).ToArray() }).ToArray(),
            };
        }
        return null;
    }

    /// <summary>判空与测试两次求值得到同一个值。</summary>
    private static bool Stable(ManagedValue value) => value is LocalValue or ArgumentValue;

    private static int Predecessors(ManagedBody body, ulong address) => body.Blocks.SelectMany(b => b.Statements).SelectMany(ManagedValues.Edges).Count(e => e.Target == address)
        + (body.Blocks[0].Address == address ? 1 : 0) + body.Regions.Count(r => r.HandlerEntry == address);

    private static int Definitions(IEnumerable<ManagedStatement> statements, Variable variable) => statements.Sum(s => (s is ManagedAssignment a && a.Target.Variable == variable ? 1 : 0)
        + (s is ManagedCall { Result: { } result } && result.Variable == variable ? 1 : 0) + ManagedValues.Edges(s).SelectMany(e => e.Copies).Count(c => c.Target.Variable == variable));
}
