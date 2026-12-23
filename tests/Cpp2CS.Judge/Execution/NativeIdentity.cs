using Cpp2CS.Model;

namespace Cpp2CS.Judge.Execution;

/// <summary>
/// 一个没有登记的函数是不是某个登记方法的副本，只看两份机器码，不读恢复一侧的结论。
/// 一组输入上走法相同只说明这一组；要当成同一个方法，两份机器码要逐条相同，或者各自单独执行：同样的输入下事件、内存、返回值都相同，
/// 而且两边的基本块合起来都走到了。
/// </summary>
internal sealed class NativeIdentity(NativeMachine machine, WorldIndex index)
{
    private const int Seeds = 32;
    private const int TargetedCases = 96;
    private readonly Dictionary<(ulong Address, MethodRef Method), string?> known = [];

    public WorldIndex Index => index;

    /// <summary>还差什么才能把 address 当成 method；为 null 时已经证明。</summary>
    public string? Missing(ulong address, MethodRef method)
    {
        if (!known.TryGetValue((address, method), out var missing)) known.Add((address, method), missing = Compare(address, method));
        return missing;
    }

    private string? Compare(ulong address, MethodRef method)
    {
        var registered = index.CodeAddress(method);
        if (machine.SameCode(address, registered)) return null;
        if (index.Facts.Code.At(address) is not { } copy || index.Facts.Code.At(registered) is not { } own || own.Start != registered) return "没有机器码可比";
        // 这里自成一次核对：伪入口重新编号，步数另算，结论只由这两份机器码决定。
        index.BeginMethod();
        var signature = index.StructAbi.Signature(method);
        var budget = new ExecutionBudget();
        var (copied, owned) = (new HashSet<(ulong, uint)>(), new HashSet<(ulong, uint)>());
        var analyses = new[] { TargetedInputs.AnalyzeNative(machine, index.Facts, address), TargetedInputs.AnalyzeNative(machine, index.Facts, registered) };
        for (var seed = 0; seed < Seeds; seed++)
            if (Differs(seed, analyses[seed % 2].Hints, null) is { } difference) return difference;
        foreach (var (analysis, covered) in new[] { (analyses[0], copied), (analyses[1], owned) })
        {
            if (Full()) break;
            var plan = TargetedInputs.Plan(analysis, index, method, signature, covered, TargetedCases);
            for (var i = 0; i < plan.Cases.Count && !Full(); i++)
                if (Differs(Seeds + i, plan.NativeHints, plan.Cases[i].Overrides) is { } difference) return difference;
        }
        return Full() ? null : $"单独执行走法相同，但基本块没有走全（{Ratio(copy, copied):F2}、{Ratio(own, owned):F2}）";

        bool Full() => Ratio(copy, copied) >= 1 && Ratio(own, owned) >= 1;

        double Ratio(CodeFunction code, HashSet<(ulong, uint)> covered)
        {
            machine.Covered.Clear();
            machine.Covered.UnionWith(covered);
            return machine.ComputeCoverage(code);
        }

        string? Differs(int seed, Hints hints, InputOverrides? overrides)
        {
            if (budget.MethodExhausted) return "单独执行的步数用尽";
            var world = new World(index, seed, hints, null, overrides) { Budget = budget };
            List<byte[]> bits;
            try { bits = ExecutionCheck.ArgumentBytes(world, method, signature); }
            catch (Unsupported e) { return e.Message; }
            // 两边都得不出结果的一组不算走到，也不算不同。
            var first = Run(address, copied);
            var second = Run(registered, owned);
            if (first is null && second is null) return null;
            if (first is null || second is null) return "单独执行时只有一边得出结果";
            if (Trace.Compare(world, first, second, out _) is { } difference) return $"单独执行就不同：{difference}";
            // 返回 void 的方法没有返回值可比，寄存器里留下的内容不同时，走入的那个可能返回了东西。
            return signature.Return is null && first.ResultRegisters != second.ResultRegisters ? "单独执行时留在结果寄存器里的内容不同" : null;

            NativeSide? Run(ulong entry, HashSet<(ulong, uint)> covered)
            {
                machine.Covered.Clear();
                try
                {
                    var side = machine.Run(world, method, signature, bits, [], entry);
                    covered.UnionWith(machine.Covered);
                    return side;
                }
                catch (Exception e) when (e is Unsupported or InvalidDataException) { return null; }
            }
        }
    }
}
