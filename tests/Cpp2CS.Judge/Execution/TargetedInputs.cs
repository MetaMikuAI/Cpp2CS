using Cpp2CS.Facts;
using Cpp2CS.Ir;
using Cpp2CS.Model;
using Cpp2CS.Runtime;

namespace Cpp2CS.Judge.Execution;

/// <summary>单组定向补跑输入的取值覆盖；为空时沿用基础输入的全部默认取法。</summary>
internal sealed record InputOverrides(
    bool ForceUninitializedClasses = false);

/// <summary>一组定向补跑规格：所属类别标签与对应的输入覆盖。</summary>
internal sealed record TargetedCase(string Category, InputOverrides Overrides);

/// <summary>针对单个方法生成的补跑计划（原生提示与有序定向用例，完全不依赖恢复出的 CIL）。</summary>
internal sealed record TargetedPlan(
    Hints NativeHints,
    IReadOnlyList<TargetedCase> Cases,
    IReadOnlyList<ulong> ClassInitSites)
{
    public bool HasUncoveredClassInit(HashSet<(ulong Address, uint Size)> covered) =>
        ClassInitSites.Any(site => !IsCovered(site, covered));

    internal static bool IsCovered(ulong site, HashSet<(ulong Address, uint Size)> covered)
    {
        foreach (var (address, size) in covered)
            if (site >= address && site < address + size) return true;
        return false;
    }
}

/// <summary>
/// 覆盖率不满时的定向补跑输入规划器：仅读取原生机器码提升结果与元数据事实，不接触恢复出的 CIL。
/// </summary>
internal static class TargetedInputs
{
    public const string ClassInitCategory = "classinit";

    private const int ClassInitBudget = 24;

    public static TargetedPlan Plan(
        NativeMachine machine,
        WorldIndex index,
        MethodRef tested,
        ulong entry,
        NativeAbiSignature signature,
        int maxExtraCases)
    {
        if (maxExtraCases <= 0) return new TargetedPlan(new Hints([], []), [], []);
        var analysis = AnalyzeNative(machine, index.Facts, entry);
        var cases = new List<TargetedCase>();
        if (analysis.ClassInitSites.Count > 0)
        {
            var count = Math.Min(ClassInitBudget, maxExtraCases - cases.Count);
            for (var i = 0; i < count; i++)
                cases.Add(new TargetedCase(ClassInitCategory, new InputOverrides(ForceUninitializedClasses: true)));
        }
        return new TargetedPlan(analysis.Hints, cases, analysis.ClassInitSites);
    }

    private sealed record NativeAnalysis(Hints Hints, IReadOnlyList<ulong> ClassInitSites);

    /// <summary>
    /// 从原生代码与元数据提取比较常量、元数据槽位类型与运行时检查站点。
    /// 仅使用原生指令提升器与 ProgramFacts，不读取恢复结果或 CIL 方法体。
    /// </summary>
    private static NativeAnalysis AnalyzeNative(NativeMachine machine, ProgramFacts facts, ulong entry)
    {
        var raw = machine.LiftNative(entry, simplify: false);
        var simplified = machine.LiftNative(entry, simplify: true);

        var classInitSites = new SortedSet<ulong>();
        CollectClassInitSites(raw.Function, facts, classInitSites);
        CollectClassInitSites(simplified.Function, facts, classInitSites);

        var constants = new SortedSet<ulong>();
        var types = new List<TypeRef>();
        var seenTypes = new HashSet<TypeRef>();

        CollectNativeHints(simplified.Function, facts, constants, types, seenTypes);
        CollectNativeHints(raw.Function, facts, constants, types, seenTypes);

        return new NativeAnalysis(new Hints(constants.ToArray(), types), classInitSites.ToArray());
    }

    private static void CollectClassInitSites(
        Cpp2CS.Machine.Flow.MachineFunction function,
        ProgramFacts facts,
        SortedSet<ulong> sites)
    {
        var fnIndex = facts.Code.EntryIndex(function.Entry);
        if (fnIndex >= 0)
        {
            foreach (var r in facts.Scan.Of(fnIndex))
            {
                if (r.Kind is RefKind.Call or RefKind.TailCall && facts.Helpers.At(r.Target)?.Kind == HelperKind.ClassInit)
                    sites.Add(r.Site);
            }
        }
        var checkedHelpers = new HashSet<ulong>();
        foreach (var block in function.Blocks)
        {
            foreach (var stmt in block.Statements)
            {
                if (stmt is Call { Target: Const target } call)
                {
                    if (facts.Helpers.At(target.Value)?.Kind == HelperKind.ClassInit)
                    {
                        sites.Add(call.Address);
                        continue;
                    }
                    // 检查无注册身份的本地辅助副本是否包含 ClassInit 调用
                    if (checkedHelpers.Add(target.Value)
                        && facts.Helpers.At(target.Value) is null
                        && facts.Code.RegionOf(target.Value) is CodeRegion.Managed or CodeRegion.Runtime
                        && facts.Code.At(target.Value) is { Size: <= 128 } range && range.Start == target.Value
                        && !facts.EntriesAt(target.Value).Any()
                        && facts.Code.EntryIndex(range.Start) is var helperIndex and >= 0)
                    {
                        foreach (var reference in facts.Scan.Of(helperIndex))
                        {
                            if (reference.Kind is RefKind.Call or RefKind.TailCall
                                && facts.Helpers.At(reference.Target)?.Kind == HelperKind.ClassInit)
                            {
                                sites.Add(call.Address);
                                break;
                            }
                        }
                    }
                }
            }
        }
    }

    private static void CollectNativeHints(
        Cpp2CS.Machine.Flow.MachineFunction function,
        ProgramFacts facts,
        SortedSet<ulong> constants,
        List<TypeRef> types,
        HashSet<TypeRef> seenTypes)
    {
        var fnIndex = facts.Code.EntryIndex(function.Entry);
        if (fnIndex >= 0)
        {
            foreach (var r in facts.Scan.Of(fnIndex))
            {
                if (facts.Usages.At(r.Target) is { } directUsage)
                    AddUsageType(directUsage.Usage, types, seenTypes);
                if (r.LoadedPointer(facts.Model.Image) is { } ptr && facts.Usages.At(ptr) is { } loadedUsage)
                    AddUsageType(loadedUsage.Usage, types, seenTypes);
            }
        }
        foreach (var block in function.Blocks)
        {
            foreach (var stmt in block.Statements)
            {
                foreach (var operand in ExprMap.Operands(stmt))
                {
                    foreach (var expr in ExprMap.Walk(operand))
                    {
                        if (expr is Const c && facts.Usages.At(c.Value) is { } usage)
                            AddUsageType(usage.Usage, types, seenTypes);

                        switch (expr)
                        {
                            case Compare(_, var left, Const rc) when !IsMappedImageAddress(rc.Value, facts):
                                AddConstantWithNeighbors(rc, constants);
                                AddRangeCombineConstant(left, rc, constants);
                                break;
                            case Compare(_, Const lc, var right) when !IsMappedImageAddress(lc.Value, facts):
                                AddConstantWithNeighbors(lc, constants);
                                AddRangeCombineConstant(right, lc, constants);
                                break;
                            case Flags(FlagKind.Sub or FlagKind.Add or FlagKind.Logic or FlagKind.LogicSetCarry, var left, Const rc, _)
                                when !IsMappedImageAddress(rc.Value, facts):
                                AddConstantWithNeighbors(rc, constants);
                                AddRangeCombineConstant(left, rc, constants);
                                break;
                            case Flags(FlagKind.Sub or FlagKind.Add or FlagKind.Logic or FlagKind.LogicSetCarry, Const lc, var right, _)
                                when right is not null && !IsMappedImageAddress(lc.Value, facts):
                                AddConstantWithNeighbors(lc, constants);
                                AddRangeCombineConstant(right, lc, constants);
                                break;
                            case Select(_, Const tc, Const fc, _):
                                if (!IsMappedImageAddress(tc.Value, facts)) AddConstantWithNeighbors(tc, constants);
                                if (!IsMappedImageAddress(fc.Value, facts)) AddConstantWithNeighbors(fc, constants);
                                break;
                            case Binary(BinOp.And or BinOp.Xor, _, Const mc, _) when mc.Width is > 1 and <= 64 && !IsMappedImageAddress(mc.Value, facts):
                                constants.Add(mc.Value);
                                constants.Add(unchecked(~mc.Value) & Expr.Mask(mc.Width));
                                break;
                        }
                    }
                }
            }
        }
    }

    private static bool IsMappedImageAddress(ulong value, ProgramFacts facts) =>
        value >= 0x10000 && facts.Model.Image.Resolve(value).Kind != Cpp2CS.Image.AddressKind.Unmapped;

    private static void AddConstantWithNeighbors(Const c, SortedSet<ulong> constants)
    {
        if (c.Width is <= 1 or > 64) return;
        var signed = c.Signed;
        foreach (var v in new[] { signed - 1, signed, signed + 1, -signed - 1, -signed, -signed + 1 })
            constants.Add(unchecked((ulong)v));
    }

    /// <summary>
    /// 识别编译器范围折叠形态 (x + c1) cmp c2（如 (c - 0xd800) &lt;= 0x3ff），
    /// 补出下界 -c1 与上界 (-c1) + c2 及其邻值。
    /// </summary>
    private static void AddRangeCombineConstant(Expr side, Const bound, SortedSet<ulong> constants)
    {
        if (side is Cpp2CS.Ir.Convert(_, var inner, _)) side = inner;
        if (side is not Binary { Op: BinOp.Add or BinOp.Sub, Right: Const offset } bin) return;
        if (offset.Width is <= 1 or > 64 || bound.Width is <= 1 or > 64) return;
        var baseVal = bin.Op == BinOp.Add ? unchecked(-offset.Signed) : offset.Signed;
        var hiVal = unchecked(baseVal + bound.Signed);
        foreach (var v in new[] { baseVal - 1, baseVal, baseVal + 1, hiVal - 1, hiVal, hiVal + 1 })
            constants.Add(unchecked((ulong)v));
    }

    private static void AddUsageType(Usage usage, List<TypeRef> types, HashSet<TypeRef> seen)
    {
        TypeRef? type = usage.Kind switch
        {
            UsageKind.TypeInfo or UsageKind.Il2CppType => usage.Value as TypeRef,
            UsageKind.MethodDef or UsageKind.MethodRef => (usage.Value as MethodRef)?.DeclaringType,
            UsageKind.FieldInfo => (usage.Value as FieldRef)?.DeclaringType,
            _ => null,
        };
        if (type is not null && IsClosedUsable(type) && seen.Add(type))
            types.Add(type);
    }

    private static bool IsClosedUsable(TypeRef type) => type switch
    {
        GenericParameterRef => false,
        DefinitionRef d => !FieldLayouts.IsFullyShared(d) && d.Arguments.All(IsClosedUsable),
        ArrayRef a => IsClosedUsable(a.Element),
        PointerRef p => IsClosedUsable(p.Element),
        ByRefRef r => IsClosedUsable(r.Element),
        _ => true,
    };
}
