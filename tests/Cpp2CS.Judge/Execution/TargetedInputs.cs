using System.Reflection;
using Cpp2CS.Facts;
using Cpp2CS.Ir;
using Cpp2CS.Model;
using Cpp2CS.Runtime;

namespace Cpp2CS.Judge.Execution;

/// <summary>单组定向补跑输入的取值覆盖；为空时沿用基础输入的全部默认取法。</summary>
internal sealed record InputOverrides(
    bool ForceUninitializedClasses = false,
    string? NullArgKey = null,
    int? ForcedSequenceLength = null,
    string? TargetKey = null,
    ulong? ForcedIntValue = null,
    ulong? ForcedFloatBits = null,
    ulong? ForcedDoubleBits = null,
    bool ArgOnly = true,
    bool ForceReturnNull = false,
    bool ForceReturnNonNull = false,
    int? ForcedNullReturnOrdinal = null,
    ulong? ForcedReturnIntValue = null,
    ulong? ForcedReturnFloatBits = null,
    ulong? ForcedReturnDoubleBits = null,
    int MaxReturnOrdinal = 8,
    string? ReceiverTypeKey = null,
    DefinitionRef? ForcedReceiverType = null);

/// <summary>一组定向补跑规格：所属类别标签与对应的输入覆盖。</summary>
internal sealed record TargetedCase(string Category, InputOverrides Overrides);

/// <summary>从原生代码与元数据提取的静态分析结果，可在重跑间复用且不依赖恢复出的 CIL。</summary>
internal sealed record NativeMethodAnalysis(
    Hints Hints,
    IReadOnlyList<ulong> ClassInitSites,
    IReadOnlyList<NativeBlockConstants> BlockConstants,
    IReadOnlyList<ulong> BitMasks,
    IReadOnlyList<uint> Float32Constants,
    IReadOnlyList<ulong> Float64Constants,
    bool HasManagedCalls,
    bool HasFloatCompare,
    bool HasVirtualOrInterfaceDispatch);

/// <summary>原生基本块内的比较常量及其控制流出口地址，用于按原生未覆盖边排定优先级。</summary>
internal sealed record NativeBlockConstants(
    ulong BlockStart,
    ulong[] Successors,
    ulong[] ExactConstants,
    ulong[] NeighborConstants);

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
/// 覆盖率不满时的定向补跑输入规划器：仅读取原生机器码提升结果、原生覆盖集与元数据事实，不接触恢复出的 CIL。
/// </summary>
internal static class TargetedInputs
{
    public const string ClassInitCategory = "classinit";
    public const string NullArgCategory = "null-arg";
    public const string LongSequenceCategory = "long-seq";
    public const string BoundaryCategory = "boundary";
    public const string ReturnValueCategory = "return-val";
    public const string ReceiverTypeCategory = "receiver-type";

    private const int ClassInitBudget = 24;
    private const int NullArgBudget = 12;
    private const int LongSeqBudget = 8;
    private const int ReturnValBudget = 24;
    private const int ReceiverTypeBudget = 16;
    private static readonly int[] SequenceLengths = [4, 8, 16, 17];

    /// <summary>
    /// 从原生代码与元数据提取比较常量、浮点常量、元数据槽位类型与运行时检查站点。
    /// 仅使用原生指令提升器与 ProgramFacts，不读取恢复结果或 CIL 方法体。
    /// </summary>
    public static NativeMethodAnalysis AnalyzeNative(NativeMachine machine, ProgramFacts facts, ulong entry)
    {
        var raw = machine.LiftNative(entry, simplify: false);
        var simplified = machine.LiftNative(entry, simplify: true);

        var classInitSites = new SortedSet<ulong>();
        CollectClassInitSites(raw.Function, facts, classInitSites);
        CollectClassInitSites(simplified.Function, facts, classInitSites);

        var constants = new SortedSet<ulong>();
        var types = new List<TypeRef>();
        var seenTypes = new HashSet<TypeRef>();
        var blockConstants = new List<NativeBlockConstants>();
        var bitMasks = new List<ulong>();
        var seenMasks = new HashSet<ulong>();
        var float32 = new List<uint>();
        var seenF32 = new HashSet<uint>();
        var float64 = new List<ulong>();
        var seenF64 = new HashSet<ulong>();

        var hasFloatCompare = false;
        CollectUsageTypesFromScan(facts, entry, types, seenTypes);
        CollectFromFunction(simplified.Function, facts, constants, types, seenTypes, blockConstants, bitMasks, seenMasks, float32, seenF32, float64, seenF64, ref hasFloatCompare);
        CollectFromFunction(raw.Function, facts, constants, types, seenTypes, null, bitMasks, seenMasks, float32, seenF32, float64, seenF64, ref hasFloatCompare);

        var hasManagedCalls = HasNativeManagedCalls(facts, entry, simplified.Function);
        var hasVirtualOrInterfaceDispatch = HasNativeVirtualOrInterfaceDispatch(facts, entry, simplified.Function);

        return new NativeMethodAnalysis(
            // 机器码用到的值类型也给装箱输入：写出的方法体漏了拆箱时，只看它自己就看不出少了什么。
            new Hints(constants.ToArray(), types) { Boxed = Hints.Boxable(types) },
            classInitSites.ToArray(),
            blockConstants,
            bitMasks,
            float32,
            float64,
            hasManagedCalls,
            hasFloatCompare,
            hasVirtualOrInterfaceDispatch);
    }

    public static TargetedPlan Plan(
        NativeMethodAnalysis analysis,
        WorldIndex index,
        MethodRef tested,
        NativeAbiSignature signature,
        HashSet<(ulong Address, uint Size)> covered,
        int maxExtraCases)
    {
        if (maxExtraCases <= 0) return new TargetedPlan(analysis.Hints, [], analysis.ClassInitSites);
        var cases = new List<TargetedCase>();

        // （一）规则允许未初始化的类全部未初始化（仅当存在未覆盖的原生 ClassInit 站点时启用）
        if (analysis.ClassInitSites.Any(site => !TargetedPlan.IsCovered(site, covered)))
        {
            var count = Math.Min(ClassInitBudget, maxExtraCases - cases.Count);
            for (var i = 0; i < count; i++)
                cases.Add(new TargetedCase(ClassInitCategory, new InputOverrides(ForceUninitializedClasses: true)));
        }

        var argTypes = StructAbi.ArgumentTypes(tested);
        var firstParam = signature.This is not null ? 1 : 0;

        // （二）除 this 以外的引用实参逐个为空
        var refArgKeys = new List<string>();
        for (var pos = firstParam; pos < argTypes.Length; pos++)
        {
            var t = argTypes[pos] is ByRefRef b ? b.Element : argTypes[pos];
            if (ManagedTypes.IsReferenceType(t))
                refArgKeys.Add($"arg{pos}");
        }
        if (refArgKeys.Count > 0 && cases.Count < maxExtraCases)
        {
            var added = 0;
            for (var pass = 0; pass < 2 && added < NullArgBudget && cases.Count < maxExtraCases; pass++)
            {
                foreach (var key in refArgKeys)
                {
                    if (added >= NullArgBudget || cases.Count >= maxExtraCases) break;
                    cases.Add(new TargetedCase(NullArgCategory, new InputOverrides(NullArgKey: key)));
                    added++;
                }
            }
        }

        // （三）数组和字符串取更长的长度（4、8、16、17）
        if (cases.Count < maxExtraCases && MayUseSequence(argTypes, analysis, index))
        {
            var added = 0;
            for (var pass = 0; pass < 2 && added < LongSeqBudget && cases.Count < maxExtraCases; pass++)
            {
                foreach (var len in SequenceLengths)
                {
                    if (added >= LongSeqBudget || cases.Count >= maxExtraCases) break;
                    cases.Add(new TargetedCase(LongSequenceCategory, new InputOverrides(ForcedSequenceLength: len)));
                    added++;
                }
            }
        }

        // 预留给第（五）（六）类的名额，避免边界值耗尽全部 96 组预算；不适用时名额全留给第（四）类。
        var receiverPlans = analysis.HasVirtualOrInterfaceDispatch
            ? CollectReceiverTypePlans(argTypes, signature, analysis, index)
            : [];
        var reserveReturn = analysis.HasManagedCalls ? 20 : 0;
        var reserveReceiver = receiverPlans.Count > 0 ? Math.Min(ReceiverTypeBudget, receiverPlans.Sum(p => p.Candidates.Count)) : 0;
        var boundaryLimit = Math.Max(cases.Count, maxExtraCases - reserveReturn - reserveReceiver);

        // （四）整数实参取原生比较常量及邻值、类型边界值；浮点取 NaN、无穷、正负零及原生浮点常量
        if (cases.Count < boundaryLimit)
            AddBoundaryCases(cases, analysis, index, tested, signature, argTypes, firstParam, covered, boundaryLimit);

        // （五）被调方法的返回值取空、0、1、边界值与未覆盖分支比较常量
        if (analysis.HasManagedCalls && cases.Count < maxExtraCases)
        {
            var returnLimit = Math.Min(maxExtraCases - reserveReceiver, cases.Count + ReturnValBudget);
            AddReturnValueCases(cases, analysis, covered, Math.Max(cases.Count, returnLimit));
        }

        // （六）接口调用和虚调用的接收者换一个实现类型（仅更换 World.Object 所选具体实现类型，不改世界建模）
        if (receiverPlans.Count > 0 && cases.Count < maxExtraCases)
            AddReceiverTypeCases(cases, receiverPlans, Math.Min(maxExtraCases, cases.Count + ReceiverTypeBudget));

        return new TargetedPlan(analysis.Hints, cases, analysis.ClassInitSites);
    }

    private sealed record ScalarTarget(string Key, TypeRef Type, TypeKind Kind, bool IsThis);

    private static void AddBoundaryCases(
        List<TargetedCase> cases,
        NativeMethodAnalysis analysis,
        WorldIndex index,
        MethodRef tested,
        NativeAbiSignature signature,
        TypeRef[] argTypes,
        int firstParam,
        HashSet<(ulong Address, uint Size)> covered,
        int maxExtraCases)
    {
        var intTargets = new List<ScalarTarget>();
        var floatTargets = new List<ScalarTarget>();
        var doubleTargets = new List<ScalarTarget>();

        // 收集值类型 this 与各普通实参的标量/结构体叶子键
        for (var pos = 0; pos < argTypes.Length; pos++)
        {
            var isThis = pos == 0 && signature.This is not null;
            var rawType = argTypes[pos];
            if (isThis)
            {
                if (rawType is not ByRefRef byRef) continue;
                CollectScalarTargets("this", byRef.Element, isThis: true, index, intTargets, floatTargets, doubleTargets);
            }
            else
            {
                var elem = rawType is ByRefRef byRef ? byRef.Element : rawType;
                CollectScalarTargets($"arg{pos}", elem, isThis: false, index, intTargets, floatTargets, doubleTargets);
            }
        }

        var isValueTypeThis = signature.This is not null && argTypes.Length > 0 && argTypes[0] is ByRefRef;

        // 浮点与双精度边界值：NaN、+Inf、-Inf、+0.0、-0.0 以及原生常量
        if (floatTargets.Count > 0 && cases.Count < maxExtraCases)
        {
            var specials = new List<uint>
            {
                BitConverter.SingleToUInt32Bits(float.NaN),
                BitConverter.SingleToUInt32Bits(float.PositiveInfinity),
                BitConverter.SingleToUInt32Bits(float.NegativeInfinity),
                BitConverter.SingleToUInt32Bits(0.0f),
                BitConverter.SingleToUInt32Bits(-0.0f),
            };
            foreach (var c in analysis.Float32Constants)
                if (!specials.Contains(c)) specials.Add(c);
            AddFloatBoundaryCases(cases, floatTargets, specials.Select(v => (ulong)v).ToList(), isDouble: false, isValueTypeThis, maxExtraCases);
        }

        if (doubleTargets.Count > 0 && cases.Count < maxExtraCases)
        {
            var specials = new List<ulong>
            {
                BitConverter.DoubleToUInt64Bits(double.NaN),
                BitConverter.DoubleToUInt64Bits(double.PositiveInfinity),
                BitConverter.DoubleToUInt64Bits(double.NegativeInfinity),
                BitConverter.DoubleToUInt64Bits(0.0d),
                BitConverter.DoubleToUInt64Bits(-0.0d),
            };
            foreach (var c in analysis.Float64Constants)
                if (!specials.Contains(c)) specials.Add(c);
            AddFloatBoundaryCases(cases, doubleTargets, specials, isDouble: true, isValueTypeThis, maxExtraCases);
        }

        // 整数（含枚举、字符、bool、原生整数）实参的原生比较常量与类型边界
        if (intTargets.Count > 0 && cases.Count < maxExtraCases)
        {
            var prioritized = BuildPrioritizedIntValues(analysis, intTargets, index, covered);
            if (prioritized.Count == 0) return;

            if (intTargets.Count == 1)
            {
                var target = intTargets[0];
                foreach (var value in prioritized)
                {
                    if (cases.Count >= maxExtraCases) break;
                    cases.Add(new TargetedCase(BoundaryCategory, new InputOverrides(TargetKey: target.Key, ForcedIntValue: value)));
                }
            }
            else
            {
                // 多整数实参/结构体叶子：先逐个参数试最高优先级值（未覆盖分支常量 + 关键边界），再轮转其余候选
                var maxPerSlot = Math.Min(prioritized.Count, 8);
                for (var vi = 0; vi < maxPerSlot && cases.Count < maxExtraCases; vi++)
                {
                    var val = prioritized[vi];
                    // 先对首个非 this 参数（若有）和其他参数逐一单独覆盖
                    foreach (var target in intTargets)
                    {
                        if (cases.Count >= maxExtraCases) break;
                        cases.Add(new TargetedCase(BoundaryCategory, new InputOverrides(TargetKey: target.Key, ForcedIntValue: val)));
                    }
                }
                // 全体实参统一取典型边界（如全 0、全 -1、全 MaxValue），覆盖相等/除零/溢出路径
                ulong[] broadcast = [0UL, 1UL, ulong.MaxValue, 0x7FFF_FFFFUL, 0x8000_0000UL];
                foreach (var val in broadcast)
                {
                    if (cases.Count >= maxExtraCases) break;
                    cases.Add(new TargetedCase(BoundaryCategory, new InputOverrides(ForcedIntValue: val, ArgOnly: !isValueTypeThis)));
                }
                // 剩余未试完的高优先级常量轮流放到非 this 整数实参上
                var nonThis = intTargets.Where(t => !t.IsThis).ToList();
                var pool = nonThis.Count > 0 ? nonThis : intTargets;
                for (var vi = maxPerSlot; vi < prioritized.Count && cases.Count < maxExtraCases; vi++)
                {
                    var target = pool[vi % pool.Count];
                    cases.Add(new TargetedCase(BoundaryCategory, new InputOverrides(TargetKey: target.Key, ForcedIntValue: prioritized[vi])));
                }
            }
        }
    }

    private static void AddFloatBoundaryCases(
        List<TargetedCase> cases,
        List<ScalarTarget> targets,
        List<ulong> values,
        bool isDouble,
        bool isValueTypeThis,
        int maxExtraCases)
    {
        var nonThis = targets.Where(t => !t.IsThis).ToList();
        var hasThisAndArg = isValueTypeThis && nonThis.Count > 0 && nonThis.Count < targets.Count;
        foreach (var bits in values)
        {
            if (cases.Count >= maxExtraCases) break;
            if (targets.Count == 1)
            {
                cases.Add(new TargetedCase(BoundaryCategory, isDouble
                    ? new InputOverrides(TargetKey: targets[0].Key, ForcedDoubleBits: bits)
                    : new InputOverrides(TargetKey: targets[0].Key, ForcedFloatBits: bits)));
            }
            else
            {
                // 全部实参浮点槽置为该边界值（覆盖双 NaN / 双无穷 / 双零）
                cases.Add(new TargetedCase(BoundaryCategory, isDouble
                    ? new InputOverrides(ForcedDoubleBits: bits, ArgOnly: !isValueTypeThis)
                    : new InputOverrides(ForcedFloatBits: bits, ArgOnly: !isValueTypeThis)));
                // 若存在值类型 this 与其他实参，对 NaN/无穷单独只改非 this 实参，覆盖单侧无序比较（如 Equals）
                if (hasThisAndArg && cases.Count < maxExtraCases && values.IndexOf(bits) < 3)
                {
                    cases.Add(new TargetedCase(BoundaryCategory, isDouble
                        ? new InputOverrides(ForcedDoubleBits: bits, ArgOnly: true)
                        : new InputOverrides(ForcedFloatBits: bits, ArgOnly: true)));
                }
            }
        }
    }

    private static List<ulong> BuildPrioritizedIntValues(
        NativeMethodAnalysis analysis,
        List<ScalarTarget> targets,
        WorldIndex index,
        HashSet<(ulong Address, uint Size)> covered)
    {
        var result = new List<ulong>();
        var seen = new HashSet<ulong>();
        void Add(ulong v)
        {
            if (seen.Add(v)) result.Add(v);
        }

        // 1. 优先：原生控制流中通往未覆盖块的分支比较精确常量
        var borderExact = new List<ulong>();
        var borderNeighbor = new List<ulong>();
        var otherExact = new List<ulong>();
        var otherNeighbor = new List<ulong>();

        foreach (var bc in analysis.BlockConstants)
        {
            var isBorder = !TargetedPlan.IsCovered(bc.BlockStart, covered)
                || bc.Successors.Any(s => !TargetedPlan.IsCovered(s, covered));
            if (isBorder)
            {
                borderExact.AddRange(bc.ExactConstants);
                borderNeighbor.AddRange(bc.NeighborConstants);
            }
            else
            {
                otherExact.AddRange(bc.ExactConstants);
                otherNeighbor.AddRange(bc.NeighborConstants);
            }
        }

        foreach (var v in borderExact) Add(v);

        // 2. 高位掩码与未覆盖分支常量的组合（如 DateTime.FromBinary 同时测高位标志与数值区间）
        foreach (var mask in analysis.BitMasks)
        {
            if (mask == 0 || (mask & (mask - 1)) != 0 && mask < (1UL << 60)) continue;
            foreach (var v in borderExact.Concat(otherExact).Take(8))
                Add(mask | v);
        }

        foreach (var v in borderNeighbor) Add(v);

        // 3. 参数类型的标准边界值与枚举成员常量
        foreach (var target in targets)
        {
            if (target.Kind == TypeKind.Bool)
            {
                Add(0);
                Add(1);
                continue;
            }
            var bits = target.Kind == TypeKind.Pointer ? 64 : index.Types.Bits(target.Type);
            if (bits is <= 0 or > 64) continue;
            var mask = Expr.Mask(bits);
            Add(0);
            Add(1);
            Add(mask); // -1 / MaxValue (unsigned)
            Add(1UL << (bits - 1)); // MinValue (signed)
            Add((1UL << (bits - 1)) - 1); // MaxValue (signed)
            if (target.Type is DefinitionRef { Definition: var def } && ManagedTypes.Underlying(target.Type) != target.Type)
            {
                foreach (var field in def.Fields)
                {
                    if (!field.IsStatic || field.Constant is null) continue;
                    var raw = field.Constant switch
                    {
                        ulong u => u,
                        uint u => u,
                        ushort u => u,
                        byte u => u,
                        char u => u,
                        var c => unchecked((ulong)System.Convert.ToInt64(c)),
                    };
                    Add(raw & mask);
                }
            }
        }

        // 4. 其余已覆盖块的原生比较常量及其邻值
        foreach (var v in otherExact) Add(v);
        foreach (var v in otherNeighbor) Add(v);

        // 5. 若有掩码常量自身（如位测试）也纳入
        foreach (var mask in analysis.BitMasks) Add(mask);

        return result;
    }

    private static void CollectScalarTargets(
        string key,
        TypeRef type,
        bool isThis,
        WorldIndex index,
        List<ScalarTarget> ints,
        List<ScalarTarget> floats,
        List<ScalarTarget> doubles)
    {
        if (index.Types.Kind(type) is not { } kind) return;
        switch (kind)
        {
            case TypeKind.Int or TypeKind.Bool:
                ints.Add(new ScalarTarget(key, type, kind, isThis));
                break;
            case TypeKind.Pointer when type is not PointerRef and not ByRefRef:
                ints.Add(new ScalarTarget(key, type, kind, isThis));
                break;
            case TypeKind.Float:
                floats.Add(new ScalarTarget(key, type, kind, isThis));
                break;
            case TypeKind.Double:
                doubles.Add(new ScalarTarget(key, type, kind, isThis));
                break;
            case TypeKind.Struct:
                try
                {
                    foreach (var leaf in index.StructAbi.Classifier.Leaves(type))
                    {
                        var leafKey = leaf.Path.Length == 0 ? key : $"{key}.{leaf.Path}";
                        if (index.Types.Kind(leaf.Type) is not { } lk) continue;
                        if (lk is TypeKind.Int or TypeKind.Bool || (lk == TypeKind.Pointer && leaf.Type is not PointerRef and not ByRefRef))
                            ints.Add(new ScalarTarget(leafKey, leaf.Type, lk, isThis));
                        else if (lk == TypeKind.Float)
                            floats.Add(new ScalarTarget(leafKey, leaf.Type, lk, isThis));
                        else if (lk == TypeKind.Double)
                            doubles.Add(new ScalarTarget(leafKey, leaf.Type, lk, isThis));
                    }
                }
                catch (NotSupportedException) { }
                break;
        }
    }

    private static bool MayUseSequence(TypeRef[] argTypes, NativeMethodAnalysis analysis, WorldIndex index)
    {
        var visiting = new HashSet<TypeRef>();
        foreach (var t in argTypes)
        {
            var elem = t is ByRefRef b ? b.Element : t;
            if (MayContainSequence(elem, index, 0, visiting)) return true;
        }
        foreach (var t in analysis.Hints.Types)
            if (t.Equals(index.Types.String) || t is ArrayRef { IsVector: true }) return true;
        return analysis.HasManagedCalls;
    }

    private static bool MayContainSequence(TypeRef type, WorldIndex index, int depth, HashSet<TypeRef> visiting)
    {
        if (type.Equals(index.Types.String) || type is ArrayRef { IsVector: true }) return true;
        if (depth >= 2) return false;
        if (type.Equals(index.Types.Object)) return true;
        if (type is not DefinitionRef d) return false;
        if (d.Definition.IsInterface || (d.Definition.Attributes & TypeAttributes.Abstract) != 0) return true;
        if (!visiting.Add(d)) return false;
        try
        {
            for (TypeRef? cur = d; cur is DefinitionRef c; cur = c.Definition.BaseType?.Substitute(c.Arguments, []))
            {
                if (index.Facts.Layouts.Of(c) is not { } layout) break;
                foreach (var slot in layout.Fields)
                {
                    var ft = slot.Type.Substitute(c.Arguments, []);
                    if (MayContainSequence(ft, index, depth + 1, visiting)) return true;
                }
            }
            return false;
        }
        finally
        {
            visiting.Remove(d);
        }
    }

    private sealed record ReceiverTypePlan(string Key, IReadOnlyList<DefinitionRef> Candidates);

    private static void AddReturnValueCases(
        List<TargetedCase> cases,
        NativeMethodAnalysis analysis,
        HashSet<(ulong Address, uint Size)> covered,
        int limit)
    {
        if (cases.Count >= limit) return;
        // 1. 引用返回值：全部为空、全部非空、以及前 k 次非空而第 k 次为空（覆盖串联的判空早退分支）
        cases.Add(new TargetedCase(ReturnValueCategory, new InputOverrides(ForceReturnNull: true)));
        if (cases.Count < limit)
            cases.Add(new TargetedCase(ReturnValueCategory, new InputOverrides(ForceReturnNonNull: true)));
        for (var nullOrdinal = 1; nullOrdinal <= 3 && cases.Count < limit; nullOrdinal++)
            cases.Add(new TargetedCase(ReturnValueCategory, new InputOverrides(ForcedNullReturnOrdinal: nullOrdinal)));

        // 2. 整数/布尔返回值：优先取 0、1、-1、原生未覆盖分支比较常量、位测试掩码，再取边界值与邻值
        var values = new List<(ulong Value, int MaxOrdinal)>();
        var seen = new HashSet<ulong>();
        void Add(ulong v, int maxOrdinal = 8)
        {
            if (seen.Add(v)) values.Add((v, maxOrdinal));
        }

        var borderExact = new List<ulong>();
        var borderNeighbor = new List<ulong>();
        foreach (var bc in analysis.BlockConstants)
        {
            var isBorder = !TargetedPlan.IsCovered(bc.BlockStart, covered)
                || bc.Successors.Any(s => !TargetedPlan.IsCovered(s, covered));
            if (!isBorder) continue;
            borderExact.AddRange(bc.ExactConstants);
            borderNeighbor.AddRange(bc.NeighborConstants);
        }

        Add(0UL);
        Add(1UL);
        Add(ulong.MaxValue); // -1
        foreach (var v in borderExact) Add(v);
        foreach (var mask in analysis.BitMasks) Add(mask);
        Add(2UL);
        Add(0x8000_0000UL, maxOrdinal: 2); // int.MinValue
        Add(0x7FFF_FFFFUL, maxOrdinal: 2); // int.MaxValue
        Add(1UL << 63, maxOrdinal: 2); // long.MinValue
        Add(long.MaxValue, maxOrdinal: 2);
        foreach (var v in borderNeighbor) Add(v);

        // 若原生代码含浮点比较，同时给浮点/双精度返回值安排 NaN、±Inf、±0.0
        if (analysis.HasFloatCompare)
        {
            (ulong F32, ulong F64)[] floatSpecials =
            [
                (BitConverter.SingleToUInt32Bits(float.NaN), BitConverter.DoubleToUInt64Bits(double.NaN)),
                (BitConverter.SingleToUInt32Bits(float.PositiveInfinity), BitConverter.DoubleToUInt64Bits(double.PositiveInfinity)),
                (BitConverter.SingleToUInt32Bits(float.NegativeInfinity), BitConverter.DoubleToUInt64Bits(double.NegativeInfinity)),
                (BitConverter.SingleToUInt32Bits(0.0f), BitConverter.DoubleToUInt64Bits(0.0d)),
                (BitConverter.SingleToUInt32Bits(-0.0f), BitConverter.DoubleToUInt64Bits(-0.0d)),
            ];
            foreach (var (f32, f64) in floatSpecials)
            {
                if (cases.Count >= limit) return;
                cases.Add(new TargetedCase(ReturnValueCategory, new InputOverrides(ForcedReturnFloatBits: f32, ForcedReturnDoubleBits: f64)));
            }
        }

        foreach (var (v, maxOrd) in values)
        {
            if (cases.Count >= limit) break;
            cases.Add(new TargetedCase(ReturnValueCategory, new InputOverrides(ForcedReturnIntValue: v, MaxReturnOrdinal: maxOrd)));
        }
    }

    private static List<ReceiverTypePlan> CollectReceiverTypePlans(
        TypeRef[] argTypes,
        NativeAbiSignature signature,
        NativeMethodAnalysis analysis,
        WorldIndex index)
    {
        var plans = new List<ReceiverTypePlan>();
        void CollectForSlot(string key, TypeRef declared)
        {
            if (declared is not DefinitionRef d || d.Definition.IsValueType) return;
            if (!d.Definition.IsInterface && (d.Definition.Attributes & TypeAttributes.Sealed) != 0) return;

            var pool = new List<DefinitionRef>();
            var seen = new HashSet<DefinitionRef>();

            void AddIfValid(DefinitionRef cand)
            {
                if (!index.IsBuildable(cand) || !index.Types.IsAssignable(cand, d)) return;
                // 具体类接收者换用真子类；接口与抽象类允许枚举全部可合成实现类
                if (!d.Definition.IsInterface && (d.Definition.Attributes & TypeAttributes.Abstract) == 0 && cand.Equals(d)) return;
                if (seen.Add(cand)) pool.Add(cand);
            }

            // 1. 优先加入原生元数据槽位引用的具体候选（覆盖 isinst / 特定实现分派）
            foreach (var hintType in analysis.Hints.Types)
            {
                foreach (var hc in index.HintCandidates(d, hintType))
                    if (hc is DefinitionRef hd) AddIfValid(hd);
            }

            // 2. 枚举 WorldIndex 提供的候选实现类，对接口优先挑目标接口位于 InterfaceOffsets 非首项的实现
            var candidates = index.Candidates(d);
            if (d.Definition.IsInterface)
            {
                int InterfaceIndex(DefinitionRef c)
                {
                    var offs = c.Definition.InterfaceOffsets;
                    for (var i = 0; i < offs.Count; i++)
                        if (offs[i].Interface.Substitute(c.Arguments, []).Equals(d)) return i;
                    return -1;
                }
                foreach (var c in candidates.OrderByDescending(c => InterfaceIndex(c) > 0).ThenByDescending(c => c.Definition.InterfaceOffsets.Count))
                    AddIfValid(c);
            }
            else
            {
                foreach (var c in candidates)
                    AddIfValid(c);
            }

            if (d.Equals(index.Types.Object) || index.Types.IsAssignable(index.Types.String, d))
                AddIfValid(index.Types.String);

            if (pool.Count > 0)
                plans.Add(new ReceiverTypePlan(key, pool));
        }

        for (var pos = 0; pos < argTypes.Length; pos++)
        {
            var isThis = pos == 0 && signature.This is not null;
            var rawType = argTypes[pos];
            var declared = rawType is ByRefRef b ? b.Element : rawType;
            var key = isThis ? "this" : $"arg{pos}";
            CollectForSlot(key, declared);
        }

        // 若 this 为具体类或结构体，同时收集其直接接口/非密封引用字段（如 comparer、nextSink、stream），覆盖成员接收者上的虚/接口调用
        if (signature.This is not null && argTypes.Length > 0)
        {
            var thisType = argTypes[0] is ByRefRef tb ? tb.Element : argTypes[0];
            if (thisType is DefinitionRef td && !td.Definition.IsInterface && (td.Definition.Attributes & TypeAttributes.Abstract) == 0)
            {
                for (TypeRef? cur = td; cur is DefinitionRef c; cur = c.Definition.BaseType?.Substitute(c.Arguments, []))
                {
                    if (index.Facts.Layouts.Of(c) is not { } layout) break;
                    foreach (var slot in layout.Fields)
                    {
                        var ft = slot.Type.Substitute(c.Arguments, []);
                        CollectForSlot($"this.{slot.Field.Name}", ft);
                    }
                }
            }
        }

        return plans;
    }

    private static void AddReceiverTypeCases(
        List<TargetedCase> cases,
        List<ReceiverTypePlan> plans,
        int limit)
    {
        var maxDepth = plans.Max(p => p.Candidates.Count);
        for (var idx = 0; idx < maxDepth && cases.Count < limit; idx++)
        {
            foreach (var plan in plans)
            {
                if (cases.Count >= limit) break;
                if (idx >= plan.Candidates.Count) continue;
                cases.Add(new TargetedCase(ReceiverTypeCategory, new InputOverrides(
                    ReceiverTypeKey: plan.Key,
                    ForcedReceiverType: plan.Candidates[idx])));
            }
        }
    }

    private static bool HasNativeVirtualOrInterfaceDispatch(ProgramFacts facts, ulong entry, Cpp2CS.Machine.Flow.MachineFunction function)
    {
        var fnIndex = facts.Code.EntryIndex(entry);
        if (fnIndex >= 0)
        {
            if (facts.Scan.ShapeOf(fnIndex).IndirectCalls > 0) return true;
            foreach (var r in facts.Scan.Of(fnIndex))
            {
                if (r.Kind is RefKind.Call or RefKind.TailCall
                    && facts.Helpers.FrozenAt(r.Target)?.Kind is HelperKind.InterfaceLookup or HelperKind.IsInst or HelperKind.IsAssignableFrom)
                    return true;
            }
        }
        foreach (var block in function.Blocks)
            foreach (var stmt in block.Statements)
                if (stmt is Call c && (c.Kind is CallKind.Indirect or CallKind.TailIndirect
                    || c.Target is Const t && facts.Helpers.FrozenAt(t.Value)?.Kind is HelperKind.InterfaceLookup or HelperKind.IsInst or HelperKind.IsAssignableFrom))
                    return true;
        return false;
    }

    private static bool HasNativeManagedCalls(ProgramFacts facts, ulong entry, Cpp2CS.Machine.Flow.MachineFunction function)
    {
        var fnIndex = facts.Code.EntryIndex(entry);
        if (fnIndex >= 0)
        {
            if (facts.Scan.ShapeOf(fnIndex).IndirectCalls > 0) return true;
            foreach (var r in facts.Scan.Of(fnIndex))
            {
                if (r.Kind is RefKind.Call or RefKind.TailCall && facts.Helpers.FrozenAt(r.Target) is null)
                    return true;
            }
        }
        foreach (var block in function.Blocks)
            foreach (var stmt in block.Statements)
                if (stmt is Call c && (c.Kind is CallKind.Indirect or CallKind.TailIndirect
                    || c.Target is Const t && facts.Helpers.FrozenAt(t.Value) is null))
                    return true;
        return false;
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
                if (r.Kind is RefKind.Call or RefKind.TailCall && facts.Helpers.FrozenAt(r.Target)?.Kind == HelperKind.ClassInit)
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
                    if (facts.Helpers.FrozenAt(target.Value)?.Kind == HelperKind.ClassInit)
                    {
                        sites.Add(call.Address);
                        continue;
                    }
                    if (checkedHelpers.Add(target.Value)
                        && facts.Helpers.FrozenAt(target.Value) is null
                        && facts.Code.RegionOf(target.Value) is CodeRegion.Managed or CodeRegion.Runtime
                        && facts.Code.At(target.Value) is { Size: <= 128 } range && range.Start == target.Value
                        && !facts.EntriesAt(target.Value).Any()
                        && facts.Code.EntryIndex(range.Start) is var helperIndex and >= 0)
                    {
                        foreach (var reference in facts.Scan.Of(helperIndex))
                        {
                            if (reference.Kind is RefKind.Call or RefKind.TailCall
                                && facts.Helpers.FrozenAt(reference.Target)?.Kind == HelperKind.ClassInit)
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

    private static void CollectUsageTypesFromScan(ProgramFacts facts, ulong entry, List<TypeRef> types, HashSet<TypeRef> seenTypes)
    {
        var fnIndex = facts.Code.EntryIndex(entry);
        if (fnIndex < 0) return;
        foreach (var r in facts.Scan.Of(fnIndex))
        {
            if (facts.Usages.At(r.Target) is { } directUsage)
                AddUsageType(directUsage.Usage, types, seenTypes);
            if (r.LoadedPointer(facts.Model.Image) is { } ptr && facts.Usages.At(ptr) is { } loadedUsage)
                AddUsageType(loadedUsage.Usage, types, seenTypes);
        }
    }

    private static void CollectFromFunction(
        Cpp2CS.Machine.Flow.MachineFunction function,
        ProgramFacts facts,
        SortedSet<ulong> hintConstants,
        List<TypeRef> types,
        HashSet<TypeRef> seenTypes,
        List<NativeBlockConstants>? blockConstants,
        List<ulong> bitMasks,
        HashSet<ulong> seenMasks,
        List<uint> float32,
        HashSet<uint> seenF32,
        List<ulong> float64,
        HashSet<ulong> seenF64,
        ref bool hasFloatCompare)
    {
        var defs = new Dictionary<Variable, Expr>();
        foreach (var block in function.Blocks)
            foreach (var stmt in block.Statements)
                if (stmt is Define def)
                    defs[def.Target] = def.Value;

        foreach (var block in function.Blocks)
        {
            var exact = blockConstants is null ? null : new List<ulong>();
            var exactSeen = blockConstants is null ? null : new HashSet<ulong>();
            var neighbor = blockConstants is null ? null : new List<ulong>();
            var neighborSeen = blockConstants is null ? null : new HashSet<ulong>();

            void AddExact(ulong v)
            {
                if (exact is not null && exactSeen!.Add(v)) exact.Add(v);
            }
            void AddNeighbor(ulong v)
            {
                if (neighbor is not null && neighborSeen!.Add(v)) neighbor.Add(v);
            }
            void RecordConst(Const c)
            {
                if (c.Width is <= 1 or > 64) return;
                var signed = c.Signed;
                AddExact(unchecked((ulong)signed));
                AddNeighbor(unchecked((ulong)(signed - 1)));
                AddNeighbor(unchecked((ulong)(signed + 1)));
                AddNeighbor(unchecked((ulong)(-signed)));
                foreach (var v in new[] { signed - 1, signed, signed + 1, -signed - 1, -signed, -signed + 1 })
                    hintConstants.Add(unchecked((ulong)v));
            }
            void RecordRange(Expr side, Const bound)
            {
                if (bound.Width is <= 1 or > 64) return;
                // 沿原生 SSA 定义链反向剥离扩展、截断、窄掩码，识别范围折叠 (x + c1) cmp c2 与位移/位段比较 (x >> s) cmp c2
                ulong? narrowMask = null;
                var cur = side;
                for (var hops = 0; hops < 6; hops++)
                {
                    if (cur is Use u && defs.TryGetValue(u.Variable, out var defExpr))
                    {
                        cur = defExpr;
                        continue;
                    }
                    if (cur is Cpp2CS.Ir.Convert(_, var inner, _))
                    {
                        cur = inner;
                        continue;
                    }
                    if (cur is Binary(BinOp.And, var masked, Const m, _) && m.Value is 0xFFUL or 0xFFFFUL or 0xFFFF_FFFFUL)
                    {
                        narrowMask ??= m.Value;
                        cur = masked;
                        continue;
                    }
                    break;
                }

                if (cur is Binary { Op: BinOp.Add or BinOp.Sub, Right: Const offset } bin && offset.Width is > 1 and <= 64)
                {
                    var baseVal = bin.Op == BinOp.Add ? unchecked(-offset.Signed) : offset.Signed;
                    var hiVal = unchecked(baseVal + bound.Signed);
                    ulong MaskIfNarrow(long v) => narrowMask is { } nm ? unchecked((ulong)v) & nm : unchecked((ulong)v);
                    var b0 = MaskIfNarrow(baseVal);
                    var h0 = MaskIfNarrow(hiVal);
                    AddExact(b0);
                    AddExact(h0);
                    AddNeighbor(MaskIfNarrow(baseVal - 1));
                    AddNeighbor(MaskIfNarrow(baseVal + 1));
                    AddNeighbor(MaskIfNarrow(hiVal - 1));
                    AddNeighbor(MaskIfNarrow(hiVal + 1));
                    foreach (var v in new[] { MaskIfNarrow(baseVal - 1), b0, MaskIfNarrow(baseVal + 1), MaskIfNarrow(hiVal - 1), h0, MaskIfNarrow(hiVal + 1) })
                        hintConstants.Add(v);
                    return;
                }

                int? shift = cur switch
                {
                    Extract(_, var low, _) when low is > 0 and < 64 => low,
                    Binary(BinOp.LShr or BinOp.AShr, _, Const sc, _) when sc.Value is > 0 and < 64 => (int)sc.Value,
                    _ => null,
                };
                if (shift is { } s)
                {
                    var b0 = unchecked(bound.Value << s);
                    var b1 = unchecked((bound.Value + 1) << s);
                    var bm = bound.Value > 0 ? unchecked((bound.Value - 1) << s) : 0UL;
                    AddExact(b0);
                    AddExact(b1);
                    AddNeighbor(unchecked(b0 - 1));
                    AddNeighbor(unchecked(b1 - 1));
                    AddNeighbor(bm);
                    foreach (var v in new[] { bm, unchecked(b0 - 1), b0, unchecked(b1 - 1), b1 })
                        hintConstants.Add(v);
                }
            }
            void RecordFloatOperand(Expr e)
            {
                if (e is Load { Address: Const addr, Width: 32 } && ConstantAt(facts, addr.Value, 32) is { } f32)
                {
                    var bits = (uint)f32;
                    if (seenF32.Add(bits)) float32.Add(bits);
                }
                else if (e is Load { Address: Const addr64, Width: 64 } && ConstantAt(facts, addr64.Value, 64) is { } f64)
                {
                    if (seenF64.Add(f64)) float64.Add(f64);
                }
                else if (e is Const { Width: 32 } fc32)
                {
                    var bits = (uint)fc32.Value;
                    if (seenF32.Add(bits)) float32.Add(bits);
                }
                else if (e is Const { Width: 64 } fc64)
                {
                    if (seenF64.Add(fc64.Value)) float64.Add(fc64.Value);
                }
            }

            ulong[]? branchSuccessors = null;
            foreach (var stmt in block.Statements)
            {
                if (stmt is Branch br)
                    branchSuccessors = [br.Target, br.Fallthrough];

                foreach (var operand in ExprMap.Operands(stmt))
                {
                    foreach (var expr in ExprMap.Walk(operand))
                    {
                        if (expr is Const c && facts.Usages.At(c.Value) is { } usage)
                            AddUsageType(usage.Usage, types, seenTypes);

                        switch (expr)
                        {
                            case Compare(var cond, var left, var right) when IsFloatCompare(cond):
                                hasFloatCompare = true;
                                RecordFloatOperand(left);
                                RecordFloatOperand(right);
                                break;
                            case Flags(FlagKind.FloatCompare, var left, var right, _):
                                hasFloatCompare = true;
                                RecordFloatOperand(left);
                                if (right is not null) RecordFloatOperand(right);
                                break;
                            case Compare(_, var left, Const rc) when !IsMappedImageAddress(rc.Value, facts):
                                RecordConst(rc);
                                RecordRange(left, rc);
                                break;
                            case Compare(_, Const lc, var right) when !IsMappedImageAddress(lc.Value, facts):
                                RecordConst(lc);
                                RecordRange(right, lc);
                                break;
                            case Flags(FlagKind.Sub or FlagKind.Add or FlagKind.Logic, var left, Const rc, _)
                                when !IsMappedImageAddress(rc.Value, facts):
                                RecordConst(rc);
                                RecordRange(left, rc);
                                break;
                            case Flags(FlagKind.Sub or FlagKind.Add or FlagKind.Logic, Const lc, var right, _)
                                when right is not null && !IsMappedImageAddress(lc.Value, facts):
                                RecordConst(lc);
                                RecordRange(right, lc);
                                break;
                            case Select(_, Const tc, Const fc, _):
                                if (!IsMappedImageAddress(tc.Value, facts)) RecordConst(tc);
                                if (!IsMappedImageAddress(fc.Value, facts)) RecordConst(fc);
                                break;
                            case Binary(BinOp.And or BinOp.Xor, _, Const mc, _) when mc.Width is > 1 and <= 64 && !IsMappedImageAddress(mc.Value, facts):
                                hintConstants.Add(mc.Value);
                                hintConstants.Add(unchecked(~mc.Value) & Expr.Mask(mc.Width));
                                if (seenMasks.Add(mc.Value)) bitMasks.Add(mc.Value);
                                break;
                        }
                    }
                }
            }

            if (blockConstants is not null && (exact!.Count > 0 || neighbor!.Count > 0))
            {
                var succs = branchSuccessors ?? block.Successors.Select(s => s.Start).ToArray();
                blockConstants.Add(new NativeBlockConstants(block.Start, succs, exact.ToArray(), neighbor!.ToArray()));
            }
        }
    }

    private static bool IsFloatCompare(Cond cond) => cond is
        Cond.FEq or Cond.FNe or Cond.FLt or Cond.FLe or Cond.FGt or Cond.FGe
        or Cond.FUnordered or Cond.FOrdered
        or Cond.FUlt or Cond.FUle or Cond.FUgt or Cond.FUge or Cond.FUeq or Cond.FUne;

    private static bool IsMappedImageAddress(ulong value, ProgramFacts facts) =>
        value >= 0x10000 && facts.Model.Image.Resolve(value).Kind != Cpp2CS.Image.AddressKind.Unmapped;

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

    /// <summary>常量内存 address 处 width 位的值（含只经重定位写入的只读指针槽）；非常量内存返回 null。</summary>
    private static ulong? ConstantAt(ProgramFacts facts, ulong address, int width)
    {
        var image = facts.Model.Image;
        var got = image.Section(".got");
        if (got is not null && got.Contains(address))
            return width == 64 && (address & 7) == 0 ? image.RelocatedPointer(address) : null;
        if (width is not (8 or 16 or 32 or 64)) return null;
        foreach (var section in image.Sections.Where(s => (s.Flags & 1) == 0 && !s.Executable && s.Type == 1 && s.Name != ".got"))
        {
            if (!section.Contains(address) || address + (ulong)(width / 8) > section.Address + section.Size) continue;
            for (var a = address & ~7UL; a < address + (ulong)(width / 8); a += 8)
                if (image.RelocatedPointer(a) is not null) return null;
            var bytes = image.ReadUpTo(address, width / 8);
            if (bytes.Length != width / 8) return null;
            return width switch
            {
                8 => bytes[0],
                16 => System.Buffers.Binary.BinaryPrimitives.ReadUInt16LittleEndian(bytes),
                32 => System.Buffers.Binary.BinaryPrimitives.ReadUInt32LittleEndian(bytes),
                _ => System.Buffers.Binary.BinaryPrimitives.ReadUInt64LittleEndian(bytes),
            };
        }
        return null;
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
