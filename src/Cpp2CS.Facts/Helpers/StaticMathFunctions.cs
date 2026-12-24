using Cpp2CS.Image;
using Cpp2CS.Ir;
using Cpp2CS.Machine.Flow;
using Cpp2CS.Machine.Ssa;

namespace Cpp2CS.Facts;

/// <summary>
/// 静态链接进映像的 C 数学函数，按运行库自己写下的函数名认。UCRT 的数学函数遇到无穷、NaN 或结果溢出时转到各自的报错出口，
/// 出口把函数名（_exception.name）交给全库共用的报错函数。算法、系数表和 CPU 分派因版本而异，不参与判断。
/// 不会认错的依据：只看必须做浮点运算才能算出的函数。它们的出口自己不做浮点运算，算不出函数值，只能是某个函数的附属部分，
/// 它报的名字就是直接转到它的那个函数的名字。自己带着报错代码的函数有浮点运算，不算出口，调用它的函数不会得到它的名字；
/// 它自己只报一个名字时，那就是它自己：报错函数只有数学库调用，每个函数都报自己的名字。
/// 取整、取绝对值、拆合指数只靠位运算就能算完，整个函数可以像出口一样没有浮点运算，这时名字会落到调用者身上，因此不认。
/// </summary>
internal sealed class StaticMathFunctions
{
    /// <summary>报错函数至少为几个不同的数学函数服务，才当作运行库共用的那一个。</summary>
    private const int SharedNames = 3;

    private readonly ICodeMap map;
    private readonly ICodeScan scan;
    private readonly CfgBuilder cfg;
    private readonly ConservativeCallModel calls;

    private StaticMathFunctions(IMachine machine, ICodeMap map, ICodeScan scan)
    {
        (this.map, this.scan) = (map, scan);
        cfg = new(machine, map);
        calls = new(machine.Convention);
    }

    /// <summary>补上没有身份的调用目标中的数学函数。内部调用的实现由登记的方法指名，不在这里认。</summary>
    public static IHelperDirectory Name(IMachine machine, ICodeMap map, ICodeScan scan, IHelperDirectory helpers, InternalCallImplementations internalCalls)
    {
        var functions = new StaticMathFunctions(machine, map, scan);
        var (exits, reporting) = functions.Exits();
        var named = helpers.Helpers.Values.Where(h => h.Kind == HelperKind.Unknown && !internalCalls.Contains(h.Address))
            .Select(h => (Helper: h, Name: functions.NameOf(h.Address, exits, reporting))).Where(p => p.Name is not null)
            .Select(p => p.Helper with { Kind = HelperKind.Import, Detail = p.Name, Evidence = $"以 {p.Name} 为名报错" }).ToArray();
        return HelperDirectory.Named(helpers, named);
    }

    /// <summary>只报一个名字的函数及它报出的名字：自己没有浮点运算的是出口，有的是数学函数本身。</summary>
    private (Dictionary<ulong, string> Exits, Dictionary<ulong, string> Reporting) Exits()
    {
        var reports = new List<(ulong Entry, string Name, ulong Handler)>();
        for (var i = 0; i < map.Functions.Count; i++)
            if (map.Functions[i] is { Region: CodeRegion.Runtime } function && scan.Of(i).ToArray().Any(r => r.Kind == RefKind.Address && MathName(r.Target) is not null))
                reports.AddRange(Reports(function.Start).Select(r => (function.Start, r.Name, r.Handler)));
        var shared = reports.GroupBy(r => r.Handler).Where(g => g.Select(r => r.Name).Distinct().Count() >= SharedNames).Select(g => g.Key).ToHashSet();
        var named = reports.Where(r => shared.Contains(r.Handler)).GroupBy(r => r.Entry)
            .Where(g => g.Select(r => r.Name).Distinct().Count() == 1).ToLookup(g => Computes(g.Key), g => (Entry: g.Key, g.First().Name));
        return (named[false].ToDictionary(g => g.Entry, g => g.Name), named[true].ToDictionary(g => g.Entry, g => g.Name));
    }

    private string? MathName(ulong address) => ImageStrings.CString(map.Image, address) is { } name && NeedsFloat(name) ? name : null;

    /// <summary>C 数学库里函数体必然带浮点运算的函数。余数与平方根也能只用整数运算算出，但 UCRT 没有这样实现。</summary>
    private static bool NeedsFloat(string name) => MathImportSignature.Find(name) is { } signature && (signature.Single ? name[..^1] : name)
        is "sin" or "cos" or "tan" or "asin" or "acos" or "atan" or "atan2" or "exp" or "exp2" or "log" or "log2" or "log10" or "pow" or "sqrt" or "cbrt" or "hypot" or "fmod";

    /// <summary>函数里第一个实参是数学函数名的直接调用。</summary>
    private IEnumerable<(string Name, ulong Handler)> Reports(ulong entry)
    {
        var function = cfg.Build(entry);
        if (function.Problems.Count > 0) return [];
        var (dominators, convention) = (Dominators.Compute(function), cfg.Machine.Convention);
        SsaBuilder.PrepareCalls(function, calls, null, convention.StackPointer);
        SsaBuilder.Build(function, dominators, s => s.Bank is Bank.Gpr or Bank.Vec or Bank.Flags or Bank.Temp, calls, convention.StackPointer);
        Propagate.Run(function, dominators, convention.StackPointer);
        return function.Blocks.SelectMany(b => b.Statements).OfType<Call>()
            .Where(c => c is { Kind: CallKind.Direct, Target: Const })
            .Select(c => (Name: c.ArgumentIndex(convention.IntegerArguments[0]) is >= 0 and var i && c.Arguments[i] is Const name ? MathName(name.Value) : null, ((Const)c.Target).Value))
            .Where(r => r.Name is not null).Select(r => (r.Name!, r.Value)).ToArray();
    }

    /// <summary>函数里可能有浮点运算：不认识的指令（如 FMA 版本里的）也算。传送和比较不算。</summary>
    private bool Computes(ulong entry) => cfg.Build(entry).Blocks.SelectMany(b => b.Statements).Any(s => s is Opaque
        || ExprMap.Operands(s).SelectMany(ExprMap.Walk).Any(e => e is Intrinsic or Binary { Op: >= BinOp.FAdd } or Unary { Op: >= UnOp.FSqrt }));

    /// <summary>函数自己报出的、与直接转到的报错出口报出的唯一名字，函数自己可能有浮点运算才算（出口没有）。目标不是函数入口时为 null。</summary>
    private string? NameOf(ulong entry, Dictionary<ulong, string> exits, Dictionary<ulong, string> reporting)
    {
        var index = map.EntryIndex(entry);
        if (index < 0 || map.Functions[index].Region != CodeRegion.Runtime) return null;
        var names = new HashSet<string>();
        if (reporting.TryGetValue(entry, out var own)) names.Add(own);
        foreach (var reference in scan.Of(index))
            if (reference.Kind is RefKind.Call or RefKind.TailCall && exits.TryGetValue(reference.Target, out var name)) names.Add(name);
        return names.Count == 1 && Computes(entry) ? names.Single() : null;
    }
}
