using System.Text;
using System.Text.RegularExpressions;
using Mono.Cecil;

namespace Cpp2CS.Pipeline;

/// <summary>一个方法里没折回的一个成员：调用方引用不到它，也没有证明出它来自哪个引用得到的方法。</summary>
/// <param name="Member">被访问的成员，不带类型实参：同一个成员的各个实例算一个。</param>
/// <param name="Cause">内联证明失败的说法，见 <see cref="AccessReport.Causes"/>。</param>
/// <param name="Only">方法没有别的毛病：这个成员折回了，方法就能合法写出。</param>
public sealed record AccessFailure(ulong Entry, string Method, string Grade, string Member, string Cause, bool Only, string Reason);

/// <summary>
/// 没折回的访问按“被访问的成员 × 失败的说法”归类，不合法的与留了洞的都算。
/// 成员取自没过 ILVerify 的那条指令，留了洞的取自原因的文字；说法只看原因的文字。
/// </summary>
public static class AccessReport
{
    /// <summary>说法的代号，次序就是判断的次序。</summary>
    public static IReadOnlyDictionary<string, string> Causes { get; } = new Dictionary<string, string>
    {
        [Unrecorded] = "没有留下原因",
        ["P-BUD"] = "步数预算用尽",
        ["P-HOLE"] = "调用方的区域里另有没恢复的部分",
        ["P-NONE"] = "没有可作模板的方法",
        ["P-VAL"] = "替换之后复核不成立",
        ["P-LIVE"] = "出口之后还用到的值写不成调用之后的值",
        ["P-ARG"] = "实参或接收者没有确定、写不回调用之前",
        ["P-WR"] = "写入对不上或移不走",
        ["P-THR"] = "抛出对不上",
        ["P-EVT"] = "调用等事件对不上",
        ["P-ALI"] = "别名或内容不可判定",
        ["P-EXIT"] = "找不到区域的出口",
        ["P-LEAF"] = "写进引用不到的值类型字段，没有试过内联",
        ["P-OTH"] = "其他",
    };

    private const string Unrecorded = "P-?";

    private static readonly (Regex Pattern, string Code)[] Rules = new (string Pattern, string Code)[]
    {
        ("预算", "P-BUD"),
        ("未恢复的(值|语句)", "P-HOLE"),
        ("没有可作模板的方法|不能作模板|没有构造函数|没有原生代码", "P-NONE"),
        ("复核不成立", "P-VAL"),
        ("不能写成调用后的值|出口处活跃|返回值没有用到", "P-LIVE"),
        ("实参 \\d+ |接收者", "P-ARG"),
        ("模板写入|写入不同|写入不能移|多出的写入", "P-WR"),
        ("抛出", "P-THR"),
        ("对应|事件的操作数|绕回|返回值不同|分派方式", "P-EVT"),
        ("别名|不可判定|未定义", "P-ALI"),
        ("出口|没有覆盖|走不到", "P-EXIT"),
    }.Select(r => (new Regex(r.Pattern), r.Code)).ToArray();

    private static readonly Regex[] Members =
    [
        new("^内存 (?:静态)?字段 (.+?) (?:对调用方不可访问|不可直接写入|为只读字段)"),
        new("^内存 写入经过不可访问的值类型字段 ([^，]+)"),
        new("^内存 (?:调用|构造) (.+?) 对调用方不可访问"),
    ];
    private static readonly Regex Construction = new("^构造 (.+?) 的构造函数(?:整个内联了|被内联为 [^：]+)：(.*)");
    private static readonly Regex Arity = new(@"`\d+");
    private static readonly Regex Arguments = new(@"(?<=\w)<[^<>]*>");
    private static readonly Regex Failed = new(@"IL_([0-9a-f]+) (?:FieldAccess|MethodAccess|TypeAccess)\b");
    private const string Proof = "；内联证明：";

    /// <summary>原因说的是哪个成员、为什么没折回；说的不是访问时为 null。</summary>
    public static (string Member, string Cause)? Of(string reason)
    {
        if (Construction.Match(reason) is { Success: true } made) return ($"{Plain(made.Groups[1].Value)}..ctor", Cause(made.Groups[2].Value));
        if (Members.Select(m => m.Match(reason)).FirstOrDefault(m => m.Success) is not { } match) return null;
        var proof = reason.IndexOf(Proof, StringComparison.Ordinal);
        return (Plain(match.Groups[1].Value), proof >= 0 ? Cause(reason[(proof + Proof.Length)..]) : reason.Contains("结构体值按叶子组成") || reason.Contains("写入经过") ? "P-LEAF" : Unrecorded);
    }

    /// <summary>几个候选各有说法时取第一个：排在前面的走得最远。</summary>
    private static string Cause(string proof)
    {
        var first = proof.Split('；')[0];
        foreach (var (pattern, code) in Rules)
            if (pattern.IsMatch(first)) return code;
        return "P-OTH";
    }

    private static string Plain(string name)
    {
        name = Arity.Replace(name, "");
        // 类型实参可以嵌套，从里往外去掉。
        while (Arguments.IsMatch(name)) name = Arguments.Replace(name, "");
        return name;
    }

    private static string Name(object? operand) => operand switch
    {
        MemberReference { DeclaringType: { } owner } member => Plain($"{owner.GetElementType().FullName.Replace('/', '.')}.{member.Name}"),
        TypeReference type => Plain(type.GetElementType().FullName.Replace('/', '.')),
        _ => "?",
    };

    /// <param name="grade">只收 illegal 与 hole。</param>
    /// <param name="reason">不合法的给出 ILVerify 的说明。</param>
    /// <param name="body">写出的方法体。</param>
    internal static IReadOnlyList<AccessFailure> Collect(IEnumerable<MethodRecoveryResult> results, Func<MethodRecoveryResult, string> grade,
        Func<MethodRecoveryResult, string?> reason, Func<MethodRecoveryResult, bool> unwritten, Func<MethodRecoveryResult, MethodDefinition> body)
    {
        var failures = new List<AccessFailure>();
        foreach (var result in results)
            switch (grade(result))
            {
                case "illegal":
                    {
                        var text = reason(result) ?? "";
                        var offsets = Failed.Matches(text).Select(m => Convert.ToInt32(m.Groups[1].Value, 16)).ToHashSet();
                        if (offsets.Count == 0) break;
                        var recorded = result.Rules.Where(r => r.Detail is not null).Select(r => (r.Detail, Access: Of(r.Detail!))).Where(r => r.Access is not null).ToArray();
                        var members = body(result).Body.Instructions.Where(i => offsets.Contains(i.Offset)).Select(i => Name(i.Operand)).Distinct().ToArray();
                        var only = members.Length == 1 && RecoveryReasons.Of(true, [], null, text).All.SetEquals(["I-ACC"]);
                        foreach (var member in members)
                        {
                            var known = recorded.FirstOrDefault(r => r.Access!.Value.Member == member);
                            failures.Add(new(result.Entry, result.Method.ToString(), "illegal", member, known.Access?.Cause ?? Unrecorded, only, known.Detail ?? ""));
                        }
                        break;
                    }
                case "hole":
                    {
                        var holes = result.Holes.Where(h => !h.Derived).ToArray();
                        var accesses = holes.Select(h => (h.Reason, Access: Of(h.Reason))).ToArray();
                        var only = accesses.All(a => a.Access is not null) && accesses.Select(a => a.Access!.Value.Member).Distinct().Count() == 1 && !unwritten(result);
                        failures.AddRange(accesses.Where(a => a.Access is not null).DistinctBy(a => a.Access!.Value.Member)
                            .Select(a => new AccessFailure(result.Entry, result.Method.ToString(), "hole", a.Access!.Value.Member, a.Access.Value.Cause, only, a.Reason)));
                        break;
                    }
            }
        return failures;
    }

    internal static void Write(string output, IReadOnlyList<AccessFailure> failures, IReadOnlyDictionary<ulong, long> bytes) =>
        File.WriteAllLines(Path.Combine(output, "access.tsv"), failures.Select(f =>
            $"0x{f.Entry:x}\t{f.Method}\t{f.Grade}\t{bytes[f.Entry]}\t{f.Member}\t{f.Cause}\t{(f.Only ? "仅此" : "")}\t{f.Reason.Replace('\t', ' ').Replace('\n', ' ')}"));

    /// <summary>按说法、再按成员汇总。字节按入口去重；一个方法碰到几个成员时每一行都算，各行不能相加，“仅此”可以。</summary>
    public static string Summarize(IReadOnlyList<AccessFailure> failures, IReadOnlyDictionary<ulong, long> bytes, int members = 20)
    {
        (int Count, long Bytes) Size(IEnumerable<AccessFailure> rows) => rows.Select(r => r.Entry).Distinct().ToArray() is var entries ? (entries.Length, entries.Sum(e => bytes[e])) : default;
        string Row(IReadOnlyCollection<AccessFailure> rows)
        {
            var (all, only) = (Size(rows), Size(rows.Where(r => r.Only)));
            return $"  {all.Count,7} {all.Bytes,10} {only.Count,7} {only.Bytes,10}";
        }
        var report = new StringBuilder();
        report.AppendLine("没折回的访问（逐条见 access.tsv）：入口数 / 字节数 / 仅此入口数 / 仅此字节数 / 说法");
        report.AppendLine($"{Row(failures)}  合计");
        foreach (var group in failures.GroupBy(f => f.Cause).OrderByDescending(g => Size(g.Where(f => f.Only)).Bytes).ThenBy(g => g.Key, StringComparer.Ordinal))
            report.AppendLine($"{Row(group.ToArray())}  {group.Key} {Causes[group.Key]}");
        report.AppendLine($"按被访问的成员，“仅此”字节最多的 {members} 个：");
        foreach (var group in failures.GroupBy(f => f.Member).OrderByDescending(g => Size(g.Where(f => f.Only)).Bytes).ThenByDescending(g => Size(g).Bytes).ThenBy(g => g.Key, StringComparer.Ordinal).Take(members))
            report.AppendLine($"{Row(group.ToArray())}  {group.Key}  {string.Join(" ", group.GroupBy(f => f.Cause).OrderByDescending(c => c.Count()).ThenBy(c => c.Key, StringComparer.Ordinal).Select(c => $"{c.Key}×{c.Count()}"))}");
        return report.ToString();
    }
}
