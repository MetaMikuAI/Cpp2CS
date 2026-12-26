using System.Text.RegularExpressions;

namespace Cpp2CS.Pipeline;

/// <summary>
/// 把没写出的原因归成代号，各平台共用。规则按次序取第一个命中，只看原因的文字，不看方法名和地址。
/// 一个方法有一个主因和一组全部代号：不合法的取 ILVerify 类别，同时有几类时按 <see cref="Illegal"/> 的次序取第一类；
/// 有洞的取记录里第一个独立洞；没有独立洞的取写出失败的原因，再没有的取级别原因。
/// </summary>
public static class RecoveryReasons
{
    public static IReadOnlyDictionary<string, string> Names { get; } = new Dictionary<string, string>
    {
        ["I-ACC"] = "不合法：访问权限",
        ["I-PTR"] = "不合法：指针与引用混用",
        ["I-NUM"] = "不合法：该是数值的地方是指针或引用",
        ["I-INIT"] = "不合法：写只读字段",
        ["I-ADR"] = "不合法：取只读静态字段的地址",
        ["I-RET"] = "不合法：返回栈上地址",
        ["I-STK"] = "不合法：栈类型不符",
        ["I-OTH"] = "不合法：其他",
        ["M-FRW"] = "内存：写帧上位置，定不了型",
        ["M-FRR"] = "内存：读帧上位置，定不了型",
        ["M-HOME"] = "内存：入口 SP 之上",
        ["M-GLB"] = "内存：固定全局地址",
        ["M-RET"] = "内存：以调用返回的指针为基址",
        ["M-CLS"] = "内存：运行时类或静态区里的偏移",
        ["M-THIS"] = "内存：以 this 或实参为基址，认不出字段",
        ["M-PHI"] = "内存：以合流得到的指针为基址",
        ["M-IND"] = "内存：以内存里读出的指针为基址",
        ["M-PTR"] = "内存：其他指针算式",
        ["M-CHR"] = "内存：字符串的字符地址未接入",
        ["M-ACC"] = "内存：成员对调用方不可访问，内联没折回",
        ["M-PART"] = "内存：结构体部分写入",
        ["M-ESC"] = "内存：结果缓冲区地址逃逸",
        ["M-OTH"] = "内存：其他",
        ["C-UNK"] = "调用：目标或签名未知",
        ["C-REF"] = "调用：ref、副本或结果缓冲区实参的位置",
        ["C-OTH"] = "调用：其他",
        ["T-SLC"] = "类型：切片的来源",
        ["T-SOL"] = "类型：求解循环或超预算",
        ["T-OTH"] = "类型：其他",
        ["V-UND"] = "值：未定义或入口值",
        ["V-CAT"] = "值：拼接",
        ["V-SLC"] = "值：取片",
        ["V-CLS"] = "值：运行时类、方法等的值",
        ["V-OTH"] = "值：其他",
        ["K-USE"] = "构造：对象在构造函数调用前被使用",
        ["K-INL"] = "构造：构造函数内联后证明不成立",
        ["K-OTH"] = "构造：其他",
        ["R-PIN"] = "运行时：平台调用桩认不出",
        ["R-RTM"] = "运行时：运行时操作未接入",
        ["X-LFT"] = "提升、签名、异常表等前段失败",
        ["E-PTR"] = "写出：指针偏移的类型或位宽不符",
        ["E-STK"] = "写出：栈类型",
        ["E-CF"] = "写出：控制流或局部定义不一致",
        ["E-CTR"] = "写出：构造函数形态不合要求",
        ["E-DEP"] = "写出：依赖的内联定义没写出",
        ["E-CST"] = "写出：常量、浮点等类型无表示",
        ["E-OTH"] = "写出：其他",
        ["Z-OTH"] = "未归类",
    };

    /// <summary>ILVerify 类别与代号，次序就是主因的优先次序。</summary>
    private static readonly (string[] Kinds, string Code)[] Illegal =
    [
        (["FieldAccess", "MethodAccess", "TypeAccess"], "I-ACC"),
        (["UnmanagedPointer", "StackByRef"], "I-PTR"),
        (["ExpectedNumericType"], "I-NUM"),
        (["InitOnly"], "I-INIT"),
        (["ReturnPtrToStack"], "I-RET"),
        (["StackUnexpected", "ThisMismatch", "StackObjRef", "StackUnexpectedArrayType"], "I-STK"),
        ([AddressKind], "I-ADR"),
    ];

    /// <summary>C# 编译器在只读静态字段上调用不改写它的方法时直接取地址，不先复制一份；ILVerify 按写只读字段报错。</summary>
    private const string AddressKind = "InitOnly ldsflda";
    private static readonly string[] Pointers = ["I-PTR", "I-NUM", "I-RET"];

    /// <summary>
    /// 源码本来就这样写、原版程序集也过不了同一个 ILVerify 的不合法，单列报数，不算恢复率的提升：
    /// 只有指针类的，和只取了只读静态字段地址的（或两样都有）。还有别的毛病时为 null。
    /// </summary>
    public static string? Listed(IReadOnlySet<string> codes) =>
        codes.Count == 0 || !codes.All(c => c == "I-ADR" || Pointers.Contains(c)) ? null : codes.Contains("I-ADR") ? "取只读静态字段的地址" : "指针类";

    private static readonly (Regex Pattern, string Code)[] Rules = Compile(
        ("^内存 结果缓冲区的地址逃逸", "M-ESC"),
        ("对调用方不可访问|不可访问的值类型字段", "M-ACC"),
        ("StringChar", "M-CHR"),
        ("^内存 .*部分写入", "M-PART"),
        ("^调用 (目标|未知|.*签名未知)", "C-UNK"),
        ("^调用 .*(ref|副本|结果缓冲|可寻址)", "C-REF"),
        ("^调用", "C-OTH"),
        ("^类型 切片", "T-SLC"),
        ("^类型 φ|求解", "T-SOL"),
        ("^类型", "T-OTH"),
        ("^值 (未定义|入口)", "V-UND"),
        ("^值 拼接", "V-CAT"),
        ("^值 .*的片|^值 .*切片", "V-SLC"),
        ("^值 (Class|Method|Type|unknown|运行时)", "V-CLS"),
        ("^值", "V-OTH"),
        ("^构造 对象在构造函数调用前", "K-USE"),
        ("^构造 .*(内联|证明)", "K-INL"),
        ("^构造(?!函数)", "K-OTH"),
        ("P/Invoke", "R-PIN"),
        ("^运行时", "R-RTM"),
        ("^(提升|签名|L2|SSA|异常|恢复|跳转|语句)", "X-LFT"),
        ("^指针偏移", "E-PTR"),
        ("^栈类型", "E-STK"),
        ("^控制流|未在全部到达路径", "E-CF"),
        ("^构造函数", "E-CTR"),
        ("^依赖", "E-DEP"),
        ("^(常量|浮点|数值|转换|整数|比较|运算)", "E-CST"),
        ("^内存", "M-OTH"));

    /// <summary>位置的基址与代号，匹配的是剥去外层加减之后的开头。</summary>
    private static readonly (Regex Pattern, string Code)[] Bases = Compile(
        (@"^&frame\+", "M-HOME"),
        ("^&(frame|alloca|copy|result)", Frame),
        ("^(ret|out)", "M-RET"),
        ("^(Class|StaticFields|MethodInfo|Method)<", "M-CLS"),
        ("^0x[0-9a-f]{6,}", "M-GLB"),
        (@"^(\{?φ|Select)", "M-PHI"),
        (@"^\[", "M-IND"),
        (@"^(this|arg\d)", "M-THIS"));

    private const string Frame = "帧";
    private static readonly Regex Spaces = new(@"\s+");
    private static readonly Regex Location = new("^内存 .*?位置 (.*)");
    private static readonly Regex Outer = new(@"^(?:Add|Sub)\(");
    private static readonly Regex VerifierKind = new($@"IL_[0-9a-f]+ ({AddressKind}\b|\w+)");

    /// <summary>一条原因的代号。认不出的归 Z-OTH。</summary>
    public static string Code(string reason)
    {
        var text = Spaces.Replace(reason, " ");
        // 成员不可访问和字符地址也写成“位置”，它们有自己的规则。
        if (Location.Match(text) is { Success: true } location && !text.Contains("StringChar") && !text.Contains("不可访问"))
        {
            var origin = location.Groups[1].Value;
            while (Outer.IsMatch(origin)) origin = Outer.Replace(origin, "");
            var code = First(Bases, origin) ?? "M-PTR";
            return code != Frame ? code : text.StartsWith("内存 写入", StringComparison.Ordinal) ? "M-FRW" : "M-FRR";
        }
        return First(Rules, text) ?? "Z-OTH";
    }

    /// <summary>没写出的方法的主因与全部代号。</summary>
    /// <param name="illegal">级别是不合法；否则按有洞或写出失败处理。</param>
    /// <param name="holes">独立洞的原因，按记录的次序。</param>
    public static (string Main, IReadOnlySet<string> All) Of(bool illegal, IReadOnlyList<string> holes, string? emitProblem, string? gradeReason)
    {
        var codes = new List<string>();
        if (illegal)
        {
            var kinds = VerifierKind.Matches(gradeReason ?? "").Select(m => m.Groups[1].Value).ToHashSet();
            codes.AddRange(Illegal.Where(i => i.Kinds.Any(kinds.Contains)).Select(i => i.Code));
            if (codes.Count == 0) codes.Add("I-OTH");
        }
        else
        {
            codes.AddRange(holes.Select(Code));
            if (!string.IsNullOrEmpty(emitProblem)) codes.Add(Code(emitProblem) is var code and not "Z-OTH" ? code : "E-OTH");
            if (codes.Count == 0) codes.Add(Code(gradeReason ?? ""));
        }
        return (codes[0], codes.ToHashSet());
    }

    private static string? First((Regex Pattern, string Code)[] rules, string text)
    {
        foreach (var (pattern, code) in rules)
            if (pattern.IsMatch(text)) return code;
        return null;
    }

    private static (Regex, string)[] Compile(params (string Pattern, string Code)[] rules) =>
        [.. rules.Select(r => (new Regex(r.Pattern), r.Code))];
}
