using System.Text.Encodings.Web;
using System.Text.Json;
using Cpp2CS.Facts;
using Cpp2CS.Input;
using Cpp2CS.Kernel.Callees;

namespace Cpp2CS.Cli;

internal static class Program
{
    private static readonly JsonSerializerOptions Json = new()
    {
        WriteIndented = true,
        Encoder = JavaScriptEncoder.UnsafeRelaxedJsonEscaping,
    };

    private static int Main(string[] args)
    {
        Console.OutputEncoding = System.Text.Encoding.UTF8;
        if (ArgumentProblem(args) is { } problem)
        {
            Console.Error.WriteLine(problem);
            return 2;
        }
        return args switch
        {
            ["facts", var binary, var metadata, var output, .. var options] => Facts(binary, metadata, output, options),
            ["refs", var binary, var metadata, var address, .. var options] => Refs(binary, metadata, Convert.ToUInt64(address, 16), options),
            ["layout", var binary, var metadata, var type, .. var options] => Layout(binary, metadata, type, options),
            ["ssa", var binary, var metadata, .. var addresses] when addresses.Length > 0 => Ssa(binary, metadata, Hex(addresses), addresses.Contains("--idioms"), addresses),
            ["idioms", var binary, var metadata, var output, .. var options] => Idioms(binary, metadata, output, options),
            ["helper-diff", var binary, var metadata, .. var options] => HelperDiffCommand.Run(binary, metadata, options),
            ["recover", var binary, var metadata, var output, .. var options] => RecoverCommand.Run(binary, metadata, output, options),
            ["inspect", var binary, var metadata, .. var options] when options.Length > 0 => Inspect.Run(binary, metadata, options),
            ["source-project", var assembly, var output] => SourceProject(assembly, output),
            ["holes", var run, .. var options] => HoleCensus.Run(run, options),
            ["grade", var run, var result] => GradeCommand.Run(run, result),
            ["grade", var run, var result, "--instances", var instances] => GradeCommand.Run(run, result, instances),
            ["platforms", var output, .. var options] => PlatformsCommand.Run(output, options),
            _ => Usage(),
        };
    }

    // 在绑定路径、转换地址和打开输入之前检查所有参数，包括缺少位置参数的情形。
    private static string? ArgumentProblem(string[] args)
    {
        if (args.Length == 0) return null;
        var command = args[0];
        var required = command switch
        {
            "facts" or "refs" or "layout" or "idioms" or "recover" => 3,
            "ssa" or "inspect" or "helper-diff" or "source-project" or "grade" => 2,
            "holes" or "platforms" => 1,
            _ => 0,
        };
        var targets = 0;
        for (var i = 1; i < args.Length; i++)
        {
            var arg = args[i];
            if (i <= required)
            {
                if (arg.StartsWith('-')) return $"{command} 需要位置参数，不能使用选项 {arg}";
                continue;
            }
            if (!arg.StartsWith('-') && command is "ssa" or "inspect")
            {
                targets++;
                continue;
            }
            var arity = (command, arg) switch
            {
                ("ssa", "--idioms") or ("inspect", "--brief" or "--inline" or "--calls") => 0,
                ("recover", "--all" or "--no-source" or "--stubs-only" or "--keep-going" or "--pass-hits") => 0,
                ("facts" or "refs" or "layout" or "ssa" or "inspect" or "idioms" or "recover", "--fact-cache-file" or "--symbols" or "--unity-version") => 1,
                ("recover", "--profile" or "--namespaces" or "--assemblies" or "--methods" or "--types"
                    or "--limit" or "--jobs" or "--heap-limit" or "--source-layout" or "--known-mismatch" or "--without") => 1,
                ("idioms", "--owner" or "--limit") or ("helper-diff", "--symbols") or ("holes", "--top") or ("grade", "--instances") or ("platforms", "--run" or "--original") => 1,
                _ => -1,
            };
            if (arity < 0) return $"{command} 未知参数 {arg}";
            if (arity == 1 && (++i == args.Length || args[i].StartsWith('-')))
                return $"{arg} 缺少参数值{(i < args.Length ? $"，收到选项 {args[i]}" : "")}";
        }
        return targets == 0 && command is "ssa" or "inspect" ? $"{command} 缺少目标" : null;
    }

    private static int Usage()
    {
        Console.Error.WriteLine("""
            用法: cpp2cs facts  <libil2cpp.so> <global-metadata.dat> <输出目录> [--symbols 文件]   建立基础事实，写出 summary.json 与 *.tsv
                  cpp2cs refs   <libil2cpp.so> <global-metadata.dat> <十六进制地址>  打印所在函数的所有者与引用
                  cpp2cs layout <libil2cpp.so> <global-metadata.dat> <类型全名> [--fact-cache-file 文件] [--symbols 文件]  打印类型（含泛型实例）的字段布局
                  cpp2cs ssa    <libil2cpp.so> <global-metadata.dat> <十六进制入口>... [--idioms] [--fact-cache-file 文件] [--symbols 文件]
                                                                      打印函数的寄存器 SSA（--idioms：L2 归一之后）
                  cpp2cs idioms <libil2cpp.so> <global-metadata.dat> <输出目录> [--owner 前缀] [--limit N] [--symbols 文件]
                                                                      对托管函数做 L2 模板普查，写出 idioms.txt 与 idiom-residuals.tsv
                  cpp2cs helper-diff <libil2cpp.so> <global-metadata.dat> --symbols 符号文件
                                                                      在同一组托管调用目标上对照符号与指纹的 helper 识别结果
                  cpp2cs recover <libil2cpp.so> <global-metadata.dat> <输出目录> [--all | --assemblies A.dll,B.dll | --namespaces A,B] [--no-source] [--stubs-only] [--keep-going [--heap-limit GB]] [--limit N] [--jobs N] [--methods 清单 | --types 类型清单] [--without 规则,…] [--source-layout flat|project] [--known-mismatch 文件] [--symbols 文件]
                                                                      恢复范围必须显式指定，写出 CIL 与 C#；
                                                                      --methods：从外部方法清单选择目标；
                                                                      --types：按顶层类型全名清单选择这些类型（含嵌套类型）的全部方法；
                                                                      --source-layout project：按程序集/命名空间/类型导出，含范围内全部类型声明与 csproj。
                                                                      --jobs N：方法恢复的最大并行度，默认 1；程序集写出按顺序执行。
                                                                      --keep-going：单个方法崩溃或卡死只记成洞；
                                                                      --heap-limit GB：托管堆超过这个水位时放弃久跑的方法，默认不限。
                                                                      --pass-hits：在 analysis.jsonl 中统计规则表各趟实际改写的次数。
                                                                      --fact-cache-file 文件：显式固定事实快照，输入变化仍会失效；用于重构前后对比。
                                                                      --symbols 文件：显式加载旁侧符号表作为 helper 身份来源。
                                                                      --unity-version 版本：输入文件的 Unity 版本（如 2022.3.62f2）；通常自动分辨，报告几种布局都相符时才需要。
                  cpp2cs inspect <libil2cpp.so> <global-metadata.dat> <十六进制入口|方法清单>... [--fact-cache-file 文件] [--symbols 文件]
                                                                      逐层打印方法的恢复产物
                  cpp2cs holes <恢复输出目录> [--top N]
                                                                      按归一后的原因汇总未恢复方法，并统计拒绝规则与运行时痕迹
                  cpp2cs grade <恢复输出目录> <对照结果.tsv> [--instances 按实例的对照结果.tsv]
                                                                      把对照结论合并进 grades.tsv（verified / mismatch / unverified）；泛型定义有一个实例不一致就是 mismatch
                  cpp2cs platforms <输出目录> --run 平台名=产物目录 [--run ...] [--original 平台名=原版程序集目录 ...]
                                                                      同一份源码在几个平台上的恢复结果并列：现行占比、去掉声明、再去掉原版自己过不了 ILVerify 的方法；
                                                                      各平台写得出的差多少，差的部分按主因归类；结论不一致、内容不同的方法；写出的方法与原版 IL 的差别。
                                                                      写出 summary.txt、behind-<平台名>.tsv、verdicts.tsv、shapes.tsv、original-<平台名>.tsv。
                  cpp2cs source-project <程序集.dll> <输出目录>
                                                                      将已有程序集按项目目录导出 C#，依赖从程序集所在目录解析。
            """);
        return 2;
    }

    private static int SourceProject(string assembly, string output)
    {
        var path = Path.GetFullPath(assembly);
        var count = Output.SourceProject.Write(path, Path.GetDirectoryName(path)!, output, _ => true, null);
        Console.WriteLine($"C#：{count} 个类型文件，{Path.GetFullPath(output)}");
        return 0;
    }

    /// <summary>打印一个函数的边界、所有者与引用普查结果（调试用）。</summary>
    private static int Refs(string binary, string metadata, ulong address, string[] options)
    {
        var facts = FactsBuilder.Build(binary, metadata, options: ParseOptions(options), derived: KernelDerivedFactsBuilder.Instance);
        var index = facts.Code.IndexOf(address);
        if (index < 0) { Console.Error.WriteLine($"0x{address:x} 不在任何函数内"); return 1; }
        var function = facts.Code.Functions[index];
        Console.WriteLine($"函数 0x{function.Start:x}..0x{function.End:x} {function.Region}/{function.Evidence} {facts.Scan.ShapeOf(index)}");
        foreach (var e in facts.EntriesAt(function.Start)) Console.WriteLine($"  所有者 {e}");
        foreach (var r in facts.Scan.Of(index))
        {
            var note = facts.Usages.At(r.Target)?.Usage.ToString() ?? facts.Helpers.At(r.Target)?.ToString()
                ?? string.Join(" | ", facts.EntriesAt(r.Target).Select(e => e.ToString())) ?? "";
            Console.WriteLine($"  0x{r.Site:x} {r.Kind,-8} 0x{r.Target:x} {(r.Size > 0 ? $"[{r.Size}]" : "")} {facts.Model.Image.SectionAt(r.Target)?.Name} {note} {(facts.Model.UsageAt(r.Target) is { } u ? "token:" + u : "")}");
        }
        return 0;
    }

    /// <summary>打印函数入口的寄存器 SSA（调试用）；idioms 为真时打印 L2 归一之后的形式与残余。</summary>
    /// <summary>--fact-cache-file 复用事实快照，定位问题时不必每次重建。</summary>
    internal static Cpp2CS.Options.RecoveryOptions ParseOptions(string[] options)
    {
        var parsed = new Cpp2CS.Options.RecoveryOptions();
        for (var i = 0; i + 1 < options.Length; i++)
        {
            if (options[i] == "--fact-cache-file") parsed = parsed with { FactCacheFile = Path.GetFullPath(options[++i]) };
            else if (options[i] == "--symbols") parsed = parsed with { SymbolsFile = Path.GetFullPath(options[++i]) };
            else if (options[i] == "--unity-version") parsed = parsed with { UnityVersion = Cpp2CS.Runtime.UnityVersion.Parse(options[++i]) };
        }
        return parsed;
    }

    private static ulong[] Hex(string[] options)
    {
        var entries = new List<ulong>();
        for (var i = 0; i < options.Length; i++)
        {
            var option = options[i];
            if (option is "--idioms") continue;
            if (option is "--fact-cache-file" or "--symbols" or "--unity-version") { i++; continue; }
            entries.Add(System.Convert.ToUInt64(option.StartsWith("0x", StringComparison.Ordinal) ? option[2..] : option, 16));
        }
        return entries.ToArray();
    }

    private static int Ssa(string binary, string metadata, ulong[] entries, bool idioms, string[] options)
    {
        var facts = FactsBuilder.Build(binary, metadata, options: ParseOptions(options), derived: KernelDerivedFactsBuilder.Instance);
        var lifter = new Cpp2CS.Machine.Lifting.FunctionLifter(facts);
        var rewriter = new Cpp2CS.Idioms.IdiomRewriter(facts);
        foreach (var entry in entries)
        {
            Console.WriteLine($"== 0x{entry:x} {string.Join(" | ", facts.EntriesAt(entry).Select(e => e.ToString()))}");
            var lifted = lifter.Lift(entry);
            foreach (var error in lifted.Errors) Console.WriteLine($"  ! {error}");
            if (idioms && lifted.Succeeded)
            {
                var result = rewriter.Run(lifted.Function);
                Console.WriteLine($"  模板: {string.Join(", ", result.Hits.Select(p => $"{p.Key}×{p.Value}"))}");
                foreach (var error in result.Errors) Console.WriteLine($"  ! {error}");
                foreach (var residual in result.Residuals) Console.WriteLine($"  残余 0x{residual.Address:x} {residual.Category}: {residual.Detail}");
                foreach (var (block, define) in lifted.Function.Dead) Console.WriteLine($"  删去 B{block.Index}@0x{block.Start:x} 0x{define.Address:x}: {define}");
            }
            Console.Write(lifted.Function);
        }
        return 0;
    }

    /// <summary>L2 模板普查。选项：--owner 只取托管所有者全名以该前缀开头的函数；--limit 只取前 N 个。</summary>
    private static int Idioms(string binary, string metadata, string output, string[] options)
    {
        string? prefix = null;
        var limit = int.MaxValue;
        for (var i = 0; i + 1 < options.Length; i++)
        {
            if (options[i] == "--owner") prefix = options[++i];
            else if (options[i] == "--limit") limit = int.Parse(options[++i]);
        }
        var facts = FactsBuilder.Build(binary, metadata, Console.Error.WriteLine,
            options: ParseOptions(options), derived: KernelDerivedFactsBuilder.Instance);
        var functions = facts.Code.Functions.Where(f => f.Region == CodeRegion.Managed)
            .Where(f => prefix is null || facts.EntriesAt(f.Start).Any(e => e.Method is not null && e.Method.ToString().StartsWith(prefix, StringComparison.Ordinal)))
            .Take(limit).ToArray();
        Console.Error.WriteLine($"普查 {functions.Length} 个托管函数");
        var census = Cpp2CS.Idioms.IdiomCensus.Run(facts, functions, Console.Error.WriteLine);
        Directory.CreateDirectory(output);
        var report = IdiomReport.Write(facts, census, output);
        Console.Write(report);
        return 0;
    }

    /// <summary>按全名查找类型（非泛型定义按 FullName，泛型实例按运行时类型的显示名）并打印布局。</summary>
    private static int Layout(string binary, string metadata, string name, string[] options)
    {
        var facts = FactsBuilder.Build(binary, metadata, options: ParseOptions(options), derived: KernelDerivedFactsBuilder.Instance);
        var matches = facts.Model.Types.Where(t => t.FullName == name && t.GenericParameters.Count == 0).Select(t => new Model.DefinitionRef(t, []))
            .Concat(facts.Model.RuntimeTypes.OfType<Model.DefinitionRef>().Where(d => d.Arguments.Count > 0 && d.ToString() == name)).Distinct().ToArray();
        if (matches.Length == 0) { Console.Error.WriteLine($"没有名为 {name} 的封闭类型"); return 1; }
        foreach (var type in matches)
        {
            var layout = facts.Layouts.Of(type);
            if (layout is null) { Console.WriteLine($"{type}: 没有运行时布局"); continue; }
            Console.WriteLine($"{type}  instance_size=0x{layout.InstanceSize:x} actualSize=0x{layout.ActualSize:x} minimumAlignment={layout.MinimumAlignment} " +
                $"has_references={layout.HasReferences} {(layout.FromMetadata ? "（元数据）" : "（按运行时算法）")}");
            foreach (var f in layout.Fields) Console.WriteLine($"  +0x{f.Offset:x3} {f.Type} {f.Field.Name}");
            foreach (var f in layout.Statics) Console.WriteLine($"  static +0x{f.Offset:x3} {f.Type} {f.Field.Name}");
            foreach (var f in layout.ThreadStatics) Console.WriteLine($"  threadstatic +0x{f.Offset:x3} {f.Type} {f.Field.Name}");
            foreach (var m in type.Definition.Methods) Console.WriteLine($"  method 0x{m.Address:x} {m.Name}({string.Join(", ", m.Parameters.Select(p => p.Type))}) : {m.ReturnType}");
        }
        return 0;
    }

    /// <summary>建立基础事实并写出 summary.json（检查结果、计时）。存在 Error 级违例时返回 1。</summary>
    private static int Facts(string binary, string metadata, string output, string[] options)
    {
        var facts = FactsBuilder.Build(binary, metadata, Console.Error.WriteLine, options: ParseOptions(options), derived: KernelDerivedFactsBuilder.Instance);
        Directory.CreateDirectory(output);
        var summary = new
        {
            binarySha256 = facts.Model.Image.Sha256,
            metadataVersion = facts.Model.MetadataVersion,
            timings = facts.Timings,
            checks = facts.Checks.All,
        };
        File.WriteAllText(Path.Combine(output, "summary.json"), JsonSerializer.Serialize(summary, Json));
        FactsWriter.Write(facts, output);
        foreach (var check in facts.Checks.All)
        {
            var mark = check.Severity == "Info" ? "  " : check.Passed ? "✓ " : check.Severity == "Error" ? "✗ " : "! ";
            Console.WriteLine($"{mark}{check.Name}: {check.Violations}/{check.Total} — {check.Detail}");
            foreach (var sample in check.Samples) Console.WriteLine($"      {sample}");
        }
        return facts.Checks.AnyErrors ? 1 : 0;
    }
}
