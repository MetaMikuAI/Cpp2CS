using Cpp2CS.Facts;
using Cpp2CS.Input;
using Cpp2CS.Kernel.Callees;
using Cpp2CS.Options;
using Cpp2CS.Runtime;

namespace Cpp2CS.Cli;

/// <summary>在同一组托管调用的非托管目标上分别运行符号提供者与指纹提供者，输出漏认与错认清单。</summary>
internal static class HelperDiffCommand
{
    public static int Run(string binary, string metadata, string[] options)
    {
        string? symbols = null;
        for (var i = 0; i < options.Length; i++)
        {
            if (options[i] == "--symbols" && i + 1 < options.Length) symbols = Path.GetFullPath(options[++i]);
            else
            {
                Console.Error.WriteLine($"未知参数：{options[i]}");
                return 2;
            }
        }
        if (symbols is null)
        {
            Console.Error.WriteLine("helper-diff 需要 --symbols <符号文件>");
            return 2;
        }

        var runOptions = new RecoveryOptions { SymbolsFile = symbols };
        var facts = FactsBuilder.Build(binary, metadata, options: runOptions, inferUnregistered: false, derived: KernelDerivedFactsBuilder.Instance);
        if (facts.Model.Image.SymbolsSource is null || facts.Model.Image.DebugFunctionSymbols.Count == 0)
        {
            Console.Error.WriteLine("未加载旁侧函数符号，无法执行符号与指纹对照。");
            return 2;
        }

        var targets = new Dictionary<ulong, int>();
        for (var i = 0; i < facts.Code.Functions.Count; i++)
        {
            if (facts.Code.Functions[i].Region != CodeRegion.Managed) continue;
            foreach (var r in facts.Scan.Of(i))
                if (r.Kind is RefKind.Call or RefKind.TailCall && !facts.Registrations.ByAddress.ContainsKey(r.Target))
                    targets[r.Target] = targets.GetValueOrDefault(r.Target) + 1;
        }

        var symbolProvider = new SymbolHelperProvider(facts.Code, SymbolHelperProvider.ElfAbiSymbols, facts.Scan, facts.Registrations.ByAddress.ContainsKey);
        var symbolResults = symbolProvider.Identify(targets);
        var fingerprint = new RuntimeHelpers(facts.Code, facts.Scan, facts.RuntimeLayout, facts.Usages.SlotAddressBeforeCall);
        var fingerprintResults = fingerprint.Identify(targets);

        var symbolKnown = targets.Keys.Count(a => symbolResults[a].Kind != HelperKind.Unknown);
        var fingerprintKnown = targets.Keys.Count(a => fingerprintResults[a].Kind != HelperKind.Unknown);
        var missed = targets.Keys
            .Where(a => symbolResults[a].Kind != HelperKind.Unknown && fingerprintResults[a].Kind == HelperKind.Unknown)
            .OrderByDescending(a => targets[a]).ThenBy(a => a).ToArray();
        var missedSites = missed.Sum(a => (long)targets[a]);
        var missedGroups = missed
            .GroupBy(a => (symbolResults[a].Kind, Name: SymbolName(facts.Model.Image, a)))
            .Select(g => new
            {
                g.Key.Kind,
                g.Key.Name,
                Targets = g.Count(),
                Sites = g.Sum(a => (long)targets[a]),
                Sample = g.OrderByDescending(a => targets[a]).ThenBy(a => a).First(),
            })
            .OrderByDescending(g => g.Sites).ThenBy(g => g.Kind.ToString(), StringComparer.Ordinal).ThenBy(g => g.Name, StringComparer.Ordinal)
            .ToArray();
        var wrong = targets.Keys
            .Where(a => IsMisidentified(symbolResults[a], fingerprintResults[a]))
            .OrderByDescending(a => targets[a]).ThenBy(a => a).ToArray();
        var wrongSites = wrong.Sum(a => (long)targets[a]);

        Console.WriteLine($"helper 符号与指纹对照（符号源：{facts.Model.Image.SymbolsSource}）");
        Console.WriteLine($"  目标总数：{targets.Count}");
        Console.WriteLine($"  符号识别：{symbolKnown}");
        Console.WriteLine($"  指纹识别：{fingerprintKnown}");
        Console.WriteLine($"  漏认（符号已识别、指纹 Unknown）：{missed.Length} 个目标，{missedSites} 个调用点");
        foreach (var group in missedGroups)
            Console.WriteLine($"    {group.Kind}  {group.Name}：{group.Targets} 个目标，{group.Sites} 个调用点（例：0x{group.Sample:x}）");
        Console.WriteLine($"  错认（两侧都已识别但结论不同）：{wrong.Length} 个目标，{wrongSites} 个调用点");
        foreach (var address in wrong)
        {
            var symbol = symbolResults[address];
            var fp = fingerprintResults[address];
            Console.WriteLine($"    0x{address:x}（{targets[address]} 次）：符号 {symbol} [{symbol.Evidence}] / 指纹 {fp} [{fp.Evidence}] | 符号名：{SymbolName(facts.Model.Image, address)}");
        }
        return 0;
    }

    private static bool IsMisidentified(RuntimeHelper symbol, RuntimeHelper fingerprint)
    {
        if (symbol.Kind == HelperKind.Unknown || fingerprint.Kind == HelperKind.Unknown) return false;
        if (symbol.Kind != fingerprint.Kind) return true;
        return symbol.Kind is HelperKind.Throw or HelperKind.GetException
            && !string.Equals(symbol.Detail, fingerprint.Detail, StringComparison.Ordinal);
    }

    private static string SymbolName(ImageDocument image, ulong address) =>
        image.DebugFunctionSymbols.TryGetValue(address, out var symbols) && symbols.Length > 0
            ? string.Join(" | ", symbols.Select(s => s.QualifiedName).Distinct().OrderBy(n => n, StringComparer.Ordinal).Take(3))
            : "(无符号名)";
}
