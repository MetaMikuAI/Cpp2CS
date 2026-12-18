using Cpp2CS.Facts;
using Cpp2CS.Front.X64;
using Cpp2CS.Image;
using Cpp2CS.Input;
using Cpp2CS.Kernel.Callees;
using Cpp2CS.Model;
using Cpp2CS.Options;
using Cpp2CS.Runtime;

namespace Cpp2CS.Cli;

/// <summary>在同一组托管调用的非托管目标上分别运行符号提供者与无符号识别提供者，输出准确率、召回率及漏认/错认清单。</summary>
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
            Console.Error.WriteLine("未加载旁侧函数符号，无法执行符号与无符号识别对照。");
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

        var abiSymbols = facts.Model.Image.Architecture == Architecture.X64
            ? (facts.Model.Image.Format == BinaryFormat.Pe64
                ? X64Machine.Win64AbiHelperSymbols
                : X64Machine.ElfAbiHelperSymbols)
            : SymbolHelperProvider.ElfAbiSymbols;

        var symbolProvider = new SymbolHelperProvider(facts.Code, abiSymbols, facts.Scan, facts.Registrations.ByAddress.ContainsKey);
        var symbolResults = symbolProvider.Identify(targets);

        var isX64 = facts.Model.Image.Architecture == Architecture.X64;
        IHelperIdentityProvider candidateProvider = isX64
            ? new SemanticHelperProvider(facts.Machine, facts.Code, facts.Scan, facts.RuntimeLayout, facts.Usages.SlotAddressBeforeCall)
            : new RuntimeHelpers(facts.Code, facts.Scan, facts.RuntimeLayout, facts.Usages.SlotAddressBeforeCall);
        var candidateResults = candidateProvider.Identify(targets);

        var symbolKnownTargets = targets.Keys.Where(a => symbolResults[a].Kind != HelperKind.Unknown).ToArray();
        var symbolKnownSites = symbolKnownTargets.Sum(a => (long)targets[a]);
        var candidateKnownTargets = targets.Keys.Where(a => candidateResults[a].Kind != HelperKind.Unknown).ToArray();
        var candidateKnownSites = candidateKnownTargets.Sum(a => (long)targets[a]);

        var wrong = targets.Keys
            .Where(a => IsMisidentified(symbolResults[a], candidateResults[a], checkPrototype: isX64))
            .OrderByDescending(a => targets[a]).ThenBy(a => a).ToArray();
        var wrongSites = wrong.Sum(a => (long)targets[a]);

        var bothKnown = symbolKnownTargets.Where(a => candidateResults[a].Kind != HelperKind.Unknown).ToArray();
        var accurateTargets = bothKnown.Length - wrong.Length;
        var accurateSites = bothKnown.Sum(a => (long)targets[a]) - wrongSites;

        var missed = targets.Keys
            .Where(a => symbolResults[a].Kind != HelperKind.Unknown && candidateResults[a].Kind == HelperKind.Unknown)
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

        var extra = targets.Keys
            .Where(a => symbolResults[a].Kind == HelperKind.Unknown && candidateResults[a].Kind != HelperKind.Unknown)
            .OrderByDescending(a => targets[a]).ThenBy(a => a).ToArray();
        var extraSites = extra.Sum(a => (long)targets[a]);

        var accTargetsPct = bothKnown.Length > 0 ? 100.0 * accurateTargets / bothKnown.Length : 100.0;
        var accSitesPct = bothKnown.Sum(a => (long)targets[a]) > 0 ? 100.0 * accurateSites / bothKnown.Sum(a => (long)targets[a]) : 100.0;
        var recTargetsPct = symbolKnownTargets.Length > 0 ? 100.0 * accurateTargets / symbolKnownTargets.Length : 100.0;
        var recSitesPct = symbolKnownSites > 0 ? 100.0 * accurateSites / symbolKnownSites : 100.0;

        Console.WriteLine($"helper 符号与 {candidateProvider.Name} 对照（符号源：{facts.Model.Image.SymbolsSource}）");
        Console.WriteLine($"  目标总数：{targets.Count}");
        Console.WriteLine($"  符号识别：{symbolKnownTargets.Length} 个目标，{symbolKnownSites} 个调用点");
        Console.WriteLine($"  无符号识别：{candidateKnownTargets.Length} 个目标，{candidateKnownSites} 个调用点");
        Console.WriteLine($"  准确率（按目标数）：{accTargetsPct:F2}%（正确 {accurateTargets} / 重叠 {bothKnown.Length}，错认 {wrong.Length}）");
        Console.WriteLine($"  准确率（按调用点）：{accSitesPct:F2}%（正确 {accurateSites} / 重叠 {bothKnown.Sum(a => (long)targets[a])}，错认 {wrongSites}）");
        Console.WriteLine($"  召回率（按目标数）：{recTargetsPct:F2}%（{accurateTargets} / {symbolKnownTargets.Length}）");
        Console.WriteLine($"  召回率（按调用点）：{recSitesPct:F2}%（{accurateSites} / {symbolKnownSites}）");
        Console.WriteLine($"  漏认（符号已识别、无符号 Unknown）：{missed.Length} 个目标，{missedSites} 个调用点");
        foreach (var group in missedGroups)
            Console.WriteLine($"    {group.Kind}  {group.Name}：{group.Targets} 个目标，{group.Sites} 个调用点（例：0x{group.Sample:x}）");
        Console.WriteLine($"  错认（两侧都已识别但结论不同）：{wrong.Length} 个目标，{wrongSites} 个调用点");
        foreach (var address in wrong)
        {
            var symbol = symbolResults[address];
            var cand = candidateResults[address];
            Console.WriteLine($"    0x{address:x}（{targets[address]} 次）：符号 {symbol} [retInit={symbol.ReturnsInitializedMetadata}, barrier={symbol.Barrier}, proto={symbol.Prototype}] / 语义 {cand} [retInit={cand.ReturnsInitializedMetadata}, barrier={cand.Barrier}, proto={cand.Prototype}] | 符号名：{SymbolName(facts.Model.Image, address)}");
        }
        if (extra.Length > 0)
        {
            Console.WriteLine($"  符号 Unknown 但无符号已识别：{extra.Length} 个目标，{extraSites} 个调用点");
            foreach (var address in extra.Take(20))
            {
                var cand = candidateResults[address];
                Console.WriteLine($"    0x{address:x}（{targets[address]} 次）：语义 {cand} [{cand.Evidence}] | 符号名：{SymbolName(facts.Model.Image, address)}");
            }
        }
        return 0;
    }

    private static bool IsMisidentified(RuntimeHelper symbol, RuntimeHelper candidate, bool checkPrototype)
    {
        if (symbol.Kind == HelperKind.Unknown || candidate.Kind == HelperKind.Unknown) return false;
        if (symbol.Kind != candidate.Kind) return true;
        if (symbol.Kind is HelperKind.Throw or HelperKind.GetException or HelperKind.Import or HelperKind.Export
            && !string.Equals(symbol.Detail, candidate.Detail, StringComparison.Ordinal))
            return true;
        if (symbol.ReturnsInitializedMetadata != candidate.ReturnsInitializedMetadata)
            return true;
        if (!Equals(symbol.Barrier, candidate.Barrier))
            return true;
        if (checkPrototype && !Equals(symbol.Prototype, candidate.Prototype))
            return true;
        return false;
    }

    private static string SymbolName(ImageDocument image, ulong address) =>
        image.DebugFunctionSymbols.TryGetValue(address, out var symbols) && symbols.Length > 0
            ? string.Join(" | ", symbols.Select(s => s.QualifiedName).Distinct().OrderBy(n => n, StringComparer.Ordinal).Take(3))
            : "(无符号名)";
}
