using System.Text;
using Cpp2CS.Facts;
using Cpp2CS.Front.Arm64;
using Cpp2CS.Image;
using Cpp2CS.Pipeline;
using Cpp2CS.Runtime;
using Cpp2CS.Waist;

namespace Cpp2CS.Judge;

/// <summary>
/// 逐目标交叉比较符号提供者（SymbolHelperProvider）与 ARM64 指纹提供者（RuntimeHelpers）的 helper 识别结果，
/// 核实每一处差异并输出汇总表。
/// </summary>
internal static class HelpersDiffCheck
{
    public static int Run(string binary, string metadata, string[] options)
    {
        var output = options.SkipWhile(o => o != "--output").Skip(1).FirstOrDefault();
        var symbols = options.SkipWhile(o => o != "--symbols").Skip(1).FirstOrDefault();
        var runOptions = symbols is null ? null : new Cpp2CS.Options.RecoveryOptions { SymbolsFile = Path.GetFullPath(symbols) };
        var bundle = FactsBuilder.Build(binary, metadata, options: runOptions);
        var facts = bundle.Facts;
        if (facts.Model.Image.Machine != ImageMachine.Arm64)
        {
            Console.Error.WriteLine($"helpers-diff 目前用于 ARM64 符号提供者与指纹提供者的逐项核对；当前映像为 {facts.Model.Image.Machine}");
            return 2;
        }
        if (facts.Model.Image.DebugFunctionSymbols.Count == 0)
        {
            Console.Error.WriteLine("未加载旁侧符号表（DebugFunctionSymbols 为空），无法执行符号交叉核对。");
            return 2;
        }

        var fingerprint = facts.Helpers.Helpers;
        var callSites = fingerprint.ToDictionary(p => p.Key, p => p.Value.CallSites);
        var symbolProvider = new SymbolHelperProvider(facts.Code, Arm64Machine.ElfAbiHelperSymbols);
        var bySymbol = symbolProvider.Identify(callSites);

        int exactMatch = 0, bothUnknown = 0, symbolOnly = 0, fingerprintOnly = 0, conflict = 0;
        var rows = new List<string> { "address\tcall_sites\tregion\tstatus\tsymbol_kind\tsymbol_detail\tfingerprint_kind\tfingerprint_detail\tsymbols\tsymbol_evidence\tfingerprint_evidence" };
        var diffs = new List<string>();

        foreach (var addr in callSites.Keys.OrderByDescending(a => callSites[a]).ThenBy(a => a))
        {
            var sym = bySymbol[addr];
            var fp = fingerprint[addr];
            var region = facts.Code.RegionOf(addr);
            var dbgNames = facts.Model.Image.DebugFunctionSymbols.TryGetValue(addr, out var syms)
                ? string.Join(" | ", syms.Select(s => s.QualifiedName).Distinct().Take(3))
                : "";

            var sameSemantics = sym.Kind == fp.Kind
                && sym.Detail == fp.Detail
                && sym.ReturnsInitializedMetadata == fp.ReturnsInitializedMetadata
                && Equals(sym.Barrier, fp.Barrier)
                && Equals(sym.Prototype, fp.Prototype);

            string status;
            if (sym.Kind == HelperKind.Unknown && fp.Kind == HelperKind.Unknown)
            {
                bothUnknown++;
                status = "both-unknown";
            }
            else if (sameSemantics)
            {
                exactMatch++;
                status = "exact-match";
            }
            else if (fp.Kind == HelperKind.Unknown && sym.Kind != HelperKind.Unknown)
            {
                symbolOnly++;
                status = "symbol-only";
            }
            else if (sym.Kind == HelperKind.Unknown && fp.Kind != HelperKind.Unknown)
            {
                fingerprintOnly++;
                status = "fingerprint-only";
            }
            else
            {
                conflict++;
                status = "conflict";
            }

            rows.Add($"0x{addr:x}\t{callSites[addr]}\t{region}\t{status}\t{sym.Kind}\t{sym.Detail ?? ""}\t{fp.Kind}\t{fp.Detail ?? ""}\t{dbgNames}\t{sym.Evidence}\t{fp.Evidence}");
            if (status is not ("exact-match" or "both-unknown"))
            {
                var extra = "";
                if (sym.Kind == fp.Kind)
                {
                    if (sym.ReturnsInitializedMetadata != fp.ReturnsInitializedMetadata) extra += $" retInit:{sym.ReturnsInitializedMetadata}/{fp.ReturnsInitializedMetadata}";
                    if (!Equals(sym.Barrier, fp.Barrier)) extra += $" barrier:{sym.Barrier}/{fp.Barrier}";
                    if (!Equals(sym.Prototype, fp.Prototype)) extra += $" proto:{sym.Prototype}/{fp.Prototype}";
                }
                diffs.Add($"  [{status}] 0x{addr:x} ({callSites[addr]} sites, {region}): sym={sym} vs fp={fp}{extra} | dbg=[{dbgNames}]");
            }
        }

        if (output is not null)
        {
            Directory.CreateDirectory(Path.GetDirectoryName(Path.GetFullPath(output)) ?? ".");
            File.WriteAllLines(output, rows, new UTF8Encoding(false));
        }

        Console.WriteLine($"ARM64 helper 交叉核对（共 {callSites.Count} 个非托管目标，符号源：{facts.Model.Image.DebugSymbolSource}）：");
        Console.WriteLine($"  完全一致（含原型/写屏障/返回值语义）: {exactMatch}");
        Console.WriteLine($"  两侧均 Unknown                    : {bothUnknown}");
        Console.WriteLine($"  仅符号提供者识别                  : {symbolOnly}");
        Console.WriteLine($"  仅指纹提供者识别                  : {fingerprintOnly}");
        Console.WriteLine($"  双方识别结果不同                  : {conflict}");
        foreach (var line in diffs) Console.WriteLine(line);
        return 0;
    }
}
