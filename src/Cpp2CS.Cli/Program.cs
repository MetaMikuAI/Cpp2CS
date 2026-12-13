using System.Diagnostics;
using System.Text;
using System.Text.Encodings.Web;
using System.Text.Json;
using Cpp2CS.Facts;
using Cpp2CS.Image;
using Cpp2CS.Input;
using Cpp2CS.Ir;
using Cpp2CS.Kernel.Spine;
using Cpp2CS.Machine.Lifting;
using Cpp2CS.Model;
using Cpp2CS.Pipeline;
using Cpp2CS.Runtime;

namespace Cpp2CS.Cli;

internal static class Program
{
    private static readonly JsonSerializerOptions Json = new()
    {
        WriteIndented = true,
        Encoder = JavaScriptEncoder.UnsafeRelaxedJsonEscaping,
    };

    public static int Main(string[] args)
    {
        Console.OutputEncoding = Encoding.UTF8;
        try { return Run(args); }
        catch (InvalidDataException ex)
        {
            Console.Error.WriteLine(ex.Message);
            return 2;
        }
    }

    private static int Run(string[] args) => args switch
    {
        ["facts", var binary, var metadata, var output, .. var options] => RunFacts(binary, metadata, output, options),
        ["ssa", var binary, var metadata, .. var rest] when rest.Length > 0 => RunSsa(binary, metadata, rest),
        ["eh-audit", var binary, var metadata, .. var options] => EhAuditCommand.Run(binary, metadata, options),
        ["spine", var binary, var metadata, .. var options] => RunSpine(binary, metadata, options),
        ["recover", var binary, var metadata, var output, .. var options] => RecoverCommand.Run(binary, metadata, output, options),
        _ => Usage(),
    };

    private static int Usage()
    {
        Console.Error.WriteLine("""
            用法: cpp2cs facts   <binary> <global-metadata.dat> <output> [--symbols <文件>]
                  cpp2cs ssa     <binary> <global-metadata.dat> [--symbols <文件>] <十六进制入口>...
                  cpp2cs spine   <binary> <global-metadata.dat> [--assembly <名称>] [--symbols <文件>]
                  cpp2cs recover <binary> <global-metadata.dat> <output> (--all | --assemblies <表> | --namespaces <表> | --methods <文件> | --types <文件>) [--symbols <文件>] [--jobs N] [--no-source]
            """);
        return 2;
    }

    private static ulong[] Hex(string[] options) => options
        .Where(o => o.StartsWith("0x", StringComparison.OrdinalIgnoreCase) || !o.StartsWith("--", StringComparison.Ordinal))
        .Select(a => System.Convert.ToUInt64(a.StartsWith("0x", StringComparison.OrdinalIgnoreCase) ? a[2..] : a, 16))
        .ToArray();

    private static int RunFacts(string binaryPath, string metadataPath, string output, string[] options)
    {
        string? symbolsPath = null;
        for (var i = 0; i < options.Length; i++)
        {
            if (options[i] == "--symbols" && i + 1 < options.Length) symbolsPath = Path.GetFullPath(options[++i]);
            else throw new InvalidDataException($"未知参数：{options[i]}");
        }
        Directory.CreateDirectory(output);
        var loaded = ModelBuilder.LoadModel(binaryPath, metadataPath, symbolsPath);
        if (loaded.Model.Image.Machine is ImageMachine.Arm64 or ImageMachine.X64)
        {
            var bundle = FactsBuilder.Build(loaded, Console.Error.WriteLine);
            var facts = bundle.Facts;
            var summary = new
            {
                binarySha256 = facts.Model.Image.Sha256,
                metadataVersion = facts.Model.MetadataVersion,
                symbols = new
                {
                    source = facts.Model.Image.DebugSymbolSource ?? "none",
                    sha256 = facts.Model.Image.DebugSymbolSha256,
                    functions = facts.Model.Image.DebugFunctionSymbols.Count,
                },
                timings = facts.Timings,
                checks = facts.Checks.All,
            };
            File.WriteAllText(Path.Combine(output, "summary.json"), JsonSerializer.Serialize(summary, Json), new UTF8Encoding(false));
            FactsWriter.Write(facts, output);
            foreach (var check in facts.Checks.All)
            {
                var mark = check.Severity == "Info" ? "  " : check.Passed ? "✓ " : check.Severity == "Error" ? "✗ " : "! ";
                Console.WriteLine($"{mark}{check.Name}: {check.Violations}/{check.Total} — {check.Detail}");
                foreach (var sample in check.Samples) Console.WriteLine($"      {sample}");
            }
            return facts.Checks.AnyErrors ? 1 : 0;
        }
        return RunBasicFacts(loaded.Model, loaded.Registration, output);
    }

    private static int RunBasicFacts(ProgramModel model, RegistrationInfo regInfo, string output)
    {
        var functions = FunctionTable.Build(model.Image);
        var (registrations, problems) = RegistrationReader.Read(model, regInfo.Code, regInfo.Metadata, regInfo.Version);

        string RegionOf(ulong address) => model.Image.SectionAt(address)?.Name switch
        {
            "il2cpp" => "Managed",
            ".text" => "Runtime",
            ".plt" => "Plt",
            _ => "Other",
        };

        FactsWriter.Tsv(Path.Combine(output, "functions.tsv"),
            ["start", "end", "region", "evidence", "lsda_regions", "import", "entries"],
            functions.Ranges.Select(f => new[]
            {
                $"0x{f.Start:x}",
                $"0x{f.End:x}",
                RegionOf(f.Start),
                f.Evidence.ToString(),
                f.ExceptionRegions.Length.ToString(),
                "",
                string.Join(";", registrations.At(f.Start).Select(e => $"{e.Kind}={e.Method?.ToString() ?? e.Detail ?? e.Index.ToString()}")),
            }));

        FactsWriter.Tsv(Path.Combine(output, "rgctx.tsv"),
            ["image", "token", "index", "kind", "value"],
            registrations.Rgctx.OrderBy(p => p.Key.Image, StringComparer.Ordinal).ThenBy(p => p.Key.Token)
                .SelectMany(p => p.Value.Select((r, i) => new[]
                {
                    p.Key.Image,
                    $"0x{p.Key.Token:x8}",
                    i.ToString(),
                    r.Kind.ToString(),
                    r.Value?.ToString() ?? "",
                })));

        var summary = new
        {
            format = model.Image.Format.ToString(),
            instructionSet = model.DataLayout.InstructionSet.ToString(),
            targetAbi = model.DataLayout.TargetAbi.ToString(),
            metadataVersion = model.MetadataVersion,
            registrationVersion = regInfo.Version,
            codeRegistration = $"0x{regInfo.Code:x}",
            metadataRegistration = $"0x{regInfo.Metadata:x}",
            functions = functions.Ranges.Count,
            fdeSkipped = functions.Skipped.Count,
            registrationEntries = registrations.Entries.Count,
            registrationAddresses = registrations.ByAddress.Count,
            registrationProblems = problems,
            methodEntries = registrations.Entries.Count(e => e.Kind == EntryKind.Method),
            genericMethodEntries = registrations.Entries.Count(e => e.Kind == EntryKind.GenericMethod),
        };
        File.WriteAllText(Path.Combine(output, "summary.json"), JsonSerializer.Serialize(summary, Json), new UTF8Encoding(false));
        Console.WriteLine($"format={model.Image.Format} isa={model.DataLayout.InstructionSet} abi={model.DataLayout.TargetAbi} functions={functions.Ranges.Count} skipped={functions.Skipped.Count} entries={registrations.Entries.Count} problems={problems.Count}");
        return 0;
    }

    private static int RunSsa(string binaryPath, string metadataPath, string[] rest)
    {
        string? symbolsPath = null;
        var dumpEh = false;
        var addrTokens = new List<string>();
        for (var i = 0; i < rest.Length; i++)
        {
            if (rest[i] == "--symbols")
            {
                if (i + 1 >= rest.Length) throw new InvalidDataException("--symbols 缺少文件路径");
                symbolsPath = Path.GetFullPath(rest[++i]);
            }
            else if (rest[i] == "--eh")
            {
                dumpEh = true;
            }
            else if (rest[i].StartsWith("--", StringComparison.Ordinal))
            {
                throw new InvalidDataException($"未知参数：{rest[i]}");
            }
            else
            {
                addrTokens.Add(rest[i]);
            }
        }
        var entries = Hex(addrTokens.ToArray());
        if (entries.Length == 0) return Usage();
        var options = symbolsPath is null ? null : new Cpp2CS.Options.RecoveryOptions { SymbolsFile = symbolsPath };
        var bundle = FactsBuilder.Build(binaryPath, metadataPath, options: options);
        var facts = bundle.Facts;
        var lifter = dumpEh
            ? new FunctionLifter(bundle.Machine, facts) { InlinesClosures = true, NormalizesExceptions = true }
            : new FunctionLifter(bundle.Machine, facts);
        foreach (var entry in entries)
        {
            Console.WriteLine($"== 0x{entry:x} {string.Join(" | ", facts.EntriesAt(entry).Select(e => e.ToString()))}");
            var lifted = dumpEh
                ? lifter.Lift(lifter.ControlFlow(entry), null, null, simplify: true, promoteFrameSlots: false)
                : lifter.Lift(entry);
            foreach (var error in lifted.Errors) Console.WriteLine($"  ! {error}");
            if (dumpEh) EhAuditCommand.PrintNormalizedShape(lifted.Function, Console.Out);
            Console.Write(lifted.Function);
        }
        return 0;
    }

    private static int RunSpine(string binaryPath, string metadataPath, string[] options)
    {
        string? assemblyFilter = null;
        string? symbolsPath = null;
        for (var i = 0; i < options.Length; i++)
        {
            if (options[i] == "--assembly" && i + 1 < options.Length) assemblyFilter = options[++i];
            else if (options[i] == "--symbols" && i + 1 < options.Length) symbolsPath = Path.GetFullPath(options[++i]);
            else throw new InvalidDataException($"未知参数：{options[i]}");
        }

        var watch = Stopwatch.StartNew();
        var runOptions = symbolsPath is null ? null : new Cpp2CS.Options.RecoveryOptions { SymbolsFile = symbolsPath };
        var bundle = FactsBuilder.Build(binaryPath, metadataPath, Console.Error.WriteLine, runOptions);
        var facts = bundle.Facts;
        var types = new ManagedTypes(facts.Model, facts.Layouts);
        var abi = facts.Base.Abi;
        var engine = new KernelEngine(bundle.Machine, facts, types, abi);
        var methodEntries = new MethodEntries(facts, types);

        var targets = new List<(MethodRef Method, ulong Entry)>();
        foreach (var assembly in facts.Model.Assemblies)
        {
            if (assemblyFilter is not null && !string.Equals(assembly.Name, assemblyFilter, StringComparison.OrdinalIgnoreCase))
                continue;
            foreach (var type in assembly.Types)
            {
                foreach (var method in type.Methods)
                {
                    if (methodEntries.ForDefinition(method) is { } witness)
                        targets.Add((witness.Instance, witness.Address));
                }
            }
        }

        var roundDist = new SortedDictionary<int, int>();
        var decisionDist = new Dictionary<RuleDecisionStatus, int>();
        var succeeded = 0;
        var failed = 0;
        var crashed = 0;
        var maxRounds = 0;
        var noRuntimeMethods = 0;
        var noRuntimeDirectCalls = 0;
        var noRuntimeUnboundDirectCalls = 0;
        var failureSamples = new List<string>();
        var rejectedSamples = new List<string>();
        var unboundSamples = new List<string>();

        foreach (var (method, entry) in targets)
        {
            try
            {
                var result = engine.Run(method, entry);
                roundDist[result.Rounds] = roundDist.GetValueOrDefault(result.Rounds) + 1;
                if (result.Rounds > maxRounds) maxRounds = result.Rounds;
                foreach (var d in result.Decisions)
                {
                    decisionDist[d.Status] = decisionDist.GetValueOrDefault(d.Status) + 1;
                    if (d.Status is RuleDecisionStatus.Rejected or RuleDecisionStatus.Conflict && rejectedSamples.Count < 20)
                        rejectedSamples.Add($"{method} @0x{d.Address:x} [{d.Status}] {d.CatalogId}: {d.Reason}");
                }

                if (result.Succeeded && result.GraphG is { } graph)
                {
                    succeeded++;
                    var allCalls = graph.Blocks.SelectMany(b => b.Statements).OfType<Call>().ToArray();
                    var hasRuntimeHelper = allCalls.Any(c =>
                        c.Kind is CallKind.Indirect or CallKind.TailIndirect
                        || (c.Target is Const t && facts.Helpers.At(t.Value) is { Kind: not HelperKind.Unknown and not HelperKind.Import }));
                    if (!hasRuntimeHelper)
                    {
                        noRuntimeMethods++;
                        foreach (var c in allCalls)
                        {
                            if (c.Op?.Kind == OpKind.Import) continue;
                            if (c.Kind is CallKind.Direct or CallKind.Tail && c.Target is Const tc && facts.Registrations.BodyMethodsAt(tc.Value).Length > 0)
                            {
                                noRuntimeDirectCalls++;
                                var hasIdentity = c.Resolved is not null;
                                var sig = hasIdentity ? abi.Machine(c.Resolved!, out _) : null;
                                var narrowed = sig is not null && sig.InputPieces()
                                    .Where(p => p.Piece.Register.Bank is Bank.Gpr or Bank.Vec)
                                    .All(p => c.CapturedIndex(p.Piece.Register, p.Piece.Width) >= 0);
                                if (!hasIdentity || !narrowed)
                                {
                                    noRuntimeUnboundDirectCalls++;
                                    unboundSamples.Add($"{method} -> call@0x{c.Address:x} target=0x{tc.Value:x} resolved={c.Resolved} narrowed={narrowed}");
                                }
                            }
                        }
                    }
                }
                else
                {
                    failed++;
                    if (failureSamples.Count < 20)
                        failureSamples.Add($"{method} (0x{entry:x}): {result.Failure?.Reason ?? "unknown"}");
                }
            }
            catch (Exception ex)
            {
                crashed++;
                failureSamples.Add($"CRASH {method} (0x{entry:x}): {ex.GetType().Name}: {ex.Message}");
            }
        }

        Console.WriteLine($"targets={targets.Count} succeeded={succeeded} failed={failed} crashed={crashed} maxRounds={maxRounds} elapsed={watch.Elapsed.TotalSeconds:F2}s");
        Console.WriteLine("rounds: " + string.Join(", ", roundDist.Select(p => $"{p.Key}={p.Value}")));
        Console.WriteLine("decisions: " + string.Join(", ", decisionDist.OrderBy(p => p.Key).Select(p => $"{p.Key}={p.Value}")));
        Console.WriteLine($"noRuntimeMethods={noRuntimeMethods} directCalls={noRuntimeDirectCalls} unboundOrUnnarrowed={noRuntimeUnboundDirectCalls}");
        foreach (var s in unboundSamples) Console.WriteLine("  UNBOUND: " + s);
        foreach (var s in rejectedSamples) Console.WriteLine("  REJECT: " + s);
        foreach (var s in failureSamples) Console.WriteLine("  FAIL: " + s);
        return crashed == 0 && noRuntimeUnboundDirectCalls == 0 ? 0 : 1;
    }
}
