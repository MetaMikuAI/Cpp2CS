using System.Text;
using System.Text.Encodings.Web;
using System.Text.Json;
using Cpp2CS.Image;
using Cpp2CS.Input;
using Cpp2CS.Machine.Lifting;
using Cpp2CS.Model;
using Cpp2CS.Pipeline;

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
        ["facts", var binary, var metadata, var output] => RunFacts(binary, metadata, output),
        ["ssa", var binary, var metadata, .. var addresses] when addresses.Length > 0 => RunSsa(binary, metadata, Hex(addresses)),
        _ => Usage(),
    };

    private static int Usage()
    {
        Console.Error.WriteLine("""
            用法: cpp2cs facts <binary> <global-metadata.dat> <output>
                  cpp2cs ssa   <binary> <global-metadata.dat> <十六进制入口>...
            """);
        return 2;
    }

    private static ulong[] Hex(string[] options) => options
        .Where(o => o.StartsWith("0x", StringComparison.OrdinalIgnoreCase) || !o.StartsWith("--", StringComparison.Ordinal))
        .Select(a => Convert.ToUInt64(a.StartsWith("0x", StringComparison.OrdinalIgnoreCase) ? a[2..] : a, 16))
        .ToArray();

    private static int RunFacts(string binaryPath, string metadataPath, string output)
    {
        Directory.CreateDirectory(output);
        var loaded = ModelBuilder.LoadModel(binaryPath, metadataPath);
        if (loaded.Model.Image.Machine == ImageMachine.Arm64)
        {
            var bundle = FactsBuilder.Build(loaded, Console.Error.WriteLine);
            var facts = bundle.Facts;
            var summary = new
            {
                binarySha256 = facts.Model.Image.Sha256,
                metadataVersion = facts.Model.MetadataVersion,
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

    private static int RunSsa(string binaryPath, string metadataPath, ulong[] entries)
    {
        var bundle = FactsBuilder.Build(binaryPath, metadataPath);
        var facts = bundle.Facts;
        var lifter = new FunctionLifter(bundle.Machine, facts);
        foreach (var entry in entries)
        {
            Console.WriteLine($"== 0x{entry:x} {string.Join(" | ", facts.EntriesAt(entry).Select(e => e.ToString()))}");
            var lifted = lifter.Lift(entry);
            foreach (var error in lifted.Errors) Console.WriteLine($"  ! {error}");
            Console.Write(lifted.Function);
        }
        return 0;
    }
}
