using System.Text;
using System.Text.Json;
using Cpp2CS.Image;
using Cpp2CS.Input;
using Cpp2CS.Model;

namespace Cpp2CS.Cli;

internal static class Program
{
    public static int Main(string[] args)
    {
        if (args.Length == 0)
        {
            Console.Error.WriteLine("用法: cpp2cs facts <binary> <global-metadata.dat> <output>");
            return 2;
        }
        return args[0] switch
        {
            "facts" => RunFacts(args[1..]),
            _ => Unknown(args[0]),
        };
    }

    private static int Unknown(string command)
    {
        Console.Error.WriteLine($"未知命令: {command}");
        return 2;
    }

    private static int RunFacts(string[] args)
    {
        if (args.Length != 3)
        {
            Console.Error.WriteLine("用法: cpp2cs facts <binary> <global-metadata.dat> <output>");
            return 2;
        }
        var (binaryPath, metadataPath, output) = (args[0], args[1], args[2]);
        Directory.CreateDirectory(output);

        var (model, regInfo) = ModelBuilder.LoadModel(binaryPath, metadataPath);
        var functions = FunctionTable.Build(model.Image);
        var (registrations, problems) = RegistrationReader.Read(model, regInfo.Code, regInfo.Metadata, regInfo.Version);

        string RegionOf(ulong address) => model.Image.SectionAt(address)?.Name switch
        {
            "il2cpp" => "Managed",
            ".text" => "Runtime",
            ".plt" => "Plt",
            _ => "Other",
        };

        WriteTsv(Path.Combine(output, "functions.tsv"),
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

        WriteTsv(Path.Combine(output, "rgctx.tsv"),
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
        File.WriteAllText(Path.Combine(output, "summary.json"),
            JsonSerializer.Serialize(summary, new JsonSerializerOptions { WriteIndented = true }),
            new UTF8Encoding(false));

        Console.WriteLine($"format={model.Image.Format} isa={model.DataLayout.InstructionSet} abi={model.DataLayout.TargetAbi} functions={functions.Ranges.Count} skipped={functions.Skipped.Count} entries={registrations.Entries.Count} problems={problems.Count}");
        return 0;
    }

    private static void WriteTsv(string path, string[] header, IEnumerable<string[]> rows)
    {
        using var writer = new StreamWriter(path, false, new UTF8Encoding(false));
        writer.WriteLine(string.Join('\t', header));
        foreach (var row in rows)
            writer.WriteLine(string.Join('\t', row.Select(v => v.Replace('\t', ' ').Replace('\n', ' ').Replace('\r', ' '))));
    }
}
