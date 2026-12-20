using Cpp2CS.Input;

namespace Cpp2CS.Judge.Execution;

internal static class ClassConstructorCensus
{
    public static int Run(string binary, string metadata, string prefix, string? symbols)
    {
        var facts = FactsBuilder.Build(binary, metadata, options: new RecoveryOptions { SymbolsFile = symbols }, derived: null);
        var index = new WorldIndex(facts, new ManagedTypes(facts.Model, facts.Layouts));
        using var proof = new ClassConstructorProof(index);
        using var report = File.CreateText(prefix + ".census.tsv");
        using var benign = File.CreateText(prefix + ".benign.tsv");
        using var eager = File.CreateText(prefix + ".eager.tsv");
        const string header = "class\tcctor\tinstructions\tstaticBytes\tobjects";
        benign.WriteLine(header);
        report.WriteLine(header + "\tassembly\tindex\tresult\tpc\tdetail\tcalls");
        eager.WriteLine("class\tcctor\tassembly\tindex");
        var counts = new Dictionary<ProofStatus, int>();
        foreach (var type in facts.Model.Types.Where(ClassInitialization.HasClassConstructor))
        {
            var methods = type.Methods.Where(m => m.Name == ".cctor").ToArray();
            var key = $"{type.FullName}\t0x{methods[0].Address:x}";
            if (index.EagerTypes.Contains(type))
            {
                eager.WriteLine($"{key}\t{type.Assembly}\t{type.Index}");
                continue;
            }
            var result = methods.Length == 1 ? proof.Check(methods[0])
                : new ConstructorResult(ProofStatus.Unsupported, 0, 0, 0, 0, "多个静态构造", "");
            var row = $"{key}\t{result.Instructions}\t{result.StaticBytes}\t{result.Objects}";
            if (result.Status == ProofStatus.Benign) benign.WriteLine(row);
            report.WriteLine($"{row}\t{type.Assembly}\t{type.Index}\t{result.Status}\t0x{result.Pc:x}\t{Clean(result.Detail)}\t{Clean(result.Calls)}");
            counts[result.Status] = counts.GetValueOrDefault(result.Status) + 1;
        }
        // 入口内的静态引用只作诊断，不能用来替代实际执行的路径。
        using var targets = File.CreateText(prefix + ".targets.tsv");
        targets.WriteLine("body\tsite\ttarget\tfrozen\tevidence\tregistered\tinternal");
        foreach (var body in proof.Entered.Order())
        {
            var i = facts.Code.EntryIndex(body);
            if (i < 0) continue;
            foreach (var edge in facts.Scan.Of(i))
            {
                if (edge.Kind is not (RefKind.Call or RefKind.TailCall)) continue;
                var helper = facts.Helpers.FrozenAt(edge.Target);
                var methods = index.MethodsAt(edge.Target);
                var implementations = facts.InternalCalls.At(edge.Target);
                targets.WriteLine($"0x{body:x}\t0x{edge.Site:x}\t0x{edge.Target:x}\t{helper?.ToString() ?? "未收录"}\t{helper?.Evidence}\t{methods.Count}:{methods.FirstOrDefault()}\t{implementations.Length}:{implementations.FirstOrDefault()}");
            }
        }
        Console.WriteLine($"候选 {counts.Values.Sum()}");
        foreach (var status in Enum.GetValues<ProofStatus>()) Console.WriteLine($"{status}\t{counts.GetValueOrDefault(status)}");
        return 0;

        static string Clean(string value) => value.Replace('\t', ' ').Replace('\r', ' ').Replace('\n', ' ');
    }
}
