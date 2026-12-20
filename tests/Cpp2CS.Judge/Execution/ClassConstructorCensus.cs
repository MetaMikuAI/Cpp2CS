using Cpp2CS.Input;

namespace Cpp2CS.Judge.Execution;

internal static class ClassConstructorCensus
{
    // 先完成全部草稿执行。已经证明的类不能改变其余候选的冷态前提。
    public static IReadOnlySet<TypeDef> InitializedTypes(ProgramFacts facts, ManagedTypes types)
    {
        var index = new WorldIndex(facts, types);
        using var proof = new ClassConstructorProof(index);
        var initialized = index.EagerTypes.ToHashSet();
        foreach (var (type, _, result) in Inspect(index, proof))
            if (result?.Status == ProofStatus.Benign) initialized.Add(type);
        return initialized;
    }

    private static IEnumerable<(TypeDef Type, ulong Entry, ConstructorResult? Result)> Inspect(
        WorldIndex index, ClassConstructorProof proof)
    {
        foreach (var type in index.Facts.Model.Types.Where(ClassInitialization.HasClassConstructor))
        {
            var methods = type.Methods.Where(m => m.Name == ".cctor").ToArray();
            var result = index.EagerTypes.Contains(type) ? null
                : methods.Length == 1 ? proof.Check(methods[0])
                : new ConstructorResult(ProofStatus.Unsupported, 0, 0, 0, 0, "多个静态构造", "");
            yield return (type, methods[0].Address, result);
        }
    }

    public static int Run(string binary, string metadata, string prefix, string? symbols)
    {
        var facts = FactsBuilder.Build(binary, metadata, options: new RecoveryOptions { SymbolsFile = symbols }, derived: null);
        var index = new WorldIndex(facts, new ManagedTypes(facts.Model, facts.Layouts));
        using var proof = new ClassConstructorProof(index);
        using var report = File.CreateText(prefix + ".census.tsv");
        using var benign = File.CreateText(prefix + ".benign.tsv");
        using var eager = File.CreateText(prefix + ".eager.tsv");
        using var loads = File.CreateText(prefix + ".loads.tsv");
        loads.WriteLine("index\tpc\taddress\tsize\tsection");
        var reads = new List<ClassConstructorProof.GuardLoad>();
        proof.ObservedGuardLoad += reads.Add;
        const string header = "class\tcctor\tinstructions\tstaticBytes\tobjects";
        benign.WriteLine(header);
        report.WriteLine(header + "\tassembly\tindex\tresult\tpc\tdetail\tcalls");
        eager.WriteLine("class\tcctor\tassembly\tindex");
        var counts = new Dictionary<ProofStatus, int>();
        foreach (var (type, entry, result) in Inspect(index, proof))
        {
            var key = $"{type.FullName}\t0x{entry:x}";
            if (result == null)
            {
                eager.WriteLine($"{key}\t{type.Assembly}\t{type.Index}");
                continue;
            }
            foreach (var read in reads)
            {
                var section = facts.Model.Image.SectionAt(read.Address);
                loads.WriteLine($"{type.Index}\t0x{read.Pc:x}\t0x{read.Address:x}\t{read.Size}\t{section?.Name}");
            }
            reads.Clear();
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
