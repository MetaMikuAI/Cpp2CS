using static Cpp2CS.Pipeline.RecoveryReport;

namespace Cpp2CS.Pipeline;

internal static class DecompileStage
{
    internal static int Write(RecoveryRequest request, ProgramModel model, Skeleton skeleton, string sourceAssemblies,
        IEnumerable<MethodRecoveryResult> emitted, IEnumerable<MethodRecoveryResult> partialEmitted,
        MethodRecoveryResult[] results, MethodDef[] methods, Action<string> Log)
    {
        var output = request.Output;
        var noSource = request.NoSource;
        var sourceLayout = request.SourceLayout;
        var list = request.Methods;
        var namespaces = request.Namespaces;
        var assembliesFilter = request.Assemblies;
        var types = request.TypeNames();
        var all = request.All || assembliesFilter is not null;
        IDecompileTransformProvider? transforms = null;
        // 占位程序集只在有类型反编译失败时才写出。
        var stubDirectory = new Lazy<string>(() =>
        {
            var directory = Path.Combine(output, "assemblies-stubs");
            new Skeleton(model).Write(directory);
            return directory;
        });
        Func<string>? stubs = request.KeepGoing ? () => stubDirectory.Value : null;
        var sources = Path.Combine(output, "src");
        if (Directory.Exists(sources)) Directory.Delete(sources, true);
        Directory.CreateDirectory(sources);
        if (noSource) return 0;
        var invalid = Path.GetInvalidFileNameChars();
        var files = 0;
        var sourceTypes = sourceLayout == "project"
            ? model.Types.Where(t => t.DeclaringType is null && (list is not null ? methods.Any(m => Top(m.Owner) == t)
                : (all || (types is not null ? types.Contains(t.FullName) : InNamespaces(t, namespaces))) && (assembliesFilter is null || assembliesFilter.Contains(t.Assembly, StringComparer.Ordinal))))
            : emitted.Concat(partialEmitted).Concat(results.Where(r => r.Declaration is not null)).Select(r => Top(r.Method.Method.Owner)).Distinct();
        var sourceGroups = sourceTypes.GroupBy(t => t.Assembly).ToDictionary(g => g.Key, g => g.Select(t => (t.Namespace, t.SimpleName)).ToHashSet());
        var sourceAssemblyNames = sourceLayout == "project" && all
            ? model.Assemblies.Select(a => a.Name).Where(a => assembliesFilter is null || assembliesFilter.Contains(a, StringComparer.Ordinal))
            : sourceGroups.Keys.AsEnumerable();
        var selected = methods.ToHashSet();
        var published = emitted.Concat(partialEmitted).Select(r => r.Method.Method)
            .Where(m => selected.Contains(m) && (m.Attributes & System.Reflection.MethodAttributes.SpecialName) == 0)
            .ToLookup(m => m.Owner.Assembly, m => skeleton.Method(m).MetadataToken.ToInt32());
        foreach (var assemblyName in sourceAssemblyNames)
        {
            var visibleMethods = published[assemblyName].ToHashSet();
            var wanted = sourceGroups.GetValueOrDefault(assemblyName) ?? [];
            if (sourceLayout == "project")
            {
                var count = SourceProject.Write(Path.Combine(sourceAssemblies, Skeleton.ImageFileName(assemblyName)), sourceAssemblies, sources,
                    t => all || wanted.Contains((t.Namespace, t.Name)), transforms, stubs, visibleMethods);
                files += count;
                Log($"C# {assemblyName}：{count} 个类型文件，累计 {files}");
                continue;
            }
            foreach (var source in Decompilation.Decompile(Path.Combine(sourceAssemblies, Skeleton.ImageFileName(assemblyName)), sourceAssemblies,
                t => wanted.Contains((t.Namespace, t.Name)) || t.FullName == "Cpp2CS.NativeImports", false, transforms: transforms, stubs: stubs, includeMarkers: true, visibleMethods: visibleMethods))
            {
                File.WriteAllText(Path.Combine(sources, new string((assemblyName + "_" + source.TypeName).Select(c => invalid.Contains(c) ? '_' : c).ToArray()) + ".cs"), source.Source);
                files++;
            }
        }
        if (stubDirectory.IsValueCreated)
        {
            // 反编译器可能还映射着这些文件；留下目录不影响工程，引用的是 assemblies。
            try { Directory.Delete(stubDirectory.Value, true); }
            catch (Exception e) when (e is IOException or UnauthorizedAccessException) { Log($"占位程序集目录留在 {stubDirectory.Value}：{e.Message}"); }
        }
        return files;
    }
}
