using Mono.Cecil;

namespace Cpp2CS.Output;

/// <summary>在指定文件集内按程序集名解析 Cecil 引用。</summary>
public sealed class AssemblyFileSet : IAssemblyResolver
{
    private readonly Dictionary<string, AssemblyDefinition> assemblies = new(StringComparer.Ordinal);
    private readonly List<ModuleDefinition> modules = [];

    public AssemblyFileSet(IEnumerable<string> files)
    {
        foreach (var file in files)
        {
            var assembly = AssemblyDefinition.ReadAssembly(file, new ReaderParameters { AssemblyResolver = this, InMemory = true });
            assemblies[assembly.Name.Name] = assembly;
            modules.Add(assembly.MainModule);
        }
    }

    public IReadOnlyList<ModuleDefinition> Modules => modules;
    public AssemblyDefinition Resolve(string name) => assemblies[name];
    public AssemblyDefinition Resolve(AssemblyNameReference name) => assemblies.GetValueOrDefault(name.Name)!;
    public AssemblyDefinition Resolve(AssemblyNameReference name, ReaderParameters parameters) => Resolve(name);
    public void Dispose()
    {
        foreach (var module in modules) module.Dispose();
    }
}
