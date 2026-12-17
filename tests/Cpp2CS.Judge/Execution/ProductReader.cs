using System.Collections.Concurrent;
using System.Globalization;
using System.Text.Json;
using Cpp2CS.Facts;
using Cpp2CS.Model;
using Mono.Cecil;
using Mono.Cecil.Cil;

namespace Cpp2CS.Judge.Execution;

/// <summary>只读产物目录：解析 emitted.tsv、publication.jsonl，加载 assemblies/*.dll 并映射到程序模型。</summary>
internal sealed class ProductReader : IDisposable
{
    internal sealed record EmittedRow(string Assembly, string Namespace, string Type, ulong Address, string Method, uint Token, string Role);
    internal sealed record PublicationEntry(ulong? Address, string Method, string Assembly, uint Token, string? Cil);

    private sealed class Resolver(string directory) : IAssemblyResolver
    {
        private readonly Dictionary<string, AssemblyDefinition> loaded = new(StringComparer.Ordinal);

        public void Register(AssemblyDefinition assembly)
        {
            loaded[assembly.Name.Name] = assembly;
            loaded[assembly.MainModule.Name] = assembly;
        }

        public AssemblyDefinition Resolve(AssemblyNameReference name) => Resolve(name, new ReaderParameters());

        public AssemblyDefinition Resolve(AssemblyNameReference name, ReaderParameters parameters)
        {
            if (loaded.TryGetValue(name.Name, out var known)) return known;
            foreach (var candidate in new[] { Path.Combine(directory, name.Name + ".dll"), Path.Combine(directory, name.Name) })
            {
                if (!File.Exists(candidate)) continue;
                var assembly = AssemblyDefinition.ReadAssembly(candidate, new ReaderParameters { InMemory = true, AssemblyResolver = this });
                Register(assembly);
                return assembly;
            }
            throw new AssemblyResolutionException(name);
        }

        public void Dispose() { }
    }

    private readonly Resolver resolver;
    private readonly List<AssemblyDefinition> assemblies = [];
    private readonly Dictionary<(string Module, uint Token), MethodDefinition> methodsByToken = new();
    private readonly HashSet<(string Module, uint Token)> published = new();
    private readonly ConcurrentDictionary<MethodDefinition, bool> unrecovered = new();
    private readonly ConcurrentDictionary<MethodDefinition, bool> illegal = new();

    public string Root { get; }
    public IReadOnlyList<EmittedRow> Emitted { get; }
    public IReadOnlyList<PublicationEntry> Publications { get; }
    public IReadOnlyDictionary<TypeDefinition, TypeDef> Types { get; }
    public IReadOnlyDictionary<MethodDefinition, MethodDef> Methods { get; }
    public IReadOnlyDictionary<FieldDefinition, FieldDef> Fields { get; }

    private ProductReader(string root, List<EmittedRow> emitted, List<PublicationEntry> publications,
        Resolver resolver, List<AssemblyDefinition> assemblies,
        Dictionary<TypeDefinition, TypeDef> types, Dictionary<MethodDefinition, MethodDef> methods, Dictionary<FieldDefinition, FieldDef> fields)
    {
        Root = root;
        Emitted = emitted;
        Publications = publications;
        this.resolver = resolver;
        this.assemblies = assemblies;
        Types = types;
        Methods = methods;
        Fields = fields;
        foreach (var row in emitted) published.Add((Path.GetFileName(row.Assembly), row.Token));
        foreach (var assembly in assemblies)
        {
            var module = assembly.MainModule;
            foreach (var type in module.GetTypes())
                foreach (var method in type.Methods)
                    methodsByToken[(module.Name, method.MetadataToken.ToUInt32())] = method;
        }
    }

    public static ProductReader Load(string directory, ProgramModel model, ManagedTypes managedTypes)
    {
        if (!Directory.Exists(directory)) throw new InvalidDataException($"找不到产物目录 {directory}");
        var emittedPath = Path.Combine(directory, "emitted.tsv");
        var publicationPath = Path.Combine(directory, "publication.jsonl");
        if (!File.Exists(emittedPath)) throw new InvalidDataException($"缺少 {emittedPath}");
        if (!File.Exists(publicationPath)) throw new InvalidDataException($"缺少 {publicationPath}");
        var emitted = new List<EmittedRow>();
        foreach (var raw in File.ReadLines(emittedPath))
        {
            if (raw.Length == 0) continue;
            var columns = raw.Split('\t');
            if (columns.Length < 7) throw new InvalidDataException($"emitted.tsv 行字段不足：{raw}");
            emitted.Add(new EmittedRow(columns[0], columns[1], columns[2], ParseAddress(columns[3]), columns[4], ParseToken(columns[5]), columns[6]));
        }
        var publications = new List<PublicationEntry>();
        foreach (var raw in File.ReadLines(publicationPath))
        {
            if (raw.Length == 0) continue;
            using var document = JsonDocument.Parse(raw);
            var root = document.RootElement;
            ulong? address = root.TryGetProperty("address", out var a) && a.ValueKind == JsonValueKind.String ? ParseAddress(a.GetString()!) : null;
            var method = root.GetProperty("method").GetString() ?? "";
            var assembly = root.GetProperty("assembly").GetString() ?? "";
            var tokenElement = root.GetProperty("token");
            var token = tokenElement.ValueKind == JsonValueKind.Number ? tokenElement.GetUInt32()
                : ParseToken(tokenElement.GetString() ?? "0");
            var cil = root.TryGetProperty("cil", out var c) && c.ValueKind == JsonValueKind.String ? c.GetString() : null;
            publications.Add(new PublicationEntry(address, method, assembly, token, cil));
        }

        var resolver = new Resolver(Path.Combine(directory, "assemblies"));
        var assemblies = new List<AssemblyDefinition>();
        var assembliesDirectory = Path.Combine(directory, "assemblies");
        if (!Directory.Exists(assembliesDirectory)) throw new InvalidDataException($"缺少 {assembliesDirectory}");
        foreach (var path in Directory.GetFiles(assembliesDirectory, "*.dll").OrderBy(p => p, StringComparer.Ordinal))
        {
            var assembly = AssemblyDefinition.ReadAssembly(path, new ReaderParameters { InMemory = true, AssemblyResolver = resolver });
            resolver.Register(assembly);
            assemblies.Add(assembly);
        }

        var supplements = new Dictionary<string, MethodDef>(StringComparer.Ordinal);
        foreach (var entry in StandardLibrarySupplements.Applicable(managedTypes))
        {
            var method = entry.Method;
            supplements.TryAdd($"{method.Owner.FullName}::{MethodKey(method.Name, method.GenericParameters.Count, method.Parameters.Select(p => ModelTypeKey(p.Type)), ModelTypeKey(method.ReturnType))}", method);
        }
        var types = new Dictionary<TypeDefinition, TypeDef>();
        var methods = new Dictionary<MethodDefinition, MethodDef>();
        var fields = new Dictionary<FieldDefinition, FieldDef>();
        var modules = assemblies.ToDictionary(a => a.MainModule.Name, a => a.MainModule, StringComparer.Ordinal);
        foreach (var image in model.Assemblies)
        {
            if (!modules.TryGetValue(image.Name, out var module)) continue;
            var modelTypes = model.Types.Where(t => t.Assembly == image.Name).ToArray();
            var byKey = new Dictionary<string, TypeDef>(StringComparer.Ordinal);
            foreach (var type in modelTypes) byKey.TryAdd(ModelDefName(type), type);
            foreach (var created in module.GetTypes())
            {
                if (!byKey.TryGetValue(CecilTypeKey(created), out var matched)) continue;
                types[created] = matched;
                var modelMethods = new Dictionary<string, MethodDef>(StringComparer.Ordinal);
                foreach (var method in matched.Methods)
                    modelMethods.TryAdd(MethodKey(method.Name, method.GenericParameters.Count,
                        method.Parameters.Select(p => ModelTypeKey(p.Type)), ModelTypeKey(method.ReturnType)), method);
                foreach (var createdMethod in created.Methods)
                {
                    var key = MethodKey(createdMethod.Name, createdMethod.GenericParameters.Count,
                        createdMethod.Parameters.Select(p => CecilTypeKey(p.ParameterType)), CecilTypeKey(createdMethod.ReturnType));
                    if (modelMethods.TryGetValue(key, out var modelMethod)) methods[createdMethod] = modelMethod;
                    else if (supplements.TryGetValue($"{matched.FullName}::{key}", out var supplemental)) methods[createdMethod] = supplemental;
                }
                var modelFields = new Dictionary<string, FieldDef>(StringComparer.Ordinal);
                foreach (var field in matched.Fields)
                    modelFields.TryAdd(field.Name + "|" + ModelTypeKey(field.Type), field);
                foreach (var createdField in created.Fields)
                    if (modelFields.TryGetValue(createdField.Name + "|" + CecilTypeKey(createdField.FieldType), out var modelField))
                        fields[createdField] = modelField;
            }
        }
        return new ProductReader(Path.GetFullPath(directory), emitted, publications, resolver, assemblies, types, methods, fields);
    }

    private static string ModelDefName(TypeDef type) =>
        type.DeclaringType is { } outer ? ModelDefName(outer) + "/" + type.Name : type.Namespace.Length == 0 ? type.Name : type.Namespace + "." + type.Name;

    private static string ModelTypeKey(TypeRef type) => type switch
    {
        PrimitiveRef p => p.Name == "void" ? "System.Void" : p.Name == "nint" ? "System.IntPtr" : p.Name,
        GenericParameterRef g => (g.IsMethod ? "!!" : "!") + g.Position,
        DefinitionRef d => ModelDefName(d.Definition) + (d.Arguments.Count > 0 ? "<" + string.Join(",", d.Arguments.Select(ModelTypeKey)) + ">" : ""),
        ArrayRef a => ModelTypeKey(a.Element) + (a.Rank == 1 ? (a.IsVector ? "[]" : "[*]") : "[" + new string(',', a.Rank - 1) + "]"),
        PointerRef p => ModelTypeKey(p.Element) + "*",
        ByRefRef r => ModelTypeKey(r.Element) + "&",
        _ => type.ToString() ?? "",
    };

    private static string CecilTypeKey(TypeReference type) => type switch
    {
        GenericParameter g => (g.Type == GenericParameterType.Method ? "!!" : "!") + g.Position,
        GenericInstanceType g => CecilTypeKey(g.ElementType) + "<" + string.Join(",", g.GenericArguments.Select(CecilTypeKey)) + ">",
        ArrayType a => CecilTypeKey(a.ElementType) + (a.Rank == 1 ? (a.IsVector ? "[]" : "[*]") : "[" + new string(',', a.Rank - 1) + "]"),
        PointerType p => CecilTypeKey(p.ElementType) + "*",
        ByReferenceType r => CecilTypeKey(r.ElementType) + "&",
        PinnedType p => CecilTypeKey(p.ElementType),
        IModifierType m => CecilTypeKey(m.ElementType),
        FunctionPointerType => "System.IntPtr",
        _ => type.FullName,
    };

    private static string MethodKey(string name, int genericCount, IEnumerable<string> parameters, string result) =>
        $"{name}`{genericCount}({string.Join(",", parameters)}):{result}";

    private static ulong ParseAddress(string text)
    {
        var value = text.StartsWith("0x", StringComparison.OrdinalIgnoreCase) ? text[2..] : text;
        if (!ulong.TryParse(value, NumberStyles.AllowHexSpecifier, CultureInfo.InvariantCulture, out var parsed))
            throw new InvalidDataException($"无效地址：{text}");
        return parsed;
    }

    private static uint ParseToken(string text)
    {
        var value = text.StartsWith("0x", StringComparison.OrdinalIgnoreCase) ? text[2..] : text;
        if (!uint.TryParse(value, NumberStyles.AllowHexSpecifier, CultureInfo.InvariantCulture, out var parsed))
            throw new InvalidDataException($"无效令牌：{text}");
        return parsed;
    }

    public MethodDefinition? FindMethod(string assembly, uint token) =>
        methodsByToken.TryGetValue((Path.GetFileName(assembly), token), out var method) ? method : null;

    public bool IsPublished(MethodDefinition method) =>
        method.HasBody && published.Contains((method.Module.Name, method.MetadataToken.ToUInt32())) && !IsUnrecovered(method);

    public bool IsUnrecovered(MethodDefinition method)
    {
        if (unrecovered.TryGetValue(method, out var known)) return known;
        var result = method.CustomAttributes.Any(a => a.Constructor.DeclaringType?.FullName == "Cpp2CS.Unrecovered");
        if (!result && method.HasBody)
        {
            foreach (var instruction in method.Body.Instructions)
            {
                if (instruction.OpCode != OpCodes.Call || instruction.Operand is not MethodReference reference) continue;
                var element = reference.GetElementMethod();
                var declaring = element.DeclaringType;
                if (declaring is not null && (declaring.FullName == "Cpp2CS.Unrecovered"
                        || declaring.Namespace.StartsWith("Cpp2CS", StringComparison.Ordinal) && declaring.Name == "Unrecovered")
                    && element.Name is "Fail" or "At" or "Value" or "Ref")
                {
                    result = true;
                    break;
                }
            }
        }
        return unrecovered[method] = result;
    }

    public bool IsIllegal(MethodDefinition method)
    {
        if (illegal.TryGetValue(method, out var known)) return known;
        return illegal[method] = method.CustomAttributes.Any(a => a.Constructor.DeclaringType?.FullName == "Cpp2CS.Illegal");
    }

    public void Dispose()
    {
        foreach (var assembly in assemblies) assembly.Dispose();
        resolver.Dispose();
    }
}
