using System.Globalization;
using System.Text.RegularExpressions;
using Mono.Cecil;
using Mono.Cecil.Cil;

namespace Cpp2CS.Pipeline;

/// <summary>方法与成员在不同程序集之间的身份。元数据令牌每次写出都重新编号，不能用来对齐。</summary>
internal static partial class MemberIdentity
{
    /// <summary>带签名的全名，泛型方法再加泛型参数个数；同一个程序集里各不相同。</summary>
    public static string Of(MethodReference method) =>
        Name(method) + (method.HasGenericParameters ? $"`{method.GenericParameters.Count}" : "");

    public static string Name(MemberReference member) => Modifiers().Replace(member.FullName, "");

    /// <summary>自定义修饰符不属于源码里的签名，骨架也不写它。</summary>
    [GeneratedRegex(@" mod(req|opt)\([^)]*\)")]
    private static partial Regex Modifiers();
}

/// <summary>方法体里与平台、写法无关的几类内容。</summary>
public enum ShapeAspect { Calls, Fields, Constants, Regions }

/// <summary>两个方法体在一类内容上的差别。</summary>
public enum ShapeDifference
{
    Same,
    /// <summary>内容相同，只是先后次序不同：块的排列随编译器而变，不说明写错。</summary>
    Order,
    Content,
}

/// <summary>一次调用的目标。</summary>
/// <param name="Name">带类型实参的全名。</param>
/// <param name="Definition">定义的身份，形如“程序集|<see cref="MemberIdentity.Of"/>”；解析不到时为 null。</param>
/// <param name="Signature">去掉名字之后的形状：有没有接收者、参数与返回类型。</param>
/// <param name="Arguments">类型实参，类的在前、方法的在后，以“|”隔开。</param>
/// <param name="SharedArguments">按共享代码的规则换过的类型实参：引用类型与类型参数换成 System.Object，枚举换成同底层类型的占位枚举。</param>
public sealed record CallTarget(string Name, string? Definition, string Signature, string Arguments = "|", string SharedArguments = "|");

/// <summary>
/// 方法体用到的调用、字段、常量和异常区，按指令次序排列。不记指令的写法：call 与 callvirt、短形式与长形式、
/// 整数常量的宽度都不区分，局部变量、分支和栈上的搬运不计。
/// </summary>
public sealed record MethodShape(IReadOnlyList<CallTarget> Targets, IReadOnlyList<string> Fields, IReadOnlyList<string> Constants, IReadOnlyList<string> Regions)
{
    private readonly string[] calls = [.. Targets.Select(t => t.Name)];

    public IReadOnlyList<string> Of(ShapeAspect aspect) => aspect switch
    {
        ShapeAspect.Calls => calls,
        ShapeAspect.Fields => Fields,
        ShapeAspect.Constants => Constants,
        _ => Regions,
    };

    public ShapeDifference Compare(MethodShape other, ShapeAspect aspect)
    {
        var (left, right) = (Of(aspect), other.Of(aspect));
        return left.SequenceEqual(right) ? ShapeDifference.Same
            : left.Order(StringComparer.Ordinal).SequenceEqual(right.Order(StringComparer.Ordinal)) ? ShapeDifference.Order : ShapeDifference.Content;
    }

    /// <summary>left 比 right 多出来的各项，重复的按次数算。</summary>
    public static IReadOnlyList<T> Except<T>(IEnumerable<T> left, IEnumerable<T> right) where T : notnull
    {
        var counts = right.GroupBy(r => r).ToDictionary(g => g.Key, g => g.Count());
        var rest = new List<T>();
        foreach (var item in left)
            if (counts.GetValueOrDefault(item) is > 0 and var count) counts[item] = count - 1;
            else rest.Add(item);
        return rest;
    }

    internal static MethodShape Read(MethodDefinition method, Func<MethodReference, string?> definition)
    {
        var (calls, fields, constants) = (new List<CallTarget>(), new List<string>(), new List<string>());
        foreach (var instruction in method.Body.Instructions)
            switch (instruction.Operand)
            {
                case MethodReference target:
                    calls.Add(new(MemberIdentity.Name(target), definition(target),
                        $"{target.HasThis}|{string.Join(',', target.Parameters.Select(p => MemberIdentity.Name(p.ParameterType)))}|{MemberIdentity.Name(target.ReturnType)}",
                        Arguments(target, t => t.FullName), Arguments(target, Shared)));
                    break;
                case FieldReference field: fields.Add(MemberIdentity.Name(field)); break;
                case string text: constants.Add("\"" + text + "\""); break;
                case float single: constants.Add(single.ToString("R", CultureInfo.InvariantCulture) + "f"); break;
                case double real: constants.Add(real.ToString("R", CultureInfo.InvariantCulture) + "d"); break;
                default:
                    if (Integer(instruction) is { } value) constants.Add(value.ToString(CultureInfo.InvariantCulture));
                    break;
            }
        return new(calls, fields, constants, [.. method.Body.ExceptionHandlers.Select(h => h.HandlerType == ExceptionHandlerType.Catch ? $"catch {h.CatchType.FullName}" : h.HandlerType.ToString().ToLowerInvariant())]);
    }

    private static string Arguments(MethodReference method, Func<TypeReference, string> name)
    {
        string Join(IGenericInstance? instance) => instance is null ? "" : string.Join(',', instance.GenericArguments.Select(name));
        return $"{Join(method.DeclaringType as GenericInstanceType)}|{Join(method as GenericInstanceMethod)}";
    }

    private static string Shared(TypeReference type)
    {
        if (type.IsGenericParameter || !type.IsValueType) return "System.Object";
        if (type is GenericInstanceType instance) return $"{instance.ElementType.FullName}<{string.Join(',', instance.GenericArguments.Select(Shared))}>";
        // 元数据里共享枚举的占位类型叫 System.Int32Enum 等，按底层类型取名。
        return !type.IsPrimitive && type.Resolve() is { IsEnum: true } definition
            ? $"System.{definition.Fields.First(f => !f.IsStatic).FieldType.Name}Enum" : type.FullName;
    }

    private static long? Integer(Instruction instruction) => instruction.OpCode.Code switch
    {
        Code.Ldc_I4_M1 => -1,
        >= Code.Ldc_I4_0 and <= Code.Ldc_I4_8 => instruction.OpCode.Code - Code.Ldc_I4_0,
        Code.Ldc_I4_S => (sbyte)instruction.Operand,
        Code.Ldc_I4 => (int)instruction.Operand,
        Code.Ldc_I8 => (long)instruction.Operand,
        _ => null,
    };
}

/// <summary>一个目录里的程序集：令牌与身份互查，读取方法体的内容。</summary>
internal sealed class AssemblyDirectory : IDisposable
{
    private sealed record Loaded(ModuleDefinition? Module, Dictionary<int, MethodDefinition> ByToken, Dictionary<string, MethodDefinition> ByIdentity);

    private readonly string directory;
    private readonly DefaultAssemblyResolver resolver = new();
    private readonly Dictionary<string, Loaded> modules = [];
    private readonly Dictionary<(string Module, string Name), string?> definitions = [];

    public AssemblyDirectory(string directory)
    {
        this.directory = directory;
        // 只在这个目录里解析，不落到运行本程序的框架上。
        foreach (var path in resolver.GetSearchDirectories()) resolver.RemoveSearchDirectory(path);
        resolver.AddSearchDirectory(directory);
    }

    public static string FileOf(string module) => module.EndsWith(".dll", StringComparison.OrdinalIgnoreCase) ? module : module + ".dll";

    /// <summary>跨目录的身份：程序集名加方法的身份。</summary>
    public static string Identity(string module, MethodReference method) => $"{module}|{MemberIdentity.Of(method)}";

    public MethodDefinition? Method(string module, int token) => Load(module).ByToken.GetValueOrDefault(token);

    public MethodDefinition? Method(string module, string identity) => Load(module).ByIdentity.GetValueOrDefault(identity);

    public MethodShape? Shape(MethodDefinition method) => method.HasBody ? MethodShape.Read(method, Definition) : null;

    private string? Definition(MethodReference reference)
    {
        var element = reference.GetElementMethod();
        var key = (element.Module.Name, element.FullName);
        if (!definitions.TryGetValue(key, out var known))
            definitions[key] = known = Exists(element.DeclaringType) && element.Resolve() is { } resolved ? Identity(resolved.Module.Name, resolved) : null;
        return known;
    }

    /// <summary>裁剪过的目录可能缺少被引用的程序集，数组的方法没有定义。</summary>
    private bool Exists(TypeReference type) => type.GetElementType() is var element && !type.IsArray
        && (element.Scope is not AssemblyNameReference name || File.Exists(Path.Combine(directory, name.Name + ".dll")));

    private Loaded Load(string name)
    {
        if (modules.TryGetValue(name, out var loaded)) return loaded;
        var path = Path.Combine(directory, FileOf(name));
        var module = File.Exists(path) ? ModuleDefinition.ReadModule(path, new() { AssemblyResolver = resolver }) : null;
        loaded = new(module, [], []);
        foreach (var method in module?.GetTypes().SelectMany(t => t.Methods) ?? [])
        {
            loaded.ByToken.Add(method.MetadataToken.ToInt32(), method);
            if (!loaded.ByIdentity.TryAdd(Identity(name, method), method)) throw new InvalidDataException($"{path}：两个方法的签名相同，{MemberIdentity.Of(method)}");
        }
        return modules[name] = loaded;
    }

    public void Dispose()
    {
        foreach (var loaded in modules.Values) loaded.Module?.Dispose();
        resolver.Dispose();
    }
}
