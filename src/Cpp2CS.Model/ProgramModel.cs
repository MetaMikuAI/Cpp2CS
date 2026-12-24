using System.Collections.Concurrent;
using System.Reflection;
using Cpp2CS.Image;

namespace Cpp2CS.Model;

/// <summary>托管类型引用。泛型实例的 Arguments 按 CLR 规则包含外层类型的实参。</summary>
public abstract record TypeRef;

/// <summary>没有类型定义可对应的类型（目前只有函数指针，按 nint 处理）。</summary>
public sealed record PrimitiveRef(string Name) : TypeRef
{
    public override string ToString() => Name;
}

public sealed record DefinitionRef(TypeDef Definition, IReadOnlyList<TypeRef> Arguments) : TypeRef
{
    public bool Equals(DefinitionRef? other) => other is not null && Definition == other.Definition && Arguments.SequenceEqual(other.Arguments);
    public override int GetHashCode() => Arguments.Aggregate(Definition.Index, (h, a) => HashCode.Combine(h, a));
    public override string ToString() => Arguments.Count == 0 ? Definition.Keyword ?? Definition.FullName : $"{Definition.FullName}<{string.Join(", ", Arguments)}>";
}

public sealed record ArrayRef(TypeRef Element, int Rank) : TypeRef
{
    /// <summary>SZARRAY 与 rank=1 的 ARRAY 是不同的 CLR 类型。</summary>
    public bool IsVector { get; init; } = Rank == 1;
    public override string ToString() => $"{Element}[{(Rank == 1 && !IsVector ? "*" : new string(',', Rank - 1))}]";
}

public sealed record PointerRef(TypeRef Element) : TypeRef
{
    public override string ToString() => $"{Element}*";
}

public sealed record ByRefRef(TypeRef Element) : TypeRef
{
    public override string ToString() => $"ref {Element}";
}

public sealed record GenericParameterRef(string Name, bool IsMethod, int Position) : TypeRef
{
    public GenericParameterDef? Parameter { get; init; }
    /// <summary>当前原生入口已证明使用引用共享 ABI；不改变元数据中的泛型约束。</summary>
    public bool SharedReference => Binding?.Kind == NativeBindingKind.Reference;
    /// <summary>原生实例的标量布局见证；托管输出仍保留类型参数，仅允许复制、默认值和拆箱。</summary>
    public TypeRef? NativeScalar => Binding?.Kind == NativeBindingKind.Scalar ? Binding.Layout : null;
    /// <summary>原生实例的聚合传参布局；只用于完整值复制，不向开放类型参数暴露实例字段。</summary>
    public TypeRef? NativeAggregate => Binding?.Kind == NativeBindingKind.Aggregate ? Binding.Layout : null;
    /// <summary>登记为完全共享入口；引用实参传值，值实参传存储地址，大小由 RGCTX 给出。</summary>
    public bool NativeShared => Binding?.Kind == NativeBindingKind.Shared;
    public NativeBinding? Binding { get; init; }
    public DefinitionRef? ReferenceBase => Parameter?.Constraints.OfType<DefinitionRef>().FirstOrDefault(t => !t.Definition.IsValueType
        && !t.Definition.IsInterface && t.Definition.FullName is not ("System.Object" or "System.ValueType" or "System.Enum"));
    public bool IsReferenceConstrained => (Parameter?.Attributes & GenericParameterAttributes.ReferenceTypeConstraint) != 0 && Parameter is not null
        || ReferenceBase is not null;
    public bool IsReference => SharedReference || IsReferenceConstrained;
    // 约束是参数的语义信息，不改变其名称和槽位身份。
    public bool Equals(GenericParameterRef? other) => other is not null && Name == other.Name && IsMethod == other.IsMethod && Position == other.Position;
    public override int GetHashCode() => HashCode.Combine(Name, IsMethod, Position);
    public override string ToString() => Name;
}

public static class TypeRefs
{
    /// <summary>类型里出现类型形参（还没有代入实参）。</summary>
    public static bool ContainsGenericParameter(this TypeRef type) => type switch
    {
        GenericParameterRef => true,
        DefinitionRef d => d.Arguments.Any(ContainsGenericParameter),
        ArrayRef a => ContainsGenericParameter(a.Element),
        PointerRef p => ContainsGenericParameter(p.Element),
        ByRefRef r => ContainsGenericParameter(r.Element),
        _ => false,
    };

    /// <summary>两个类型引用是否为同一运行时实例：开放参数须来自同一声明者。</summary>
    public static bool SameInstantiation(TypeRef a, TypeRef b) => a.Equals(b) && (a, b) switch
    {
        (GenericParameterRef x, GenericParameterRef y) =>
            (x.Parameter is not null ? ReferenceEquals(x.Parameter, y.Parameter) : ReferenceEquals(x, y)),
        (DefinitionRef x, DefinitionRef y) => x.Arguments.Count == y.Arguments.Count
            && x.Arguments.Zip(y.Arguments).All(p => SameInstantiation(p.First, p.Second)),
        (ArrayRef x, ArrayRef y) => SameInstantiation(x.Element, y.Element),
        (PointerRef x, PointerRef y) => SameInstantiation(x.Element, y.Element),
        (ByRefRef x, ByRefRef y) => SameInstantiation(x.Element, y.Element),
        _ => true,
    };

    /// <summary>以类与方法实参代入泛型参数；实参不足的参数保持原样。</summary>
    public static TypeRef Substitute(this TypeRef type, IReadOnlyList<TypeRef> typeArguments, IReadOnlyList<TypeRef> methodArguments) => type switch
    {
        GenericParameterRef { IsMethod: false } g when g.Position < typeArguments.Count => typeArguments[g.Position],
        GenericParameterRef { IsMethod: true } g when g.Position < methodArguments.Count => methodArguments[g.Position],
        DefinitionRef { Arguments.Count: > 0 } d => d with { Arguments = d.Arguments.Select(a => a.Substitute(typeArguments, methodArguments)).ToArray() },
        ArrayRef a => a with { Element = a.Element.Substitute(typeArguments, methodArguments) },
        PointerRef p => p with { Element = p.Element.Substitute(typeArguments, methodArguments) },
        ByRefRef r => r with { Element = r.Element.Substitute(typeArguments, methodArguments) },
        _ => type,
    };
}

/// <summary>泛型参数：名称、位置、约束标志（class/struct/new()/协变逆变）与类型约束。</summary>
public sealed class GenericParameterDef
{
    public required string Name { get; init; }
    public required int Position { get; init; }
    public required GenericParameterAttributes Attributes { get; init; }
    public IReadOnlyList<TypeRef> Constraints { get; internal set; } = [];
    public override string ToString() => Name;
}

/// <summary>自定义特性的参数值。Type 为编码时的类型（基元、string、System.Type、枚举、数组）；
/// Value 为基元值、string、TypeRef（typeof）、AttributeValue[]（数组）或 null。</summary>
public sealed record AttributeValue(TypeRef Type, object? Value);

public sealed record CustomAttributeDef(
    MethodDef Constructor,
    IReadOnlyList<AttributeValue> Arguments,
    IReadOnlyList<(FieldDef Field, AttributeValue Value)> Fields,
    IReadOnlyList<(PropertyDef Property, AttributeValue Value)> Properties);

public sealed class AssemblyDef
{
    /// <summary>映像名（含扩展名，如 Assembly-CSharp.dll）。</summary>
    public required string Name { get; init; }
    /// <summary>程序集名（不含扩展名）。</summary>
    public required string AssemblyName { get; init; }
    public required Version Version { get; init; }
    public required string Culture { get; init; }
    /// <summary>公钥令牌，8 字节；无强名称时为空。</summary>
    /// <summary>完整公钥，空表示无强名称。</summary>
    public required byte[] PublicKey { get; init; }
    public IReadOnlyList<CustomAttributeDef> CustomAttributes { get; internal set; } = [];
    public IReadOnlyList<TypeDef> Types { get; internal set; } = [];
    /// <summary>元数据里登记的直接引用；没有这项信息时为 null。</summary>
    public IReadOnlyList<AssemblyDef>? References
    {
        get => references;
        internal set => (references, reachable) = (value, null);
    }
    public override string ToString() => Name;

    private IReadOnlyList<AssemblyDef>? references;
    private Reach? reachable;

    /// <param name="Complete">沿途每个程序集都有引用信息；有一个没有，到不到得了就说不准。</param>
    private sealed record Reach(HashSet<AssemblyDef> Assemblies, bool Complete);

    /// <summary>本程序集里的代码能不能提到 <paramref name="other"/> 里的定义：同一程序集，或沿引用到得了。引用信息不全时不否定。</summary>
    public bool CanReach(AssemblyDef other)
    {
        var reach = LazyInitializer.EnsureInitialized(ref reachable, () =>
        {
            var seen = new HashSet<AssemblyDef> { this };
            var pending = new Queue<AssemblyDef>(seen);
            while (pending.TryDequeue(out var current))
                foreach (var next in current.References ?? [])
                    if (seen.Add(next)) pending.Enqueue(next);
            return new(seen, seen.All(a => a.References is not null));
        });
        return !reach.Complete || reach.Assemblies.Contains(other);
    }

    private (string Name, string? PublicKey)[]? friends;

    /// <summary>
    /// 程序集内可见的范围是否包括 <paramref name="other"/>：同一程序集，或本程序集用 InternalsVisibleTo 授权了它。
    /// 授权按程序集名匹配（不区分大小写）；写了 PublicKey 时公钥也要相同。
    /// </summary>
    public bool SharesInternalsWith(AssemblyDef other)
    {
        if (other == this) return true;
        var list = LazyInitializer.EnsureInitialized(ref friends, () => CustomAttributes
            .Where(a => a.Constructor.Owner is { Namespace: "System.Runtime.CompilerServices", Name: "InternalsVisibleToAttribute" })
            .Select(a => a.Arguments is [{ Value: string friend }] ? friend.Split(',') : null)
            .OfType<string[]>()
            .Select(parts => (Name: parts[0].Trim(), PublicKey: parts.Skip(1).Select(p => p.Split('=', 2)).Where(p => p.Length == 2 && p[0].Trim() == "PublicKey").Select(p => p[1].Trim()).FirstOrDefault()))
            .ToArray());
        return list.Any(f => string.Equals(f.Name, other.AssemblyName, StringComparison.OrdinalIgnoreCase)
            && (f.PublicKey is null || string.Equals(f.PublicKey, Convert.ToHexString(other.PublicKey), StringComparison.OrdinalIgnoreCase)));
    }
}

public sealed class TypeDef
{
    public required int Index { get; init; }
    public required string Assembly { get; init; }
    public required string Namespace { get; init; }
    /// <summary>元数据名，泛型类型带 `N 后缀。</summary>
    public required string Name { get; init; }
    public required uint Token { get; init; }
    public required TypeAttributes Attributes { get; init; }
    public required bool IsValueType { get; init; }
    public required bool IsEnum { get; init; }
    public TypeDef? DeclaringType { get; internal set; }
    /// <summary>本类型声明的泛型参数（嵌套类型按 CLR 规则包含外层类型的参数）。</summary>
    public IReadOnlyList<GenericParameterDef> GenericParameters { get; internal set; } = [];
    public TypeRef? BaseType { get; internal set; }
    public IReadOnlyList<TypeRef> Interfaces { get; internal set; } = [];
    public IReadOnlyList<FieldDef> Fields { get; internal set; } = [];
    public IReadOnlyList<MethodDef> Methods { get; internal set; } = [];
    public IReadOnlyList<PropertyDef> Properties { get; internal set; } = [];
    public IReadOnlyList<EventDef> Events { get; internal set; } = [];
    public IReadOnlyList<TypeDef> NestedTypes { get; internal set; } = [];
    public IReadOnlyList<CustomAttributeDef> CustomAttributes { get; internal set; } = [];
    /// <summary>值类型为实例数据大小（不含对象头），引用类型为含对象头的实例大小；未知为 -1。</summary>
    public int Size { get; internal set; } = -1;
    /// <summary>元数据中的字段打包上限；0 为默认，-1 为未知。</summary>
    public int PackingSize { get; init; } = -1;
    /// <summary>元数据是否使用默认类大小；null 表示尚未读取。</summary>
    public bool? ClassSizeIsDefault { get; init; }
    /// <summary>vtable 槽位到方法；接口方法槽位由运行时按 interface offset 拼接，元数据中为 MethodRef/MethodDef。</summary>
    public IReadOnlyList<MethodRef?> VTable { get; internal set; } = [];
    /// <summary>(接口, 起始槽位)。</summary>
    public IReadOnlyList<(TypeRef Interface, int Offset)> InterfaceOffsets { get; internal set; } = [];

    public bool IsInterface => (Attributes & TypeAttributes.Interface) != 0;
    /// <summary>C# 内建类型关键字（int、string……），其余为 null。</summary>
    public string? Keyword => Namespace != "System" || DeclaringType is not null ? null : Name switch
    {
        "Void" => "void",
        "Boolean" => "bool",
        "Char" => "char",
        "SByte" => "sbyte",
        "Byte" => "byte",
        "Int16" => "short",
        "UInt16" => "ushort",
        "Int32" => "int",
        "UInt32" => "uint",
        "Int64" => "long",
        "UInt64" => "ulong",
        "Single" => "float",
        "Double" => "double",
        "Decimal" => "decimal",
        "String" => "string",
        "Object" => "object",
        "IntPtr" => "nint",
        "UIntPtr" => "nuint",
        _ => null,
    };
    public string SimpleName => Name.IndexOf('`') is var tick and >= 0 ? Name[..tick] : Name;
    public string FullName => DeclaringType is not null ? $"{DeclaringType.FullName}.{SimpleName}" : Namespace.Length == 0 ? SimpleName : $"{Namespace}.{SimpleName}";
    public override string ToString() => FullName;
}

public sealed class FieldDef
{
    public required int Index { get; init; }
    public required TypeDef Owner { get; init; }
    public required string Name { get; init; }
    public required TypeRef Type { get; init; }
    public required FieldAttributes Attributes { get; init; }
    /// <summary>实例字段相对对象起始（引用类型含对象头，值类型已减去对象头）；静态字段相对 static_fields；-1 未知。</summary>
    public required int Offset { get; init; }
    public object? Constant { get; init; }
    /// <summary>HasFieldRVA 字段的初始数据（数组初始化器的源数据），长度为字段类型的大小；其他字段为 null。</summary>
    public byte[]? InitialValue { get; internal set; }
    public uint Token { get; init; }
    public IReadOnlyList<CustomAttributeDef> CustomAttributes { get; internal set; } = [];
    public bool IsStatic => (Attributes & FieldAttributes.Static) != 0;
    public bool IsThreadStatic { get; internal set; }
    public override string ToString() => $"{Owner.FullName}.{Name}";
}

public sealed record ParameterDef(string Name, TypeRef Type, ParameterAttributes Attributes, object? DefaultValue, bool HasDefault)
{
    public uint Token { get; init; }
    public IReadOnlyList<CustomAttributeDef> CustomAttributes { get; internal set; } = [];
    /// <summary>只读引用（C# 的 in、ref readonly）。</summary>
    public bool IsReadOnlyReference => CustomAttributes.Any(IsReadOnlyMarker);
    internal static bool IsReadOnlyMarker(CustomAttributeDef attribute) => attribute.Constructor.Owner is { Namespace: "System.Runtime.CompilerServices", Name: "IsReadOnlyAttribute" };
}

/// <summary>已知 C ABI 导入的库名和精确入口；签名由所属方法描述。</summary>
public sealed record NativeImport(string Library, string EntryPoint)
{
    public System.Runtime.InteropServices.CallingConvention CallingConvention { get; init; } = System.Runtime.InteropServices.CallingConvention.Cdecl;
    public System.Runtime.InteropServices.CharSet CharSet { get; init; } = System.Runtime.InteropServices.CharSet.None;
    public bool ExactSpelling { get; init; } = true;
}

public sealed class MethodDef
{
    public required int Index { get; init; }
    public required TypeDef Owner { get; init; }
    public required string Name { get; init; }
    public required uint Token { get; init; }
    public required MethodAttributes Attributes { get; init; }
    public required MethodImplAttributes ImplAttributes { get; init; }
    public required int Slot { get; init; }
    public NativeImport? NativeImport { get; init; }
    public TypeRef ReturnType { get; internal set; } = new PrimitiveRef("void");
    public IReadOnlyList<ParameterDef> Parameters { get; internal set; } = [];
    public IReadOnlyList<GenericParameterDef> GenericParameters { get; internal set; } = [];
    public IReadOnlyList<CustomAttributeDef> CustomAttributes { get; internal set; } = [];
    /// <summary>返回值参数行（序号 0）的令牌：v31 起 Il2CppMethodDefinition.returnParameterToken；更早版本没有，为 0。</summary>
    public uint ReturnParameterToken { get; init; }
    /// <summary>返回值上的特性（挂在返回值参数令牌上；v31 之前元数据不保存，为空）。</summary>
    public IReadOnlyList<CustomAttributeDef> ReturnAttributes { get; internal set; } = [];
    /// <summary>非共享实现的代码地址（首选基址下的 VA）；0 表示无实现（抽象、extern 或仅有泛型实例）。</summary>
    public ulong Address { get; internal set; }
    /// <summary>按标准库补入清单生成的声明，不是元数据中的定义。</summary>
    public bool IsSupplemental { get; init; }
    /// <summary>补入声明的依据。</summary>
    public string? SupplementalProvenance { get; init; }

    public bool IsStatic => (Attributes & MethodAttributes.Static) != 0;
    public bool IsVirtual => (Attributes & MethodAttributes.Virtual) != 0;
    /// <summary>是否为引用类型实例构造函数。</summary>
    public bool IsReferenceConstructor => Name == ".ctor" && !IsStatic && !Owner.IsValueType;
    public bool IsAbstract => (Attributes & MethodAttributes.Abstract) != 0;
    /// <summary>不改动接收者：声明成 readonly 的结构体的实例方法，或自己声明成 readonly 的方法。编译器在只读存储上调用它时直接传地址，调用别的方法才先复制。</summary>
    public bool IsReadOnlyMember => Owner.IsValueType && !IsStatic && (Owner.CustomAttributes.Any(ParameterDef.IsReadOnlyMarker) || CustomAttributes.Any(ParameterDef.IsReadOnlyMarker));
    /// <summary>派生类可以覆盖：虚方法，不是 final，所在类型也没有封闭。对其他方法 call 与 callvirt 进入同一方法体，callvirt 只多一次判空。</summary>
    public bool IsOverridable => IsVirtual && (Attributes & MethodAttributes.Final) == 0 && (Owner.Attributes & System.Reflection.TypeAttributes.Sealed) == 0;
    public override string ToString() => $"{Owner.FullName}.{Name}";
}

public sealed class PropertyDef
{
    public required string Name { get; init; }
    public required PropertyAttributes Attributes { get; init; }
    public required uint Token { get; init; }
    public MethodDef? Getter { get; init; }
    public MethodDef? Setter { get; init; }
    public IReadOnlyList<CustomAttributeDef> CustomAttributes { get; internal set; } = [];
    public override string ToString() => Name;
}

public sealed class EventDef
{
    public required string Name { get; init; }
    public required TypeRef Type { get; init; }
    public required EventAttributes Attributes { get; init; }
    public required uint Token { get; init; }
    public MethodDef? Add { get; init; }
    public MethodDef? Remove { get; init; }
    public MethodDef? Raise { get; init; }
    public IReadOnlyList<CustomAttributeDef> CustomAttributes { get; internal set; } = [];
    public override string ToString() => Name;
}

/// <summary>方法引用：泛型定义上的方法加上类与方法实参（可能为空）。</summary>
public sealed record MethodRef(MethodDef Method, IReadOnlyList<TypeRef> TypeArguments, IReadOnlyList<TypeRef> MethodArguments)
{
    public static MethodRef Open(MethodDef method) => new(method,
        method.Owner.GenericParameters.Select(p => (TypeRef)new GenericParameterRef(p.Name, false, p.Position) { Parameter = p }).ToArray(),
        method.GenericParameters.Select(p => (TypeRef)new GenericParameterRef(p.Name, true, p.Position) { Parameter = p }).ToArray());

    public bool IsClosed => MethodArguments.Count == Method.GenericParameters.Count
        && Closed(DeclaringType) && MethodArguments.All(Closed);

    private static bool Closed(TypeRef type) => !type.ContainsGenericParameter();

    public bool Equals(MethodRef? other) => other is not null && Method == other.Method && TypeArguments.SequenceEqual(other.TypeArguments) && MethodArguments.SequenceEqual(other.MethodArguments);
    public override int GetHashCode() => MethodArguments.Aggregate(TypeArguments.Aggregate(Method.Index, (h, a) => HashCode.Combine(h, a)), (h, a) => HashCode.Combine(h, a));
    public TypeRef DeclaringType => new DefinitionRef(Method.Owner, TypeArguments);
    public TypeRef Concrete(TypeRef type) => type.Substitute(TypeArguments, MethodArguments);
    /// <summary>
    /// 接收者是同一泛型定义的开放实例（类型参数嵌在实参里）时，调用目标改写为接收者的实例：
    /// 共享占位类型在 C# 里写不出来，具体实例又会让泛型定义引用别的程序集。
    /// </summary>
    public MethodRef OnReceiverInstance(TypeRef? receiverType) =>
        receiverType is DefinitionRef { Arguments: var open } receiver && receiver.Definition == Method.Owner
        && open.Any(a => a.ContainsGenericParameter()) && !open.SequenceEqual(TypeArguments)
            ? this with { TypeArguments = open } : this;
    public override string ToString() => MethodArguments.Count == 0 ? $"{DeclaringType}.{Method.Name}" : $"{DeclaringType}.{Method.Name}<{string.Join(", ", MethodArguments)}>";
}

public sealed record FieldRef(FieldDef Field, TypeRef DeclaringType)
{
    public override string ToString() => $"{DeclaringType}.{Field.Name}";
}

public enum UsageKind { TypeInfo = 1, Il2CppType = 2, MethodDef = 3, FieldInfo = 4, StringLiteral = 5, MethodRef = 6 }

/// <summary>运行时元数据槽位的已解码内容。Value 为 TypeRef / MethodRef / FieldRef / string。</summary>
public sealed record Usage(UsageKind Kind, uint Index, object Value)
{
    public override string ToString() => Kind == UsageKind.StringLiteral ? $"\"{Value}\"" : $"{Kind}({Value})";
}

/// <summary>一段代码的托管所有者：非共享方法或泛型实例（共享实现可对应多个实例）。</summary>
public sealed record CodeOwner(MethodRef Method, bool IsInstance);

public sealed class ProgramModel
{
    public required ImageDocument Image { get; init; }
    public TargetAbi TargetAbi => Image.Format == BinaryFormat.Pe64 ? TargetAbi.Msvc : TargetAbi.Itanium;
    public TargetDataLayout DataLayout => TargetDataLayout.For(Image);
    public required double MetadataVersion { get; init; }
    /// <summary>
    /// 按注册表布局判定的 il2cpp 版本，决定运行时布局与生成器的写法。它可以与元数据文件头不同：
    /// 早期的 2022 版文件头仍是 29，较晚的 2021.3 版文件头是 31。没有另外给出时取文件头。
    /// </summary>
    public double Il2CppVersion { get => il2CppVersion ?? MetadataVersion; init => il2CppVersion = value; }
    private readonly double? il2CppVersion;
    public required IReadOnlyList<AssemblyDef> Assemblies { get; init; }
    public required IReadOnlyList<TypeDef> Types { get; init; }
    public required IReadOnlyList<MethodDef> Methods { get; init; }
    public required IReadOnlyList<FieldDef> Fields { get; init; }
    /// <summary>运行时 Il2CppType 表（metadata registration types）对应的引用。</summary>
    public required IReadOnlyList<TypeRef> RuntimeTypes { get; init; }
    public required IReadOnlyList<MethodRef> MethodSpecs { get; init; }
    public required IReadOnlyList<FieldRef> FieldRefs { get; init; }
    public required IReadOnlyList<string> StringLiterals { get; init; }
    /// <summary>代码地址到托管所有者。</summary>
    public required IReadOnlyDictionary<ulong, IReadOnlyList<CodeOwner>> Code { get; init; }
    private readonly ConcurrentDictionary<ulong, Usage?> slots = new();
    private Dictionary<string, AssemblyDef>? images;

    /// <summary>映像名（TypeDef.Assembly）为 <paramref name="owner"/> 的程序集是否向 <paramref name="caller"/> 开放 internal 成员。</summary>
    public bool SharesInternals(string owner, string caller)
    {
        return owner == caller || AssemblyOf(owner) is { } granting && AssemblyOf(caller) is { } friend && granting.SharesInternalsWith(friend);
    }

    private AssemblyDef? AssemblyOf(string image) => LazyInitializer.EnsureInitialized(ref images, () => Assemblies.ToDictionary(a => a.Name)).GetValueOrDefault(image);

    /// <summary>
    /// 方法的代码从哪些程序集出发提到别的定义：它自己的，和类型实参的——泛型实例的代码会用到实参自己的方法。
    /// 开放的类型参数看这个入口的布局见证。有实参不知道是什么时为 null。
    /// </summary>
    public static string[]? Origins(MethodRef method)
    {
        TypeRef[] arguments = [.. method.TypeArguments, .. method.MethodArguments];
        var images = new SortedSet<string>(StringComparer.Ordinal) { method.Method.Owner.Assembly };
        return arguments.Length == method.Method.Owner.GenericParameters.Count + method.Method.GenericParameters.Count && arguments.All(Collect) ? [.. images] : null;

        bool Collect(TypeRef type)
        {
            switch (type)
            {
                case DefinitionRef definition: images.Add(definition.Definition.Assembly); return definition.Arguments.All(Collect);
                case ArrayRef array: return Collect(array.Element);
                case ByRefRef reference: return Collect(reference.Element);
                case PointerRef pointer: return Collect(pointer.Element);
                case GenericParameterRef parameter: return parameter.Binding?.Layout is { } layout && Collect(layout);
                default: return true;
            }
        }
    }

    /// <summary>从 <paramref name="origins"/> 出发的代码能不能调用 <paramref name="callee"/>：定义所在的程序集沿引用到得了。被调方法的类型实参由调用方给出，不在此列。</summary>
    public bool CanCall(string[]? origins, MethodDef callee) => origins is null || AssemblyOf(callee.Owner.Assembly) is not { } target
        || origins.Any(image => AssemblyOf(image) is not { } from || from.CanReach(target));

    /// <summary>
    /// 读取元数据槽位（v27+：全局变量初值为编码令牌 ((kind&lt;&lt;29)|(index&lt;&lt;1))+1）。
    /// 编码不合法或索引越界返回 null。
    /// </summary>
    public Usage? UsageAt(ulong slot) => slots.GetOrAdd(slot, DecodeSlot);

    private Usage? DecodeSlot(ulong slot)
    {
        Usage? usage = null;
        var mapping = Image.Resolve(slot);
        if (mapping.Kind == AddressKind.FileBacked && mapping.AvailableBytes >= 8 && !mapping.Range!.Executable)
        {
            var value = Image.ReadPointer(slot);
            if (value is { } raw && raw < uint.MaxValue)
            {
                var token = (uint)raw;
                var kind = token >> 29;
                var index = (token & 0x1FFFFFFF) >> 1;
                if (kind is >= 1 and <= 6 && raw == ((kind << 29) | (index << 1)) + 1) usage = DecodeToken(kind, index);
            }
        }
        return usage;
    }

    /// <summary>解析器的实际输入是一次原子读取的槽内容。低位清零的值已经安装，包括零。</summary>
    public static bool IsResolvedUsageWord(ulong word) => (word & 1) == 0;

    public Usage? DecodeUsageWord(ulong word) => word < uint.MaxValue && !IsResolvedUsageWord(word)
        ? DecodeToken((uint)(word >> 29), ((uint)word & 0x1fff_ffff) >> 1) : null;

    public Usage? DecodeToken(uint kind, uint index) => (UsageKind)kind switch
    {
        UsageKind.TypeInfo or UsageKind.Il2CppType when index < RuntimeTypes.Count => new((UsageKind)kind, index, RuntimeTypes[(int)index]),
        UsageKind.MethodDef when index < Methods.Count => new(UsageKind.MethodDef, index, new MethodRef(Methods[(int)index], [], [])),
        UsageKind.FieldInfo when index < FieldRefs.Count => new(UsageKind.FieldInfo, index, FieldRefs[(int)index]),
        UsageKind.StringLiteral when index < StringLiterals.Count => new(UsageKind.StringLiteral, index, StringLiterals[(int)index]),
        UsageKind.MethodRef when index < MethodSpecs.Count => new(UsageKind.MethodRef, index, MethodSpecs[(int)index]),
        _ => null,
    };
}
