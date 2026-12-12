using System.Reflection;

using System.Collections.Concurrent;

namespace Cpp2CS.Model;

/// <summary>托管值在 IL 求值栈上的类别。</summary>
public enum TypeKind { Void, Bool, Int, Float, Double, Reference, Pointer, Struct }

/// <summary>字段访问：字段与按接收者实参代入后的字段类型。</summary>
public sealed record FieldAccess(FieldRef Field, TypeRef Type);

/// <summary>
/// L3 使用的托管类型视图：基元宽度与符号、枚举底层类型、可赋值关系，以及按运行时布局（<see cref="ITypeLayouts"/>）把访存偏移解释为字段。
/// </summary>
public sealed partial class ManagedTypes
{
    private readonly Dictionary<string, TypeDef> corlib = new();
    private readonly ConcurrentDictionary<string, MethodDef> supplementalCorlibMethods = new(StringComparer.Ordinal);

    public ManagedTypes(ProgramModel model, ITypeLayouts layouts)
    {
        Model = model;
        Layouts = layouts;
        foreach (var type in model.Types.Where(t => t.Assembly == "mscorlib.dll" && t.DeclaringType is null)) corlib.TryAdd(type.FullName, type);
        Object = Corlib("System.Object");
        String = Corlib("System.String");
        Boolean = Corlib("System.Boolean");
        Char = Corlib("System.Char");
        SByte = Corlib("System.SByte");
        Byte = Corlib("System.Byte");
        Int16 = Corlib("System.Int16");
        UInt16 = Corlib("System.UInt16");
        Int32 = Corlib("System.Int32");
        UInt32 = Corlib("System.UInt32");
        Int64 = Corlib("System.Int64");
        UInt64 = Corlib("System.UInt64");
        Single = Corlib("System.Single");
        Double = Corlib("System.Double");
        IntPtr = Corlib("System.IntPtr");
        RuntimeTypeHandle = Corlib("System.RuntimeTypeHandle");
        RuntimeFieldHandle = Corlib("System.RuntimeFieldHandle");
        RuntimeMethodHandle = Corlib("System.RuntimeMethodHandle");
    }

    public ProgramModel Model { get; }
    public ITypeLayouts Layouts { get; }
    public DefinitionRef Object { get; }
    public DefinitionRef String { get; }
    public DefinitionRef Boolean { get; }
    public DefinitionRef Char { get; }
    public DefinitionRef SByte { get; }
    public DefinitionRef Byte { get; }
    public DefinitionRef Int16 { get; }
    public DefinitionRef UInt16 { get; }
    public DefinitionRef Int32 { get; }
    public DefinitionRef UInt32 { get; }
    public DefinitionRef Int64 { get; }
    public DefinitionRef UInt64 { get; }
    public DefinitionRef Single { get; }
    public DefinitionRef Double { get; }
    public DefinitionRef IntPtr { get; }
    public DefinitionRef RuntimeTypeHandle { get; }
    public DefinitionRef RuntimeFieldHandle { get; }
    public DefinitionRef RuntimeMethodHandle { get; }

    public DefinitionRef Corlib(string fullName) => new(corlib[fullName], []);
    public TypeDef? CorlibDefinition(string fullName) => corlib.GetValueOrDefault(fullName);

    /// <summary>IL2CPP 共享实参：引用归为 object，枚举归为同底层类型的共享枚举，值类型实参递归处理。</summary>
    public TypeRef SharedGenericArgument(TypeRef type) => IsReferenceType(type) ? Object : type switch
    {
        DefinitionRef { Definition.IsEnum: true } e when SharedEnum(e) is { } shared => shared,
        DefinitionRef { Arguments.Count: > 0 } value => value with { Arguments = value.Arguments.Select(SharedGenericArgument).ToArray() },
        _ => type,
    };

    private DefinitionRef? SharedEnum(DefinitionRef e) =>
        CorlibDefinition($"System.{PrimitiveName(Underlying(e))}Enum") is { IsEnum: true } shared
        && Underlying(new DefinitionRef(shared, [])).Equals(Underlying(e)) ? new DefinitionRef(shared, []) : null;

    /// <summary>反查入口时，共享代表及调用方开放参数的原生布局都不能唯一指认托管实参。</summary>
    public (bool Owner, bool Method) AmbiguousParameters(MethodRef entry, MethodRef caller)
    {
        if (entry.TypeArguments.Count + entry.MethodArguments.Count == 0) return default;
        var arguments = entry.TypeArguments.Concat(entry.MethodArguments);
        if (arguments.Any(SharedTypes.IsFullyShared) && SharedTypes.MatchesFullSharingContext(Model, entry))
            return (entry.TypeArguments.Count > 0, entry.MethodArguments.Count > 0);
        var canonical = arguments.All(a => TypeRefs.SameInstantiation(a, SharedGenericArgument(a)));
        return (entry.TypeArguments.Any(Ambiguous), entry.MethodArguments.Any(Ambiguous));

        bool Ambiguous(TypeRef a) => canonical && RepresentsOthers(a) || caller.TypeArguments.Any(t => FromCaller(t, a))
            || caller.MethodArguments.Any(t => FromCaller(t, a));

        bool FromCaller(TypeRef argument, TypeRef entryArgument) => argument.Contains(t => t is GenericParameterRef parameter
            && entryArgument.Contains(part => CouldBind(parameter, part)));

        // 无绑定的开放证明只知道引用/值约束，不能把当前机器入口当作固定的类型常量。
        static bool CouldBind(GenericParameterRef parameter, TypeRef part) =>
            parameter is { NativeShared: false, Binding.Layout: { } layout } ? TypeRefs.SameInstantiation(part, layout)
            : ValueRepresentation.IsReference(parameter) is not { } source || ValueRepresentation.IsReference(part) is not { } target || source == target;

        bool RepresentsOthers(TypeRef type) => type switch
        {
            DefinitionRef d when d.Definition == Object.Definition => true,
            DefinitionRef { Definition.IsEnum: true } e => SharedEnum(e)?.Definition == e.Definition,
            DefinitionRef { Definition.IsValueType: true } d => d.Arguments.Any(RepresentsOthers),
            _ => false,
        };
    }

    /// <summary>mscorlib 中 owner 类型名为 name、参数类型依次为 parameters 的方法；元数据中缺失时按固定补入清单补出声明（K5），仍没有时为 null。</summary>
    public MethodRef? CorlibMethod(string owner, string name, params TypeRef[] parameters) =>
        CorlibDefinition(owner)?.Methods.FirstOrDefault(m => m.Name == name && m.GenericParameters.Count == 0
            && m.Parameters.Select(p => p.Type).SequenceEqual(parameters)) is { } method
            ? new MethodRef(method, [], [])
            : StandardLibrarySupplements.TryGet(this, supplementalCorlibMethods, owner, name, parameters);

    /// <summary>System 命名空间的基元类型名（Int32、Boolean……），其他为 null。</summary>
    public static string? PrimitiveName(TypeRef type) => type is DefinitionRef d && ValueRepresentation.Primitive(d) is not null ? d.Definition.Name : null;

    public static bool IsVoid(TypeRef type) => ValueRepresentation.Primitive(type)?.Kind == TypeKind.Void;

    public static bool IsMulticastDelegate(TypeDef definition) =>
        definition.Assembly == "mscorlib.dll" && definition.FullName == "System.MulticastDelegate";

    /// <summary>Nullable 没有值时装箱为 null；引用和开放形参的装箱也无法单凭操作证明非空。</summary>
    public static bool AlwaysBoxesToObject(TypeRef? type) => type is DefinitionRef { Definition: { IsValueType: true } d }
        && d.FullName != "System.Nullable" && !IsVoid(type);

    /// <summary>非托管指针值与原生整数；不包含需要保持 GC 跟踪的托管引用地址。</summary>
    public static bool IsNativePointer(TypeRef type) => type is PointerRef || ValueRepresentation.Primitive(type)?.Kind == TypeKind.Pointer;

    /// <summary>枚举的底层整数类型；非枚举原样返回。</summary>
    public static TypeRef Underlying(TypeRef type) =>
        type is DefinitionRef { Definition: { IsEnum: true } definition } ? definition.Fields.FirstOrDefault(f => !f.IsStatic)?.Type
            ?? throw new InvalidDataException($"枚举 {type} 没有 value__ 字段") : type;

    public static bool IsReferenceType(TypeRef type) => ValueRepresentation.IsReference(type) == true;

    /// <summary>托管值类别；没有固定布局见证的开放参数为 null。</summary>
    public TypeKind? Kind(TypeRef type) => ValueRepresentation.Kind(type);

    /// <summary>值的字节数（结构体为实例数据大小）；无法确定为 -1。</summary>
    public int Size(TypeRef type) => ValueRepresentation.Size(type, Layouts);

    /// <summary>标量在原生存储中的位宽（bool 为 8）；无法确定为 -1。</summary>
    public int Bits(TypeRef type) => ValueRepresentation.ScalarBits(type, Kind(type), Layouts);

    public static bool IsSigned(TypeRef type) => ValueRepresentation.Primitive(Underlying(type))?.SignedInteger == true;

    public DefinitionRef Integer(int bits, bool signed) => bits switch
    {
        8 => signed ? SByte : Byte,
        16 => signed ? Int16 : UInt16,
        32 => signed ? Int32 : UInt32,
        64 => signed ? Int64 : UInt64,
        _ => throw new ArgumentOutOfRangeException(nameof(bits), bits, "整数位宽"),
    };

    /// <summary>合流时两个托管引用均可赋给的类型。已知继承或接口关系时保留更具体的类型。</summary>
    public TypeRef? CommonReference(TypeRef a, TypeRef b)
    {
        if (!IsReferenceType(a) || !IsReferenceType(b)) return null;
        if (a.Equals(b)) return TypeRefs.Representations.Equals(a, b) ? a : Object;
        if (CanAssignRepresentation(a, b)) return b;
        if (CanAssignRepresentation(b, a)) return a;
        for (TypeRef? current = a; current is DefinitionRef type; current = type.Definition.BaseType?.Substitute(type.Arguments, []))
            if (CanAssignRepresentation(b, current)) return current;
        return Object;
    }

    // 原生槽位中的同形泛型还需共享同一参数来源和布局见证。托管赋值本身不依赖该见证。
    public bool CanAssignRepresentation(TypeRef from, TypeRef to) =>
        IsAssignable(from, to, native: true);

    /// <summary>from 的值能否不经转换赋给 to；按元数据处理继承、接口及引用实参的泛型变体。</summary>
    public bool IsAssignable(TypeRef from, TypeRef to) => IsAssignable(from, to, native: false);

    private bool IsAssignable(TypeRef from, TypeRef to, bool native)
    {
        if (TypeRefs.SameInstantiation(from, to, native)) return true;
        if (native && from.Equals(to)) return false;
        if (!IsReferenceType(from) || !IsReferenceType(to)) return false;
        if (to.Equals(Object)) return true;
        if (from is GenericParameterRef generic)
            return generic.Parameter?.Constraints.Any(c => IsAssignable(c, to, native)) == true;
        if (from is ArrayRef array)
        {
            // C# 17.2.2/17.2.3、17.6：数组继承 Array；只有 SZARRAY 实现泛型集合接口。
            // 元素协变只允许引用转换，不能把值类型数组当作装箱后的数组。
            if (to is ArrayRef targetArray)
                return array.Rank == targetArray.Rank && array.IsVector == targetArray.IsVector
                    && IsReferenceType(array.Element) && IsReferenceType(targetArray.Element)
                    && IsAssignable(array.Element, targetArray.Element, native);
            if (array is { Rank: 1, IsVector: true } && to is DefinitionRef
                {
                    Definition:
                    {
                        Assembly: "mscorlib.dll", Namespace: "System.Collections.Generic", DeclaringType: null,
                        Name: "IEnumerable`1" or "ICollection`1" or "IList`1" or "IReadOnlyCollection`1" or "IReadOnlyList`1", IsInterface: true
                    }, Arguments: [var element]
                }
                && (TypeRefs.SameInstantiation(array.Element, element, native) || IsReferenceType(array.Element) && IsReferenceType(element) && IsAssignable(array.Element, element, native))) return true;
            return CorlibDefinition("System.Array") is { } definition && IsAssignable(new DefinitionRef(definition, []), to, native);
        }
        return DefinitionAssignable(from, to, native);
    }

    /// <summary>已有装箱对象的引用兼容性；值类型本身仍不允许隐式作为引用赋值。</summary>
    public bool IsBoxAssignable(TypeRef boxed, TypeRef target)
    {
        if (!IsReferenceType(target)) return false;
        if (target.Equals(Object)) return true;
        return boxed is GenericParameterRef parameter ? parameter.Parameter?.Constraints.Any(c => IsAssignable(c, target)) == true
            : DefinitionAssignable(boxed, target, native: false);
    }

    private bool DefinitionAssignable(TypeRef from, TypeRef to, bool native)
    {
        for (TypeRef? current = from; current is DefinitionRef c; current = c.Definition.BaseType?.Substitute(c.Arguments, []))
        {
            if (TypeRefs.SameInstantiation(current, to, native) || to is DefinitionRef target && VariantAssignable(c, target, native)) return true;
            foreach (var itf in c.Definition.Interfaces)
                if (Implements(itf.Substitute(c.Arguments, []), to, native)) return true;
        }
        return false;
    }

    private bool Implements(TypeRef itf, TypeRef target, bool native) =>
        TypeRefs.SameInstantiation(itf, target, native) || itf is DefinitionRef d && (target is DefinitionRef t && VariantAssignable(d, t, native)
            || d.Definition.Interfaces.Any(i => Implements(i.Substitute(d.Arguments, []), target, native)));

    private bool VariantAssignable(DefinitionRef from, DefinitionRef to, bool native)
    {
        if (from.Definition != to.Definition || from.Arguments.Count == 0 || from.Arguments.Count != to.Arguments.Count
            || from.Definition.GenericParameters.Count != from.Arguments.Count
            || !from.Definition.IsInterface && from.Definition.BaseType is not
                DefinitionRef { Definition: { Assembly: "mscorlib.dll", FullName: "System.MulticastDelegate" } }) return false;
        for (var i = 0; i < from.Arguments.Count; i++)
        {
            var source = from.Arguments[i];
            var target = to.Arguments[i];
            if (TypeRefs.SameInstantiation(source, target, native)) continue;
            if (!IsReferenceType(source) || !IsReferenceType(target)) return false;
            var matches = (from.Definition.GenericParameters[i].Attributes & GenericParameterAttributes.VarianceMask) switch
            {
                GenericParameterAttributes.Covariant => IsAssignable(source, target, native),
                GenericParameterAttributes.Contravariant => IsAssignable(target, source, native),
                _ => false,
            };
            if (!matches) return false;
        }
        return true;
    }

    /// <summary>
    /// 接收者 receiver（引用类型的对象，或值类型数据的指针 ByRefRef）中起始于 offset、宽 bytes 字节的字段。
    /// offset 相对接收者指针：引用类型含对象头，值类型指针不含。沿基类链查找；只接受与字段完全重合的访问。
    /// </summary>
    public FieldAccess? InstanceField(TypeRef receiver, int offset, int bytes)
    {
        TypeRef? current = receiver;
        if (receiver is GenericParameterRef { ReferenceBase: { } constraint }) current = constraint;
        if (receiver is ByRefRef { Element: DefinitionRef { Definition.IsValueType: true } value })
        {
            current = value;
            offset += Layouts.DataLayout.ObjectHeaderSize;
        }
        else if (!IsReferenceType(receiver) || receiver is ArrayRef) return null;
        for (; current is DefinitionRef c; current = c.Definition.BaseType?.Substitute(c.Arguments, []))
        {
            if (Layouts.KnownLayout(c) is not { } layout) return null;
            foreach (var slot in layout.Fields)
                if (slot.Offset == offset && Size(slot.Type) == bytes) return new(new FieldRef(slot.Field, c), slot.Type);
            if (c.Definition.IsValueType) break;
        }
        return null;
    }

    /// <summary>类型静态字段块中起始于 offset、宽 bytes 字节的字段。</summary>
    public FieldAccess? StaticField(DefinitionRef owner, int offset, int bytes)
    {
        if (Layouts.KnownLayout(owner) is not { } layout) return null;
        foreach (var slot in layout.Statics)
            // 布局已代入实参；再次替换会把 List<Cell<T>> 的 T 错换成 Cell<T>。
            if (slot.Offset == offset && Size(slot.Type) == bytes) return new(new FieldRef(slot.Field, owner), slot.Type);
        return null;
    }
}
