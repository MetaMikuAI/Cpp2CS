using System.Reflection;

namespace Cpp2CS.Facts;

/// <summary>
/// 按 libil2cpp 的 LayoutFieldsLocked 和 LayoutFields 计算字段布局，区分 2021.3 与 2022.3 的嵌套值类型对齐。
/// 非泛型类型运行时直接使用元数据中的偏移与实例大小，这里同样采用元数据值，并保留算法重算结果用于全量核对；
/// 泛型实例运行时才计算布局，这里按同一算法以代入实参后的字段类型计算。
/// 要点：从父类的 actualSize（而非对齐后的 instance_size）开始排布（clang 复用尾部填充）；
/// 含引用的类型忽略 packing；非泛型的显式布局取元数据偏移；无实例字段的值类型大小为 1。
/// </summary>
public sealed class FieldLayouts : ITypeLayouts
{
    private const int EmptyStructSize = 1;
    private readonly ProgramModel model;
    private readonly bool naturalFieldAlignment;
    private readonly object gate = new();
    private sealed record Area(IReadOnlyList<FieldSlot> Fields, int Size, int Actual, int Alignment)
    {
        public int NaturalAlignment { get; init; }
        public static readonly Area Unknown = new([], -1, -1, -1);
    }

    private sealed record Instance(Area Area, bool References, bool Metadata)
    {
        public TypeLayout? Complete;
    }

    private readonly record struct LayoutKey(DefinitionRef Type, bool Metadata)
    {
        public bool Equals(LayoutKey other) => Metadata == other.Metadata && TypeRefs.Representations.Equals(Type, other.Type);
        public override int GetHashCode() => HashCode.Combine(Type, Metadata);
    }

    private readonly Dictionary<LayoutKey, Instance> instances = [];
    private readonly HashSet<LayoutKey> active = [];

    public FieldLayouts(ProgramModel model)
    {
        this.model = model;
        naturalFieldAlignment = model.Image.RuntimeSeries is { Major: 2021, Minor: 3 };
    }
    public TargetDataLayout DataLayout => model.DataLayout;

    private int DeclaredInstanceSize(TypeDef type) => type.IsValueType ? type.Size + DataLayout.ObjectHeaderSize : type.Size;

    /// <summary>实例大小和对齐均已确定的类型布局。</summary>
    public TypeLayout? Of(DefinitionRef type) => KnownLayout(type) is { InstanceSize: >= 0, MinimumAlignment: > 0 } layout ? layout : null;

    public TypeLayout? KnownLayout(DefinitionRef type) => Layout(type, preferMetadata: true);

    /// <summary>按算法重算（不采用元数据值），用于核对。</summary>
    public TypeLayout? Compute(DefinitionRef type) => Layout(type, preferMetadata: false) is { InstanceSize: >= 0, MinimumAlignment: > 0 } layout ? layout : null;

    private TypeLayout? Layout(DefinitionRef type, bool preferMetadata)
    {
        lock (gate)
        {
            if (InstanceOf(type, preferMetadata) is not { } instance) return null;
            if (instance.Complete is { } cached) return cached;
            // 两种静态存储区各自从零开始排布，不使用实例 packing。此时自身的实例大小已进入缓存。
            var fields = type.Definition.Fields.Where(f => f.IsStatic && (f.Attributes & FieldAttributes.Literal) == 0).ToArray();
            var statics = LayoutFields(type, fields.Where(f => !f.IsThreadStatic), 0, 1, 0, false, preferMetadata);
            var threads = LayoutFields(type, fields.Where(f => f.IsThreadStatic), 0, 1, 0, false, preferMetadata);
            return instance.Complete = new TypeLayout
            {
                DataLayout = DataLayout, Type = type, InstanceSize = instance.Area.Size, ActualSize = instance.Area.Actual, MinimumAlignment = instance.Area.Alignment,
                HasReferences = instance.References, FromMetadata = instance.Metadata, Fields = instance.Area.Fields,
                Statics = instance.Metadata ? statics.Fields.Select(s => s.Field.Offset >= 0 ? s with { Offset = s.Field.Offset } : s).ToArray() : statics.Fields,
                StaticSize = statics.Size, ThreadStatics = threads.Fields, ThreadStaticsComplete = threads.Size >= 0,
            };
        }
    }

    private Instance? InstanceOf(DefinitionRef type, bool preferMetadata)
    {
        if (type.Definition.GenericParameters.Count != type.Arguments.Count) return null;
        var key = new LayoutKey(type, preferMetadata);
        if (instances.TryGetValue(key, out var cached)) return cached;
        if (!active.Add(key)) throw new InvalidDataException($"布局递归：{type}");
        try { return instances[key] = BuildInstance(type, preferMetadata); }
        finally { active.Remove(key); }
    }

    private Instance BuildInstance(DefinitionRef type, bool preferMetadata)
    {
        var definition = type.Definition;
        var generic = type.Arguments.Count != 0;
        var parent = definition.BaseType?.Substitute(type.Arguments, []) as DefinitionRef;
        var inherited = parent is null ? null : InstanceOf(parent, preferMetadata);
        var references = inherited?.References ?? false;
        if (parent is not null && inherited is not { Area.Size: >= 0 }) return new(Area.Unknown, references, false);
        var actual = inherited is null
            ? DataLayout.ObjectHeaderSize
            : DataLayout.ReusesBaseTailPadding ? inherited.Area.Actual : inherited.Area.Size;
        var alignment = parent is null ? DataLayout.PointerSize : definition.IsValueType ? 1 : inherited!.Area.Alignment;
        var fields = definition.Fields.Where(f => !f.IsStatic).ToArray();
        var packing = Math.Max(definition.PackingSize, 0);
        var unknownReferences = false;
        foreach (var field in fields)
        {
            var member = field.Type.Substitute(type.Arguments, []);
            var source = ManagedTypes.Underlying(member is GenericParameterRef { NativeAggregate: { } aggregate } ? aggregate : member);
            if (source is DefinitionRef { Arguments.Count: 0 } marker && SharedTypes.IsFullyShared(marker)) unknownReferences = true;
            else if (ManagedTypes.IsReferenceType(source)) references = true;
            else if (source is DefinitionRef { Definition.IsValueType: true } value && ValueRepresentation.Primitive(value) is not { Kind: not TypeKind.Void })
            {
                var nested = InstanceOf(value, preferMetadata);
                references |= nested?.References ?? false;
                unknownReferences |= nested is not { Area.Size: >= 0 };
            }
            else if (source is GenericParameterRef { NativeScalar: null }) unknownReferences = true;
        }
        var explicitLayout = (definition.Attributes & TypeAttributes.ExplicitLayout) != 0;
        if (generic && explicitLayout) return new(Area.Unknown, references, false);
        var area = LayoutFields(type, fields, actual, alignment, references ? 0 : packing, explicitLayout, preferMetadata);
        if (!references && unknownReferences && packing > 0)
        {
            // 一个尚未确定的实参可能关闭 packing。只保留两种实际布局都给出相同偏移的前缀。
            var unpacked = LayoutFields(type, fields, actual, alignment, 0, explicitLayout, preferMetadata);
            area = Area.Unknown with { Fields = area.Fields.Zip(unpacked.Fields).TakeWhile(p => p.First.Offset == p.Second.Offset).Select(p => p.First).ToArray() };
        }
        var metadata = preferMetadata && !generic && definition.Size > 0;
        if (area.Size >= 0)
        {
            var size = fields.Length == 0 && definition.IsValueType ? DataLayout.ObjectHeaderSize + EmptyStructSize : area.Size;
            var end = fields.Length == 0 && definition.IsValueType ? size : area.Actual;
            if (definition.Fields.Count == 0 && !definition.IsValueType && inherited is not null) size = inherited.Area.Size;
            size = ExplicitClassSize(definition, generic, UpdateForGeneric(definition, generic, size), end);
            area = area with { Size = size, Actual = definition.Fields.Count == 0 || generic || definition.ClassSizeIsDefault != false ? end : size };
        }
        if (metadata)
            area = area with { Size = DeclaredInstanceSize(definition),
                Fields = area.Fields.Select(s => MetadataOffset(s.Field) is { } n ? s with { Offset = n } : s).ToArray() };
        return new(area, references, metadata);
    }

    /// <summary>元数据中的实例字段偏移，换算为含对象头的对象相对偏移；未知返回 null。</summary>
    private int? MetadataOffset(FieldDef field)
    {
        if (field.Offset < 0) return null;
        return field.Owner.IsValueType && !field.IsStatic ? field.Offset + DataLayout.ObjectHeaderSize : field.Offset;
    }

    /// <summary>
    /// 非泛型类型声明了 StructLayout(Size = N)（元数据 ClassSize：固定缓冲区、__StaticArrayInitTypeSize=N、InputSystem 命令结构等）时，
    /// 实例大小为 max(声明值, 未对齐的字段末端)，不再按最小对齐取整；这与元数据 Il2CppTypeDefinitionSizes 一致。
    /// </summary>
    private int ExplicitClassSize(TypeDef definition, bool generic, int instanceSize, int actualSize)
    {
        if (generic || definition.ClassSizeIsDefault != false || definition.Size <= 0) return instanceSize;
        var declared = DeclaredInstanceSize(definition);
        return Math.Max(declared, actualSize);
    }

    /// <summary>
    /// 实例大小由运行时 C++ 结构决定、不由字段推出的类型：Il2CppArray、Il2CppComObject，
    /// 以及完全共享泛型（2022.1+）的占位类型 __Il2CppFullySharedGenericType / __Il2CppFullySharedGenericStructType。
    /// </summary>
    private static readonly HashSet<string> RuntimeDefinedTypes = ["System.Array", "System.__Il2CppComObject", "System.__Il2CppComDelegate",
        "Unity.IL2CPP.Metadata.__Il2CppFullySharedGenericType", "Unity.IL2CPP.Metadata.__Il2CppFullySharedGenericStructType"];

    /// <summary>
    /// 实参含完全共享占位类型的泛型实例：共享代码里的字段偏移、值大小由运行时经 RGCTX 读取，不是代码中的常量，
    /// 这类实例的布局只描述占位类型本身，不能用来解释共享代码的访存偏移。
    /// </summary>
    public static bool IsFullyShared(TypeRef type) => SharedTypes.IsFullyShared(type);

    /// <summary>
    /// 显式布局值类型的对齐：il2cpp.exe（生成元数据）与运行时 LayoutFields（对显式偏移再对齐、取字段最大对齐）结论不同，
    /// 例如 InputActionState.TriggerState（Explicit, Size=68，含 double）在元数据中按 4 字节对齐嵌入，运行时算法为 8。
    /// 非泛型容器运行时读元数据，不受影响；泛型实例以运行时算法为准。
    /// </summary>
    private bool InvolvesExplicitStruct(TypeDef definition) => definition.Fields.Any(f => !f.IsStatic
        && ManagedTypes.Underlying(f.Type) is DefinitionRef { Definition: { IsValueType: true } t } && (t.Attributes & TypeAttributes.ExplicitLayout) != 0);

    /// <summary>泛型实例：若泛型定义在元数据中有显式（更大的）实例大小，以其为准。</summary>
    private int UpdateForGeneric(TypeDef definition, bool generic, int instanceSize)
    {
        if (!generic || definition.Size <= 0) return instanceSize;
        var declared = DeclaredInstanceSize(definition);
        return Math.Max(declared, instanceSize);
    }

    private Area LayoutFields(DefinitionRef owner, IEnumerable<FieldDef> members, int actual, int alignment, int packing, bool explicitLayout, bool preferMetadata)
    {
        var fields = new List<FieldSlot>();
        var natural = 0;
        foreach (var member in members)
        {
            var type = member.Type.Substitute(owner.Arguments, []);
            if (TrySizeAndAlignment(type, preferMetadata) is not { } shape)
                return Area.Unknown with { Fields = explicitLayout ? [] : fields };
            // 2021.3 的 FieldLayout 在非泛型值类型作为字段时保留未 packing 的自然对齐。
            var nestedNatural = naturalFieldAlignment && type is DefinitionRef { Arguments.Count: 0, Definition.IsValueType: true } nested
                && !nested.Definition.IsEnum && ValueRepresentation.Primitive(nested) == null
                ? InstanceOf(nested, preferMetadata)?.Area.NaturalAlignment ?? 0 : 0;
            natural = Math.Max(natural, Math.Max(shape.Alignment, nestedNatural));
            var align = packing > 0 ? Math.Min(shape.Alignment, packing)
                : shape.Alignment < 4 && nestedNatural > 0 ? nestedNatural : shape.Alignment;
            var offset = explicitLayout && MetadataOffset(member) is { } fixedOffset ? fixedOffset : (actual + align - 1) & ~(align - 1);
            fields.Add(new(member, type, offset));
            actual = Math.Max(actual, offset + Math.Max(shape.Size, 1));
            alignment = Math.Max(alignment, align);
        }
        return new(fields, (actual + alignment - 1) & ~(alignment - 1), actual, alignment) { NaturalAlignment = natural };
    }

    /// <summary>作为字段时的大小与对齐（FieldLayout::GetTypeSizeAndAlignment）。</summary>
    public (int Size, int Alignment) SizeAndAlignment(TypeRef type) =>
        TrySizeAndAlignment(type) ?? throw new InvalidDataException($"类型 {type} 没有可用字段布局");

    /// <summary>未绑定或动态存储的类型没有固定尺寸。</summary>
    public (int Size, int Alignment)? TrySizeAndAlignment(TypeRef type)
    {
        lock (gate) return TrySizeAndAlignment(type, preferMetadata: true);
    }

    private (int Size, int Alignment)? TrySizeAndAlignment(TypeRef type, bool preferMetadata)
    {
        switch (type)
        {
            case GenericParameterRef { NativeShared: true }: return null;
            case GenericParameterRef { NativeScalar: { } scalar }: return TrySizeAndAlignment(scalar, preferMetadata);
            case GenericParameterRef { NativeAggregate: { } aggregate }: return TrySizeAndAlignment(aggregate, preferMetadata);
            case ByRefRef or PointerRef or ArrayRef or GenericParameterRef { IsReference: true }:
                return (DataLayout.PointerSize, DataLayout.PointerSize);
            case var primitive when ValueRepresentation.Primitive(primitive) is { Kind: not TypeKind.Void } shape:
                var bytes = shape.FixedSize ?? DataLayout.PointerSize;
                return (bytes, bytes);
            case DefinitionRef d:
                if (d.Arguments.Count == 0 && SharedTypes.IsFullyShared(d)) return null;
                if (!d.Definition.IsValueType) return (DataLayout.PointerSize, DataLayout.PointerSize);
                if (d.Definition.IsEnum) return TrySizeAndAlignment(ManagedTypes.Underlying(d), preferMetadata);
                return InstanceOf(d, preferMetadata) is { Area: { Alignment: > 0 } area } && area.Size >= DataLayout.ObjectHeaderSize
                    ? (area.Size - DataLayout.ObjectHeaderSize, area.Alignment) : null;
            default:
                return null;
        }
    }

    /// <summary>对全部非泛型类型，以算法重算并与元数据（运行时实际使用的值）逐字段核对。</summary>
    public void Check(FactChecks checks)
    {
        var instanceMismatch = new List<string>();
        var sizeMismatch = new List<string>();
        var explicitDivergence = new List<string>();
        var runtimeDefined = 0;
        var staticMismatch = new List<string>();
        int types = 0, fieldCount = 0, staticCount = 0;
        var failed = new List<string>();
        foreach (var definition in model.Types)
        {
            if (definition.GenericParameters.Count > 0 || definition.IsInterface || definition.Size <= 0 || definition.Name == "<Module>") continue;
            var type = new DefinitionRef(definition, []);
            var layout = Compute(type);
            if (layout is null) { failed.Add($"{definition}: 没有可用布局"); continue; }
            types++;
            if (RuntimeDefinedTypes.Contains(definition.FullName)) { runtimeDefined++; continue; }
            var known = InvolvesExplicitStruct(definition);
            var declared = DeclaredInstanceSize(definition);
            if (layout.InstanceSize != declared) (known ? explicitDivergence : sizeMismatch).Add($"{definition}: 算法 0x{layout.InstanceSize:x}，元数据 0x{declared:x}");
            foreach (var slot in layout.Fields)
            {
                if (MetadataOffset(slot.Field) is not { } m) continue;
                fieldCount++;
                if (m != slot.Offset) (known ? explicitDivergence : instanceMismatch).Add($"{slot.Field}（{slot.Type}）：算法 0x{slot.Offset:x}，元数据 0x{m:x}");
            }
            foreach (var slot in layout.Statics)
            {
                if (slot.Field.Offset < 0) continue;
                staticCount++;
                if (slot.Field.Offset != slot.Offset) staticMismatch.Add($"{slot.Field}：算法 0x{slot.Offset:x}，元数据 0x{slot.Field.Offset:x}");
            }
        }
        checks.Add("layout.compute", "Error", types + failed.Count, failed, "非泛型类型均能按算法完成布局");
        checks.Add("layout.instance-size", "Error", types, sizeMismatch,
            $"算法重算的 instance_size 与元数据 Il2CppTypeDefinitionSizes 一致（运行时定义大小的类型 {runtimeDefined} 个不比较）");
        checks.Add("layout.explicit-struct-alignment", "Warning", types, explicitDivergence,
            "含显式布局值类型字段的非泛型类型：元数据（il2cpp.exe）与运行时算法对其对齐的结论不同；运行时对非泛型类型读元数据，泛型实例以算法为准");
        checks.Add("layout.instance-fields", "Error", fieldCount, instanceMismatch, "算法重算的实例字段偏移与元数据 fieldOffsets 一致");
        checks.Add("layout.static-fields", "Error", staticCount, staticMismatch, "算法重算的静态字段偏移与元数据一致");

        // 泛型实例：元数据注册的全部运行时类型中出现的泛型实例
        var instances = model.RuntimeTypes.OfType<DefinitionRef>().Where(d => d.Arguments.Count > 0 && !d.ContainsGenericParameter()).Distinct().ToArray();
        var genericFailures = new List<string>();
        var valueTypes = 0;
        var dynamicInstances = 0;
        foreach (var instance in instances)
        {
            var layout = Of(instance);
            if (layout is null && DynamicInstance(instance)) dynamicInstances++;
            else if (layout is null) genericFailures.Add($"{instance}: 没有可用布局");
            else if (layout.IsValueType) valueTypes++;
        }
        static bool DynamicInstance(DefinitionRef type)
        {
            for (DefinitionRef? current = type; current is not null; current = current.Definition.BaseType?.Substitute(current.Arguments, []) as DefinitionRef)
                if (current.Definition.Fields.Any(f => !f.IsStatic && SharedTypes.IsVariableSized(f.Type.Substitute(current.Arguments, [])))) return true;
            return false;
        }
        checks.Add("layout.generic-instances", "Error", instances.Length, genericFailures,
            $"注册泛型实例中 {valueTypes} 个值类型有固定布局，{dynamicInstances} 个实例由全共享上下文提供布局");
    }

}
