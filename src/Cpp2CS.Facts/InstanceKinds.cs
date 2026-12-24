namespace Cpp2CS.Facts;

/// <summary>
/// 泛型实例按类型实参分类：引用、各种大小的标量、枚举、含引用与不含引用的结构体。源码按类型实参分开的写法（typeof、default 判空、是否含引用、大小）
/// 对同一类的实例通常走同一条路，挑见证时先保证每一类都有。
/// </summary>
public static class InstanceKinds
{
    /// <summary>
    /// 一个定义的若干实例里挑出代表，最多 limit 个：每类实参先取一个，再取同类的第二个。同一个入口只取一次。
    /// 次序只由入口和实参决定，与登记的先后无关。
    /// </summary>
    public static NativeMethodEntry[] Representatives(IEnumerable<NativeMethodEntry> entries, ManagedTypes types, int limit) => entries
        .OrderBy(e => e.Address).ThenBy(e => NativeBindings.Key(e.Instance), StringComparer.Ordinal)
        .DistinctBy(e => e.Address).GroupBy(e => Of(e.Instance, types)).OrderBy(g => g.Key, StringComparer.Ordinal)
        .SelectMany(g => g.Select((e, i) => (Entry: e, Rank: i))).OrderBy(e => e.Rank).Take(limit).Select(e => e.Entry).ToArray();

    public static string Of(MethodRef instance, ManagedTypes types) => string.Join(',', instance.TypeArguments.Concat(instance.MethodArguments).Select(a => Of(a, types)));

    public static string Of(TypeRef argument, ManagedTypes types)
    {
        if (ManagedTypes.IsReferenceType(argument)) return "引用";
        if (types.Kind(argument) == TypeKind.Struct)
            return argument is DefinitionRef structure && types.Layouts.Of(structure) is { } layout ? layout.HasReferences ? "含引用的结构体" : "结构体" : "结构体?";
        var primitive = ManagedTypes.PrimitiveName(ManagedTypes.Underlying(argument)) ?? "?";
        return argument is DefinitionRef { Definition.IsEnum: true } ? "枚举 " + primitive : primitive;
    }
}
