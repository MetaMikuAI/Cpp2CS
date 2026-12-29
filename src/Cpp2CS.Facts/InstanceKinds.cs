namespace Cpp2CS.Facts;

/// <summary>
/// 泛型实例按类型实参分类：引用、各种大小的标量、枚举、含引用与不含引用的结构体。源码按类型实参分开的写法（typeof、default 判空、是否含引用、大小）
/// 对同一类的实例通常走同一条路，挑见证时先保证每一类都有。
/// </summary>
public static class InstanceKinds
{
    /// <summary>
    /// 一个定义的若干实例里挑出代表，最多 limit 个：每类实参先取一个，再取同类的第二个。同一个入口只取一次。
    /// 类别可能比上限多，基元就有十来种：先让引用、两种结构体、枚举和基元各有一个，再轮到别的基元，否则名额全被基元占满。
    /// 次序只由入口和实参决定，与登记的先后无关。
    /// </summary>
    public static NativeMethodEntry[] Representatives(IEnumerable<NativeMethodEntry> entries, ManagedTypes types, int limit) => entries
        .OrderBy(e => e.Address).ThenBy(e => NativeBindings.Key(e.Instance), StringComparer.Ordinal)
        .DistinctBy(e => e.Address).GroupBy(e => Of(e.Instance, types)).OrderBy(g => g.Key, StringComparer.Ordinal)
        .GroupBy(g => Broad(g.Key)).SelectMany(broad => broad.Select((kind, turn) => (Kind: kind, Turn: turn)))
        .SelectMany(k => k.Kind.Select((e, i) => (Entry: e, Rank: i, k.Turn))).OrderBy(e => e.Rank).ThenBy(e => e.Turn).Take(limit).Select(e => e.Entry).ToArray();

    /// <summary>类别的大类：各种基元算一类，各种枚举算一类。</summary>
    private static string Broad(string kind) => string.Join(',', kind.Split(',').Select(k => k is "引用" or "结构体" or "含引用的结构体" or "结构体?" ? k : k.StartsWith("枚举", StringComparison.Ordinal) ? "枚举" : "基元"));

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
