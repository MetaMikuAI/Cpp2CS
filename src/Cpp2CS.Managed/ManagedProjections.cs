namespace Cpp2CS.Managed;

/// <summary>已求值整体的字段关系。Discarded 的求值不能因取字段而被删除。</summary>
public sealed record ManagedProjection(ManagedValue Value, IReadOnlyList<ManagedValue> Discarded);

internal enum FieldUse { Read, Write, Address }

/// <summary>按布局投影托管值。读取的观察时刻由使用方提供，不创建或猜测内存版本。</summary>
public static class ManagedProjections
{
    /// <summary>字符串自身的实现必须访问登记的长度字段，不能递归调用公开的 Length。</summary>
    internal static ManagedValue? StringLength(ManagedTypes types, MethodRef caller, ManagedValue text, bool write)
    {
        if (caller.Method.Owner != types.String.Definition)
            return write ? null : new StringLengthValue(text, types.Int32);
        if (!types.FixedFieldLayout(types.String, FieldStorage.Instance)
            || types.FieldAt(types.String, types.Layouts.DataLayout.StringLengthOffset, 32) is not { Path: [var field], Type: var fieldType }
            || field.Field.Owner != types.String.Definition || !fieldType.Equals(types.Int32)
            || !ManagedAccess.Field(types, caller, field, text.Type, write)) return null;
        return new FieldValue(text, field, fieldType, 32);
    }

    /// <summary>由已解析的字段路径构造托管访问。原生访问通过内嵌结构的地址到达叶子；按值快照只投影已经取得的值。</summary>
    internal static ManagedValue? FieldPath(ManagedTypes types, ManagedValue receiver, IReadOnlyList<FieldRef> path, TypeRef leaf,
        bool store, Func<FieldValue, FieldUse, ManagedValue?> bind, bool snapshot = false) =>
        FieldPath(types, receiver, path, leaf, store ? FieldUse.Write : FieldUse.Read,
            (owner, field, type, use) => bind(new FieldValue(owner!, field, type, types.ValueWidth(type)), use), snapshot);

    internal static ManagedValue? FieldPath(ManagedTypes types, ManagedValue? receiver, IReadOnlyList<FieldRef> path, TypeRef? leaf,
        FieldUse lastUse, Func<ManagedValue?, FieldRef, TypeRef, FieldUse, ManagedValue?> bind, bool snapshot = false)
    {
        for (var i = 0; i < path.Count; i++)
        {
            var field = path[i];
            // 共享模板的字段声明按当前接收者实例代入，保留本入口的原生布局。
            if ((receiver?.Type is ByRefRef byRef ? byRef.Element : receiver?.Type) is DefinitionRef owner
                && field.DeclaringType is DefinitionRef declared && owner.Definition == declared.Definition
                && !TypeRefs.Representations.Equals(owner, declared)) field = field with { DeclaringType = owner };
            var last = i == path.Count - 1;
            var type = last && leaf is not null ? leaf : field.Type;
            var use = last ? lastUse : !snapshot && types.Kind(type) == TypeKind.Struct ? FieldUse.Address : FieldUse.Read;
            if (bind(receiver, field, type, use) is not { } value) return null;
            receiver = !last && use == FieldUse.Address ? new AddressValue(value) : value;
        }
        return receiver;
    }

    /// <summary>直接字段访问按实际接收者检查权限；只有读写可由已证明的访问器代替。</summary>
    internal static ManagedValue? BindField(ManagedTypes types, MethodRef caller, ManagedValue? receiver, FieldRef field, TypeRef type, FieldUse use,
        Func<FieldRef, TypeRef, bool, TypeRef?, FieldAccessor?>? findAccessor = null, ulong? deferAt = null)
    {
        FieldAccessor? accessor = null;
        PendingAccess? pending = null;
        if (!ManagedAccess.Field(types, caller, field, receiver?.Type, use != FieldUse.Read))
        {
            if (use == FieldUse.Address) return null;
            var write = use == FieldUse.Write;
            accessor = findAccessor?.Invoke(field, type, write, receiver?.Type);
            if (accessor is null)
            {
                if (deferAt is not { } site) return null;
                var kind = receiver is null ? "静态字段" : "字段";
                pending = new(site, $"内存 {kind} {field.Field.Owner.FullName}.{field.Field.Name} 对调用方不可访问", write);
            }
        }
        var width = types.ValueWidth(type);
        return receiver is null ? new StaticFieldValue(field, type, width) { Accessor = accessor, Pending = pending }
            : new FieldValue(receiver, field, type, width) { Accessor = accessor, Pending = pending };
    }

    /// <summary>从已求值的整体投影字段。观察者可以拒绝某一级实际的字段读取。</summary>
    public static ManagedProjection? Project(ManagedTypes types, ManagedValue value, ValueProjection projection,
        Func<FieldValue, ManagedValue?> observe)
    {
        if (value.Type is not DefinitionRef structure || types.Project(structure, projection.Path) is not { } verified
            || verified.Bit != projection.Bit || verified.Width != projection.Width || !TypeRefs.Representations.Equals(verified.Type, projection.Type)) return null;
        if (value is not ComposedValue composed)
        {
            var field = FieldPath(types, value, projection.Path, projection.Type, false, (f, _) => observe(f), snapshot: true);
            return field is null ? null : new(field, []);
        }

        // initobj 后的字段写入须互不重叠；否则最后一次写入决定内容，不能只比较字段集合。
        var ranges = composed.Leaves.Select(l => types.Project(structure, l.Path)).ToArray();
        // 即使已写字段互不重叠，另一条字段路径也可能覆盖查询区间（例如显式布局的整值与字节）。
        // 此时 initobj 的默认值或部分子字段都不能代表最终内容。
        if (ranges.Any(p => p is null || p.Overlaps(verified) && !Prefix(p.Path, verified.Path) && !Prefix(verified.Path, p.Path))) return null;
        var ordered = ranges.OrderBy(p => p!.Bit).ToArray();
        if (ordered.Zip(ordered.Skip(1)).Any(p => p.First!.Overlaps(p.Second!))) return null;

        var parent = composed.Leaves.FirstOrDefault(l => Prefix(l.Path, projection.Path));
        if (parent.Value is not null)
        {
            var discarded = composed.Leaves.Where(l => !l.Path.SequenceEqual(parent.Path, FieldRef.Representations)).Select(l => l.Value).ToArray();
            if (parent.Path.Count == projection.Path.Count)
                return TypeRefs.Representations.Equals(parent.Value.Type, projection.Type) ? new(parent.Value, discarded) : null;
            if (parent.Value.Type is not DefinitionRef nested
                || types.Project(nested, projection.Path.Skip(parent.Path.Count).ToArray()) is not { } inner
                || Project(types, parent.Value, inner, observe) is not { } projected) return null;
            return projected with { Discarded = [.. discarded, .. projected.Discarded] };
        }

        var children = composed.Leaves.Where(l => Prefix(projection.Path, l.Path)).ToArray();
        ManagedValue result;
        if (children.Length > 0)
        {
            if (types.Kind(projection.Type) != TypeKind.Struct) return null;
            result = new ComposedValue(projection.Type, children.Select(l =>
                ((IReadOnlyList<FieldRef>)l.Path.Skip(projection.Path.Count).ToArray(), l.Value)).ToArray());
        }
        else result = ManagedValue.Default(types, projection.Type);
        return new(result, composed.Leaves.Where(l => !Prefix(projection.Path, l.Path)).Select(l => l.Value).ToArray());
    }

    private static bool Prefix(IReadOnlyList<FieldRef> prefix, IReadOnlyList<FieldRef> path) =>
        path.Count >= prefix.Count && path.Take(prefix.Count).SequenceEqual(prefix, FieldRef.Representations);
}
