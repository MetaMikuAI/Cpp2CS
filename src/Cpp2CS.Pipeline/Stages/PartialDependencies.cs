using Cpp2CS.Ir;
using Cpp2CS.Kernel.Models.Effects;

namespace Cpp2CS.Pipeline;

internal sealed record PartialBody(ManagedBody Body, IReadOnlyList<(ulong Site, MethodRef Method)> MissingMethods);

/// <summary>透明依赖没有写出时，在原托管消费语句保留缺口与已核实的调用方语义。</summary>
internal static class PartialDependencies
{
    internal static PartialBody? Localize(ManagedBody body, IReadOnlySet<MethodDef> missing, ManagedTypes types)
    {
        var caller = body.Method.Method;
        // 引用类型构造仍由写出器逐路径验证 this；初始化 this 的调用必须保留。
        if (caller.Name == ".ctor" && !caller.IsReferenceConstructor || caller.Owner.GenericParameters.Count != 0
            || caller.GenericParameters.Count != 0 || caller.ReturnType is ByRefRef || caller.Parameters.Any(p => p.Type is ByRefRef)) return null;
        var sites = new List<(ulong Site, MethodRef Method)>();
        ManagedStatement Rewrite(ManagedStatement statement)
        {
            string Record(MethodRef dependency, ulong? site = null)
            {
                sites.Add((site ?? statement.Address, dependency));
                return $"依赖 内联的 {dependency} 没有写出";
            }

            ManagedValue Read(ManagedValue value)
            {
                value = ManagedValues.Map(value, Read);
                if (value is NewObjectValue { Transparent: true } created && missing.Contains(created.Constructor.Method))
                    return new HoleValue(Record(created.Constructor), created.Type, created.Width)
                        { Address = statement.Address, Inputs = created.Arguments };
                if (value is not FieldValue { Accessor: { Write: false } getter, Pending: null } field || !missing.Contains(getter.Method.Method)
                    || getter.Method.Method.IsStatic || !getter.Method.Method.Owner.IsValueType || field.Type is ByRefRef
                    || !getter.Matches(types, caller.Owner, field, false)) return value;
                return new HoleValue(Record(getter.Method, getter.NativeSite), field.Type, field.Width)
                    { Address = getter.NativeSite ?? statement.Address, Inputs = [FieldAccessor.StructReceiver(field.Receiver)] };
            }

            var mapped = ManagedValues.Map(statement, Read, target => ManagedValues.Map(target, Read));
            if (mapped is ManagedStore { Target: FieldValue { Accessor: { Write: true } setter, Pending: null } target } store
                && missing.Contains(setter.Method.Method) && setter.Matches(types, caller.Owner, target, true))
                return new ManagedHole(setter.NativeSite ?? statement.Address, Record(setter.Method, setter.NativeSite), false) { Inputs = [target.Receiver, store.Value] };
            if (mapped is not ManagedCall call || !(call.Inlined || call.RequiresDefinition)
                || !missing.Contains(call.Invocation.Method.Method) || call.Invocation.Constraint is not null
                || call.Invocation.Method.Method.Name is ".ctor" or ".cctor" || call.Result?.Type is ByRefRef) return mapped;
            var inputs = ManagedValues.Of(call.Invocation).ToArray();
            // 开放参数可能由 CIL 写出器隐式装箱或取址。按值传送已经确定时，原有求值顺序就是标记的输入顺序。
            if (inputs.Any(v => v.Type is ByRefRef || v.Type.ContainsGenericParameter())
                || call.Invocation.Method.Method.Parameters.Any(p => call.Invocation.Method.Concrete(p.Type) is ByRefRef)) return mapped;
            var reason = Record(call.Invocation.Method);
            return call.Result is { } local
                ? new ManagedAssignment(statement.Address, local, new HoleValue(reason, local.Type, local.Width) { Address = statement.Address, Inputs = inputs })
                : new ManagedHole(statement.Address, reason, false) { Inputs = inputs };
        }
        var partial = body with { Blocks = body.Blocks.Select(b => b with { Statements = b.Statements.Select(Rewrite).ToArray() }).ToArray() };
        if (sites.Count == 0 || DependencyClosure.Required(partial).Any(missing.Contains)) return null;
        // 单纯转发缺失值（含 bool 的零扩展和非零测试）时，入口占位已经表达全部可用信息。
        return partial.Blocks.SelectMany(b => b.Statements).Any(s => s switch
        {
            ManagedJump jump => jump.Edge.Copies.Any(c => !JustMovesValue(c.Value, types)),
            ManagedAssignment assignment => !JustMovesValue(assignment.Value, types),
            ManagedReturn returned => returned.Value is { } value && !JustMovesValue(value, types),
            _ => true,
        }) ? new(partial, sites) : null;
    }

    private static bool JustMovesValue(ManagedValue value, ManagedTypes types)
    {
        var nonzero = value is ComparisonValue { Condition: Cond.Ne, Right: ConstantValue { Bits: 0 } };
        if (nonzero) value = ((ComparisonValue)value).Left;
        while (value is ConversionValue { Kind: ConvKind.ZeroExtend or ConvKind.Bitcast } conversion) value = conversion.Operand;
        if (nonzero && types.Kind(value.Type) != TypeKind.Bool) return false;
        return value is LocalValue or ArgumentValue || value is HoleValue hole && hole.Inputs.All(i => ManagedEffects.Value(i).CanDuplicate);
    }
}
