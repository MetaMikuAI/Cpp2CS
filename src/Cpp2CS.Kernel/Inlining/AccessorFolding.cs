using System.Reflection;
using Cpp2CS.Managed;

namespace Cpp2CS.Kernel.Inlining;

/// <summary>K13 单访问方法摘要：恢复体无洞、可写出且只执行一次对所属类型字段的读或写。</summary>
public sealed record SingleAccessSummary(MethodDef Method, FieldDef Field, bool Write);

/// <summary>
/// K13 访问器折回：
/// 1. 只从无洞可写出的恢复体认出单访问方法（不看属性元数据、不按名字认）；
/// 2. 对待证字段读写逐条核对 K13 的七个条件，成立则折回为最小 token 的单访问方法调用；
/// 3. 不成立者在原位留洞（归“证明失败”一类，写明违反七条中的哪一条），不保留越权访问。
/// </summary>
public static class AccessorFolding
{
    public static bool IsReadonlyFieldWrite(FieldDef field, bool write) =>
        write && (field.Attributes & FieldAttributes.InitOnly) != 0;

    public static bool HasPendingAccess(ManagedBody body) =>
        body.Blocks.SelectMany(b => b.Statements).Any(PendingAccess.In);

    public static int CountFoldedAccessors(ManagedBody body) =>
        body.Blocks.SelectMany(b => b.Statements)
            .SelectMany(ManagedValues.Walk)
            .Count(v => v is FieldValue { Accessor: not null } or StaticFieldValue { Accessor: not null });

    /// <summary>收集方法体中所有待折回的 (FieldDef, Write) 键（排除只读字段写入，后者归构造函数折回）。</summary>
    public static IEnumerable<(FieldDef Field, bool Write)> CollectPendingFields(ManagedBody body)
    {
        foreach (var statement in body.Blocks.SelectMany(b => b.Statements))
        {
            foreach (var value in ManagedValues.Walk(statement))
            {
                if (value is FieldValue { Pending: { } fp } fv && !IsReadonlyFieldWrite(fv.Field.Field, fp.Write))
                    yield return (fv.Field.Field, fp.Write);
                else if (value is StaticFieldValue { Pending: { } sp } sfv && !IsReadonlyFieldWrite(sfv.Field.Field, sp.Write))
                    yield return (sfv.Field.Field, sp.Write);
            }
        }
    }

    /// <summary>K13 单访问方法的签名门槛：同声明类型、非构造、非泛型、非抽象、方向一致（读允许返回字段类型的基类/接口引用）。</summary>
    public static bool MatchesSignature(ManagedTypes types, FieldDef field, MethodDef definition, bool write)
    {
        if (definition.Owner != field.Owner || definition.GenericParameters.Count != 0 || !definition.HasManagedIlBody || definition.IsAbstract)
            return false;
        if (definition.Name is ".ctor" or ".cctor")
            return false;
        if (definition.IsStatic != field.IsStatic)
            return false;
        if (write)
            return definition.Parameters.Count == 1
                && ManagedTypes.IsVoid(definition.ReturnType)
                && TypeRefs.SameInstantiation(definition.Parameters[0].Type, field.Type);
        return definition.Parameters.Count == 0
            && !ManagedTypes.IsVoid(definition.ReturnType)
            && (TypeRefs.SameInstantiation(definition.ReturnType, field.Type)
                || ManagedTypes.IsReferenceType(field.Type)
                   && ManagedTypes.IsReferenceType(definition.ReturnType)
                   && types.IsAssignable(field.Type, definition.ReturnType));
    }

    /// <summary>
    /// 沿入口块仅经由无边复制的无条件跳转（F1/F2 消去守卫后残留的空跳块）收拢直线语句序列。
    /// 只要遇到分支、开关、边复制或环路就返回 false，绝不跳过任何检查或额外语义。
    /// </summary>
    private static bool TryLinearizeStraightPath(ManagedBody body, out ManagedStatement[] statements)
    {
        statements = [];
        if (body.Regions.Count != 0 || body.Blocks is [])
            return false;
        var byAddress = new Dictionary<ulong, ManagedBlock>(body.Blocks.Count);
        foreach (var b in body.Blocks)
            if (!byAddress.TryAdd(b.Address, b)) return false;

        var list = new List<ManagedStatement>();
        var visited = new HashSet<ulong>();
        var current = body.Blocks[0];
        while (true)
        {
            if (!visited.Add(current.Address))
                return false;
            if (current.Statements is [])
                return false;
            for (var i = 0; i < current.Statements.Count - 1; i++)
                list.Add(current.Statements[i]);
            var last = current.Statements[^1];
            if (last is ManagedJump { Edge: { Copies.Count: 0 } edge })
            {
                if (!byAddress.TryGetValue(edge.Target, out var next))
                    return false;
                current = next;
                continue;
            }
            if (last is ManagedReturn)
            {
                list.Add(last);
                statements = list.ToArray();
                return true;
            }
            return false;
        }
    }

    /// <summary>从恢复体认定单访问方法（不看属性元数据、不按名字认，不容忍任何额外语句、栅栏、检查、调用或转换）。</summary>
    public static bool TrySummarize(ManagedTypes types, MethodRecoveryResult result, out SingleAccessSummary? summary)
    {
        summary = null;
        if (result.Body is not { } body || result.Holes.Count != 0 || result.Declaration is not null)
            return false;
        var definition = result.Method.Method;
        if (definition.GenericParameters.Count != 0 || !definition.HasManagedIlBody || definition.IsAbstract || definition.Name is ".ctor" or ".cctor")
            return false;
        if (!TryLinearizeStraightPath(body, out var statements))
            return false;

        // 读：整个方法体只有一条 return this.f 或 return C.f
        // （兼容局部合并残留的单一无转换副本赋值 + 返回，以及值类型实例里按值加载 *this 后读字段）
        if (definition.Parameters.Count == 0 && !ManagedTypes.IsVoid(definition.ReturnType))
        {
            ManagedValue? returned = null;
            Cpp2CS.Ir.Variable? selfCopyVar = null;
            switch (statements)
            {
                case [ManagedReturn { Value: { } value }]:
                    returned = value;
                    break;
                case [ManagedAssignment { Target: var tmp, Value: var assigned }, ManagedReturn { Value: LocalValue retLocal }]
                    when tmp.Variable == retLocal.Variable && TypeRefs.Representations.Equals(tmp.Type, assigned.Type):
                    returned = assigned;
                    break;
                case [ManagedAssignment { Target: var selfCopy, Value: IndirectValue { Address: ArgumentValue { Index: -1 } } }, ManagedReturn { Value: { } value }]
                    when !definition.IsStatic && definition.Owner.IsValueType && TypeRefs.Representations.Equals(selfCopy.Type, body.Method.DeclaringType):
                    selfCopyVar = selfCopy.Variable;
                    returned = value;
                    break;
            }
            if (returned is null) return false;
            if (MatchDirectOwnField(definition, body.Method, returned, selfCopyVar, out var field) && MatchesSignature(types, field, definition, write: false))
            {
                summary = new(definition, field, Write: false);
                return true;
            }
            return false;
        }

        // 写：整个方法体只有一条 this.f = arg0 或 C.f = arg0，随后返回
        if (definition.Parameters.Count == 1 && ManagedTypes.IsVoid(definition.ReturnType))
        {
            if (statements is not [ManagedStore { Target: var target, Value: ArgumentValue { Index: 0 } arg }, ManagedReturn { Value: null }])
                return false;
            if (TypeRefs.Representations.Equals(arg.Type, target.Type)
                && MatchDirectOwnField(definition, body.Method, target, null, out var field)
                && MatchesSignature(types, field, definition, write: true))
            {
                summary = new(definition, field, Write: true);
                return true;
            }
        }

        return false;
    }

    private static bool MatchDirectOwnField(MethodDef definition, MethodRef method, ManagedValue value, Cpp2CS.Ir.Variable? selfCopyVar, out FieldDef field)
    {
        field = null!;
        if (!definition.IsStatic
            && value is FieldValue { Accessor: null, Pending: null, Receiver: var receiver, Field: var instanceField }
            && !instanceField.Field.IsStatic
            && instanceField.Field.Owner == definition.Owner
            && TypeRefs.SameInstantiation(instanceField.DeclaringType, method.DeclaringType)
            && TypeRefs.Representations.Equals(value.Type, instanceField.Type)
            && IsThisReceiver(receiver, selfCopyVar))
        {
            field = instanceField.Field;
            return true;
        }
        if (definition.IsStatic
            && value is StaticFieldValue { Accessor: null, Pending: null, Field: var staticField }
            && staticField.Field.IsStatic
            && staticField.Field.Owner == definition.Owner
            && TypeRefs.SameInstantiation(staticField.DeclaringType, method.DeclaringType)
            && TypeRefs.Representations.Equals(value.Type, staticField.Type))
        {
            field = staticField.Field;
            return true;
        }
        return false;
    }

    private static bool IsThisReceiver(ManagedValue receiver, Cpp2CS.Ir.Variable? selfCopyVar) =>
        receiver is ArgumentValue { Index: -1 }
        || receiver is AddressValue { Target: ArgumentValue { Index: -1 } }
        || selfCopyVar is { } copy && (receiver is LocalValue { Variable: var v } && v == copy
            || receiver is AddressValue { Target: LocalValue { Variable: var av } } && av == copy);

    /// <summary>
    /// 按 K13 七个条件处理恢复体中的待证字段访问。
    /// 全部折回成功时返回替换后的完整 Body；任一待证访问证明失败则在原位留洞（归“证明失败”），
    /// 状态由可写出/写出失败转为 hole，改写后的部分体留在 Partial 中。
    /// </summary>
    public static MethodRecoveryResult Fold(
        MethodRecoveryResult result,
        ManagedTypes types,
        IReadOnlyDictionary<(FieldDef Field, bool Write), MethodDef[]> summaries,
        IReadOnlyDictionary<MethodDef, MethodRecoveryResult> candidateResults,
        MethodDef? memoryBarrier)
    {
        if (result.Body is not { } body || !HasPendingAccess(body))
            return result;

        var caller = body.Method;
        var holes = new List<RecoveryHole>();

        FieldAccessor? TryProve(FieldRef field, TypeRef valueType, int width, TypeRef? receiverType, PendingAccess pending, out string? failure)
        {
            failure = null;
            if (field.DeclaringType is not DefinitionRef ownerRef
                || ownerRef.Definition != field.Field.Owner
                || ownerRef.Arguments.Count != ownerRef.Definition.GenericParameters.Count
                || !TypeRefs.Representations.Equals(field.Type, valueType))
            {
                failure = $"访问器折回失败（第 1 条：字段声明类型或值类型与访问器不匹配）：{field}";
                return null;
            }
            if (!field.Field.IsStatic)
            {
                if (receiverType is null)
                {
                    failure = $"访问器折回失败（第 1 条：缺少实例接收者）：{field}";
                    return null;
                }
                if (ownerRef.Definition.IsValueType)
                {
                    var isByRefOwner = receiverType is ByRefRef byRef && TypeRefs.Representations.Equals(byRef.Element, ownerRef);
                    var isValueOwner = !pending.Write && TypeRefs.Representations.Equals(receiverType, ownerRef);
                    if (!isByRefOwner && !isValueOwner)
                    {
                        failure = $"访问器折回失败（第 1 条：值类型接收者与字段声明类型不匹配）：{field}";
                        return null;
                    }
                }
                else if (!types.IsAssignable(receiverType, ownerRef))
                {
                    failure = $"访问器折回失败（第 1 条：接收者类型与字段声明类型不相容）：{field}";
                    return null;
                }
            }

            if (!summaries.TryGetValue((field.Field, pending.Write), out var candidates) || candidates.Length == 0)
            {
                var detail = ClassifyNearMiss(types, field.Field, pending.Write, candidateResults, memoryBarrier);
                failure = $"访问器折回失败（第 1 条：{detail}）：{field}";
                return null;
            }

            // K13 第 5 条：类初始化触发不变（共用 ClassInitialization 与 HasClassInitEvidence）
            var accessTriggers = field.Field.IsStatic && ClassInitialization.TriggersOnStaticField(field.DeclaringType);
            var sawSelf = false;
            var sawInaccessible = false;
            var sawOverridable = false;
            var sawClassInit = false;

            // summaries 已按 token 升序排列（K13 第 7 条）
            foreach (var mDef in candidates)
            {
                if (mDef == caller.Method) { sawSelf = true; continue; }
                var methodRef = new MethodRef(mDef, ownerRef.Arguments, []);
                // K13 第 2 条：对调用方可访问
                if (!ManagedAccess.Method(types, caller.Method.Owner, methodRef, receiverType)) { sawInaccessible = true; continue; }
                // K13 第 3 条：不可被重写
                if (mDef.IsOverridable) { sawOverridable = true; continue; }
                // K13 第 5 条：类初始化触发不变
                var callTriggers = ClassInitialization.TriggersOnCall(methodRef, caller);
                if (callTriggers != accessTriggers && !pending.OwnerInitialized) { sawClassInit = true; continue; }

                return new FieldAccessor(methodRef, field, valueType, width, pending.Write) { NativeSite = pending.Address };
            }

            failure = sawClassInit ? $"访问器折回失败（第 5 条：类初始化没有依据）：{field}"
                : sawOverridable ? $"访问器折回失败（第 3 条：访问器可被重写）：{field}"
                : sawInaccessible ? $"访问器折回失败（第 2 条：访问器对调用方不可访问）：{field}"
                : sawSelf ? $"访问器折回失败（第 1 条：单访问方法是调用方自身）：{field}"
                : $"访问器折回失败（第 1 条：没有满足条件的单访问方法）：{field}";
            return null;
        }

        ManagedValue Resolve(ManagedValue value, bool isTarget)
        {
            value = ManagedValues.Map(value, child => Resolve(child, isTarget: false));
            switch (value)
            {
                case FieldValue { Pending: { } pending } field:
                    if (IsReadonlyFieldWrite(field.Field.Field, pending.Write))
                        return field;
                    if (pending.Write != isTarget)
                    {
                        var reason = $"访问器折回失败（第 1 条：待证访问方向与求值位置不符）：{field.Field}";
                        holes.Add(new RecoveryHole(pending.Address, reason) { Code = RecoveryCategories.InlineFieldAccess });
                        return new HoleValue(reason, field.Type, field.Width) { Address = pending.Address, Inputs = [field.Receiver] };
                    }
                    if (TryProve(field.Field, field.Type, field.Width, field.Receiver.Type, pending, out var instFail) is { } instAccessor)
                        return field with { Accessor = instAccessor, Pending = null };
                    holes.Add(new RecoveryHole(pending.Address, instFail!) { Code = RecoveryCategories.InlineFieldAccess });
                    return new HoleValue(instFail!, field.Type, field.Width) { Address = pending.Address, Inputs = [field.Receiver] };

                case StaticFieldValue { Pending: { } pending } staticField:
                    if (IsReadonlyFieldWrite(staticField.Field.Field, pending.Write))
                        return staticField;
                    if (pending.Write != isTarget)
                    {
                        var reason = $"访问器折回失败（第 1 条：待证静态访问方向与求值位置不符）：{staticField.Field}";
                        holes.Add(new RecoveryHole(pending.Address, reason) { Code = RecoveryCategories.InlineFieldAccess });
                        return new HoleValue(reason, staticField.Type, staticField.Width) { Address = pending.Address };
                    }
                    if (TryProve(staticField.Field, staticField.Type, staticField.Width, null, pending, out var staticFail) is { } staticAccessor)
                        return staticField with { Accessor = staticAccessor, Pending = null };
                    holes.Add(new RecoveryHole(pending.Address, staticFail!) { Code = RecoveryCategories.InlineFieldAccess });
                    return new HoleValue(staticFail!, staticField.Type, staticField.Width) { Address = pending.Address };

                default:
                    return value;
            }
        }

        var rewritten = ManagedValues.Map(body, v => Resolve(v, isTarget: false), t => Resolve(t, isTarget: true));
        if (holes.Count == 0)
            return result with { Body = rewritten };

        return result with
        {
            Body = null,
            Partial = rewritten,
            Holes = RecoveryHole.Collect([.. result.Holes, .. holes]),
        };
    }

    /// <summary>仅用于诊断说明：当不存在合格单访问方法时，归类所属类型上已恢复候选方法为何不是单访问方法。</summary>
    private static string ClassifyNearMiss(
        ManagedTypes types,
        FieldDef field,
        bool write,
        IReadOnlyDictionary<MethodDef, MethodRecoveryResult> candidateResults,
        MethodDef? memoryBarrier)
    {
        var sawBarrier = false;
        var sawCheck = false;
        var sawConversion = false;
        var sawOtherExtra = false;
        var sawUnemittedSignature = false;

        foreach (var def in field.Owner.Methods)
        {
            if (def.GenericParameters.Count != 0 || !def.HasManagedIlBody || def.IsAbstract || def.Name is ".ctor" or ".cctor")
                continue;
            if (def.IsStatic != field.IsStatic)
                continue;
            var expectedParams = write ? 1 : 0;
            if (def.Parameters.Count != expectedParams)
                continue;
            if (write && !ManagedTypes.IsVoid(def.ReturnType))
                continue;
            if (!write && ManagedTypes.IsVoid(def.ReturnType))
                continue;

            var sigMatches = MatchesSignature(types, field, def, write);
            if (!candidateResults.TryGetValue(def, out var res))
                continue;
            if (res.Body is not { } body || res.Holes.Count != 0 || res.Declaration is not null)
            {
                if (sigMatches) sawUnemittedSignature = true;
                continue;
            }
            // 若方法体本身已通过单访问认定却未入摘要，说明未过写出检查或 K11 跨实例核对，不属于“带别的语句”。
            if (TrySummarize(types, res, out var matchedSummary) && matchedSummary is not null
                && matchedSummary.Field == field && matchedSummary.Write == write)
            {
                sawUnemittedSignature = true;
                continue;
            }

            var statements = body.Blocks.SelectMany(b => b.Statements).ToArray();
            var relevant = false;
            var pureConversion = false;
            if (write)
            {
                foreach (var stmt in statements)
                {
                    if (stmt is ManagedStore { Target: var target, Value: var stored } && MatchesTargetField(target, field))
                    {
                        if (UsesArg0DirectlyOrConverted(stored, out var converted))
                        {
                            relevant = true;
                            if (converted || !sigMatches) pureConversion = true;
                            break;
                        }
                    }
                }
            }
            else
            {
                // 追踪局部赋值以便识别 "tmp = this.f; ...; return tmp;"（如带栅栏的读访问器）
                var fieldLocals = new HashSet<Cpp2CS.Ir.Variable>();
                var convertedLocals = new HashSet<Cpp2CS.Ir.Variable>();
                foreach (var stmt in statements)
                {
                    if (stmt is ManagedAssignment { Target: var tmp, Value: var assigned })
                    {
                        if (MatchesFieldDirectlyOrConverted(assigned, field, out var converted))
                        {
                            fieldLocals.Add(tmp.Variable);
                            if (converted) convertedLocals.Add(tmp.Variable);
                        }
                    }
                    else if (stmt is ManagedVolatileField { Stored: null, Result: { } resLocal, Field: var vf } && vf.Field.Field == field)
                    {
                        fieldLocals.Add(resLocal.Variable);
                    }
                }
                foreach (var stmt in statements)
                {
                    if (stmt is ManagedReturn { Value: { } ret })
                    {
                        if (MatchesFieldDirectlyOrConverted(ret, field, out var converted))
                        {
                            relevant = true;
                            if (converted || !sigMatches) pureConversion = true;
                            break;
                        }
                        if (ret is LocalValue rl && fieldLocals.Contains(rl.Variable))
                        {
                            relevant = true;
                            if (convertedLocals.Contains(rl.Variable) || !sigMatches) pureConversion = true;
                            break;
                        }
                    }
                }
            }
            if (!relevant) continue;

            if (statements.Any(s => s is ManagedCall c && memoryBarrier is not null && c.Invocation.Method.Method == memoryBarrier)
                || statements.Any(s => s is ManagedVolatileField))
            {
                sawBarrier = true;
                continue;
            }
            if (!TryLinearizeStraightPath(body, out _) || statements.Any(s => s is ManagedCheck or ManagedBranch or ManagedSwitch or ManagedThrow))
            {
                sawCheck = true;
                continue;
            }
            if (pureConversion || !sigMatches || statements.SelectMany(ManagedValues.Walk).Any(v => v is ConversionValue or CheckedCastValue or BoxValue or UnboxValue))
            {
                sawConversion = true;
                continue;
            }
            sawOtherExtra = true;
        }

        if (sawBarrier) return "访问器带别的语句（栅栏）";
        if (sawCheck) return "访问器带别的语句（检查）";
        if (sawConversion) return "访问器带别的语句（转换）";
        if (sawOtherExtra) return "访问器带别的语句（其他）";
        if (sawUnemittedSignature) return "没有单访问方法（同签名候选未恢复或未写出）";
        return "没有单访问方法";
    }

    private static bool UsesArg0DirectlyOrConverted(ManagedValue value, out bool converted)
    {
        converted = false;
        while (value is ConversionValue or CheckedCastValue or BoxValue or UnboxValue)
        {
            converted = true;
            value = value switch
            {
                ConversionValue c => c.Operand,
                CheckedCastValue c => c.Operand,
                BoxValue b => b.Operand,
                UnboxValue u => u.Operand,
                _ => value,
            };
        }
        return value is ArgumentValue { Index: 0 };
    }

    private static bool MatchesFieldDirectlyOrConverted(ManagedValue value, FieldDef field, out bool converted)
    {
        converted = false;
        while (value is ConversionValue or CheckedCastValue or BoxValue or UnboxValue)
        {
            converted = true;
            value = value switch
            {
                ConversionValue c => c.Operand,
                CheckedCastValue c => c.Operand,
                BoxValue b => b.Operand,
                UnboxValue u => u.Operand,
                _ => value,
            };
        }
        return MatchesTargetField(value, field);
    }

    private static bool MatchesTargetField(ManagedValue value, FieldDef field) => value switch
    {
        FieldValue f => !field.IsStatic && f.Field.Field == field,
        StaticFieldValue sf => field.IsStatic && sf.Field.Field == field,
        _ => false,
    };
}
