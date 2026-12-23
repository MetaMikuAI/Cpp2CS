using System.Reflection;
using Cpp2CS.Facts;
using Cpp2CS.Ir;
using Cpp2CS.Machine.Flow;
using Cpp2CS.Recovery.Calls;
using static Cpp2CS.Idioms.IdiomRewriter;

namespace Cpp2CS.Idioms;

/// <summary>
/// 内联的 extern 惰性解析包装。il2cpp 为 InternalCall 与 P/Invoke 声明生成的代码先在全局函数指针缓存槽里查找目标，
/// 槽为空时调用解析函数并写回同一槽，再经槽或合流值间接调用：
/// InternalCall 的解析名是 “类型全名::方法名(参数类型…)” 的完整签名（il2cpp_codegen_resolve_icall），
/// P/Invoke 由入口桩把解析结果写入方法独占的缓存槽（il2cpp_codegen_resolve_pinvoke）。
/// 慢路径除解析调用与写回槽外没有其他副作用、缓存槽/解析结果只用于这次调用时，折回为对 extern 方法的直接调用。
/// InternalCall 按解析名在元数据 InternalCall 方法中唯一匹配；P/Invoke 按缓存槽唯一归属匹配且要求方法签名无封送转换。
/// 名字匹配不唯一或证明不成立时保留原样。
/// </summary>
internal static class ExternCallsPass
{
    private sealed record ParsedName(string TypeName, string MethodName, string[]? Parameters);

    internal static bool ExternCalls(this IdiomState state)
    {
        var changed = false;
        while (true)
        {
            state.defs = new Defs(state.function, state.facts.RuntimeLayout);
            var candidate = state.function.Blocks.FirstOrDefault(b => !state.removed.Contains(b) && Fold(state, b));
            if (candidate is null) break;
            changed = true;
        }
        return changed;
    }

    private static bool Fold(IdiomState state, Block head)
    {
        if (head.IsLandingPad || head.Statements.LastOrDefault() is not Branch branch) return false;
        if (head.NormalSuccessors.ToArray() is not [var first, var second] || first == second) return false;
        var condition = state.defs.Expand(branch.Condition);
        if (TopLoadsPass.TopLoads(condition).Distinct().ToArray() is not [var slotLoad]) return false;
        if (slotLoad.Width != 64 || slotLoad.Address is not Const slotConstant) return false;
        if (!IsZeroTest(condition, slotLoad)) return false;
        var zeroSide = DirectionPass.Direction(condition, e => e == slotLoad ? Expr.C(0, slotLoad.Width) : null);
        var nonzeroSide = DirectionPass.Direction(condition, e => e == slotLoad ? Expr.C(1, slotLoad.Width) : null);
        if (zeroSide is not (0 or 1) || nonzeroSide is not (0 or 1) || zeroSide == nonzeroSide) return false;
        var successors = new[] { first, second };
        var slowStart = successors[zeroSide.Value];
        var merge = successors[nonzeroSide.Value];
        if (slowStart == merge || merge.Predecessors.Contains(head) is false) return false;

        var chain = new List<Block>();
        var current = slowStart;
        Block? slowExit = null;
        var visited = new HashSet<Block>();
        for (var step = 0; step < 8; step++)
        {
            if (state.removed.Contains(current) || current.IsLandingPad || current == merge || !visited.Add(current)) return false;
            if (current.Predecessors.Count != 1 || current.Predecessors[0] != (chain.Count == 0 ? head : chain[^1])) return false;
            if (current.NormalSuccessors.ToArray() is not [var next]) return false;
            chain.Add(current);
            if (next == merge) { slowExit = current; break; }
            current = next;
        }
        if (slowExit is null || merge.Predecessors.Count != 2 || !merge.Predecessors.Contains(head) || !merge.Predecessors.Contains(slowExit)) return false;

        Call? resolver = null;
        Store? slotStore = null;
        foreach (var block in chain)
            foreach (var statement in block.Statements)
                switch (statement)
                {
                    case Nop or Jump:
                        break;
                    case Define define when !ExprMap.Walk(define.Value).Any(e => e is Load or Intrinsic or Unknown):
                        break;
                    case Call call when call is { Op: null, Kind: CallKind.Direct, Target: Const }:
                        if (resolver is not null) return false;
                        resolver = call;
                        break;
                    case Store store when store.Target is Const target && target.Value == slotConstant.Value && store.Value.Width == 64:
                        if (slotStore is not null) return false;
                        slotStore = store;
                        break;
                    default:
                        return false;
                }
        if (resolver is null || slotStore is null) return false;
        if (resolver.Defines.FirstOrDefault() is not { } resolvedVar) return false;
        if (state.defs.Expand(slotStore.Value) != new Use(resolvedVar, slotStore.Value.Width)) return false;

        var phis = merge.Statements.OfType<Phi>().ToArray();
        Call? targetCall = null;
        Phi? targetPhi = null;
        Variable? reloadVar = null;
        foreach (var statement in merge.Statements)
        {
            if (statement is not Call call || call.Op is not null || call.Kind is not (CallKind.Indirect or CallKind.TailIndirect)) continue;
            if (call.Target is Use use && phis.FirstOrDefault(p => p.Target == use.Variable) is { } phi)
            {
                if (targetCall is not null) return false;
                targetCall = call;
                targetPhi = phi;
            }
            else if (state.defs.Expand(call.Target) == slotLoad)
            {
                if (targetCall is not null) return false;
                targetCall = call;
                reloadVar = call.Target is Use targetUse ? targetUse.Variable : null;
            }
        }
        if (targetCall is null) return false;

        var headIndex = merge.Predecessors.IndexOf(head);
        var slowIndex = merge.Predecessors.IndexOf(slowExit);
        var slowDefined = DefinedPass.Defined(chain);
        Variable? targetVar = null;
        if (targetPhi is not null)
        {
            if (targetPhi.Sources.Length != merge.Predecessors.Count) return false;
            var slowSource = targetPhi.Sources[slowIndex];
            if (state.defs.Expand(new Use(slowSource, targetPhi.Target.Width)) != new Use(resolvedVar, targetPhi.Target.Width)) return false;
            var fastSource = targetPhi.Sources[headIndex];
            if (state.defs.Expand(new Use(fastSource, 64)) != slotLoad) return false;
            foreach (var phi in phis)
            {
                if (phi == targetPhi) continue;
                var otherSlow = phi.Sources[slowIndex];
                if (!slowDefined.Contains(otherSlow)) continue;
                if (phi.Target.Width == 64 && state.defs.Expand(new Use(otherSlow, 64)) == new Use(resolvedVar, 64)) continue;
                return false;
            }
            targetVar = targetPhi.Target;
        }
        else
        {
            if (targetCall.Target is Use use)
            {
                if (merge.Statements.OfType<Define>().FirstOrDefault(d => d.Target == use.Variable) is not { } reload || reload.Value != slotLoad) return false;
                targetVar = use.Variable;
            }
            else if (targetCall.Target != slotLoad) return false;
        }

        var targetCallIndex = merge.Statements.IndexOf(targetCall);
        if (merge.Statements.Take(targetCallIndex).OfType<Call>().Any()) return false;
        if (merge.Statements.Take(targetCallIndex).OfType<Store>().Any(s => s.Target is Const target && target.Value == slotConstant.Value)) return false;

        MethodRef? method = null;
        Template template;
        var helper = state.owner.HelperOf(resolver);
        if (helper?.Kind == HelperKind.ResolveIcall)
        {
            if (resolver.Arguments.Length < 1 || state.defs.Expand(resolver.Arguments[0]) is not Const cstr
                || ImageStrings.CString(state.facts.Model.Image, cstr.Value) is not { } name
                || !TryParseName(name, out var parsed))
            {
                state.Reject("extern.icall", branch.Address, "内部调用名缺失或无法解析");
                return false;
            }
            var matches = state.facts.Model.Methods.Where(m => (m.ImplAttributes & MethodImplAttributes.InternalCall) != 0
                && IcallTypeName(m.Owner) == parsed.TypeName
                && m.Name == parsed.MethodName
                && (parsed.Parameters is null || ParametersMatch(m, parsed.Parameters))).ToArray();
            if (matches.Length != 1)
            {
                state.Reject("extern.icall", branch.Address, matches.Length == 0 ? "内部调用名没有匹配的方法" : "内部调用名匹配多个方法");
                return false;
            }
            if (matches[0] == state.self?.Method) return false;
            method = MethodRef.Open(matches[0]);
            template = Template.InternalCallWrapper;
        }
        else if (helper is null || helper.Kind == HelperKind.Unknown)
        {
            if (state.facts.PInvokeCaches.OwnerOf(slotConstant.Value) is not { } owner) return false;
            if (!MarshalingFree(owner)) return false;
            method = MethodRef.Open(owner);
            template = Template.PlatformInvokeWrapper;
        }
        else return false;

        var signature = CallShapes.ExternMachine(state.owner.abi, method, out _);
        if (signature is null) return false;
        var usedRegs = new HashSet<Storage>();
        foreach (var value in signature.Arguments)
            foreach (var piece in value.Pieces)
                usedRegs.Add(piece.Register);
        if (signature.Return is { Transfer: Transfer.ResultBuffer } buffer) usedRegs.Add(buffer.Pieces[0].Register);
        if (signature.MethodInfo is { } info) usedRegs.Add(info.Register);

        var headLoadVars = new HashSet<Variable>();
        foreach (var define in head.Statements.OfType<Define>())
            if (define.Value == slotLoad || state.defs.Expand(define.Value) == slotLoad)
                headLoadVars.Add(define.Target);
        if (targetPhi is not null)
        {
            var fastSource = targetPhi.Sources[headIndex];
            if (headLoadVars.Count == 0) headLoadVars.Add(fastSource);
            else if (!headLoadVars.Contains(fastSource) && state.defs.Expand(new Use(fastSource, 64)) == slotLoad) headLoadVars.Add(fastSource);
        }
        var wrapperVars = new HashSet<Variable>(slowDefined);
        if (targetVar is { } tv) wrapperVars.Add(tv);
        wrapperVars.UnionWith(headLoadVars);

        var prefix = targetCall.Arguments.Length - targetCall.Sources.Length;
        if (prefix < 0) return false;
        bool Mentions(Expr expr, HashSet<Variable> vars) => ExprMap.Walk(expr).OfType<Use>().Any(u => vars.Contains(u.Variable));
        for (var j = 0; j < prefix; j++)
            if (Mentions(targetCall.Arguments[j], wrapperVars)) return false;
        var droppedSources = new HashSet<int>();
        for (var k = 0; k < targetCall.Sources.Length; k++)
        {
            var argument = targetCall.Arguments[prefix + k];
            if (!Mentions(argument, wrapperVars)) continue;
            if (usedRegs.Contains(targetCall.Sources[k])) return false;
            droppedSources.Add(k);
        }
        var droppedArguments = droppedSources.Select(k => prefix + k).ToHashSet();

        var chainSet = chain.ToHashSet();
        foreach (var block in state.function.Blocks)
        {
            if (state.removed.Contains(block) || chainSet.Contains(block)) continue;
            foreach (var statement in block.Statements)
            {
                if (statement is Phi phi)
                {
                    for (var i = 0; i < phi.Sources.Length; i++)
                    {
                        var source = phi.Sources[i];
                        if (slowDefined.Contains(source) && (block != merge || i != slowIndex)) return false;
                        if (targetVar is { } usedTarget && source == usedTarget) return false;
                        if (headLoadVars.Contains(source) && !(block == merge && ReferenceEquals(phi, targetPhi) && i == headIndex)) return false;
                    }
                    continue;
                }
                if (ReferenceEquals(block, head) && ReferenceEquals(statement, branch))
                {
                    foreach (var use in ExprMap.Walk(branch.Condition).OfType<Use>())
                        if (slowDefined.Contains(use.Variable) || (targetVar is { } conditionTarget && use.Variable == conditionTarget)) return false;
                    continue;
                }
                if (ReferenceEquals(block, merge) && ReferenceEquals(statement, targetCall))
                {
                    foreach (var use in ExprMap.Walk(targetCall.Target).OfType<Use>())
                        if (slowDefined.Contains(use.Variable)) return false;
                    foreach (var operand in targetCall.Arguments.Select((argument, j) => (argument, j)))
                        foreach (var use in ExprMap.Walk(operand.argument).OfType<Use>())
                            if (wrapperVars.Contains(use.Variable) && !droppedArguments.Contains(operand.j)) return false;
                    if (targetCall.DelegateReceiver is { } receiver && Mentions(receiver, wrapperVars)) return false;
                    if (targetCall.StackPointer is { } sp && Mentions(sp, wrapperVars)) return false;
                    continue;
                }
                foreach (var operand in ExprMap.Operands(statement))
                    foreach (var use in ExprMap.Walk(operand).OfType<Use>())
                    {
                        if (slowDefined.Contains(use.Variable) || (targetVar is { } otherTarget && use.Variable == otherTarget)) return false;
                        if (headLoadVars.Contains(use.Variable)
                            && !(block == head && statement is Define define && headLoadVars.Contains(define.Target))) return false;
                    }
            }
        }

        var arguments = new List<Expr>();
        var sources = new List<Storage>();
        for (var j = 0; j < prefix; j++) arguments.Add(targetCall.Arguments[j]);
        for (var k = 0; k < targetCall.Sources.Length; k++)
        {
            if (droppedSources.Contains(k)) continue;
            sources.Add(targetCall.Sources[k]);
            arguments.Add(targetCall.Arguments[prefix + k]);
        }
        var folded = targetCall with
        {
            Kind = targetCall.Kind == CallKind.Indirect ? CallKind.Direct : CallKind.Tail,
            Target = new Symbol(SymbolKind.Method, method),
            Resolved = method,
            Arguments = arguments.ToArray(),
            Sources = sources.ToArray(),
        };
        merge.Statements[targetCallIndex] = folded;
        CollapsePass.Collapse(head, merge, head, [], null, branch.Address);
        state.Remove(chain);
        state.Result.Hit(template);
        return true;
    }

    private static bool IsZeroTest(Expr condition, Load load) => condition switch
    {
        Compare { Cond: Cond.Eq or Cond.Ne, Left: var left, Right: var right } =>
            left == load && IsZero(right) || right == load && IsZero(left),
        Not { Operand: var inner } => IsZeroTest(inner, load),
        _ => false,
    };

    private static bool IsZero(Expr expression) => expression is Const { Value: 0 };

    private static bool TryParseName(string text, out ParsedName parsed)
    {
        parsed = null!;
        var separator = text.IndexOf("::", StringComparison.Ordinal);
        if (separator <= 0) return false;
        var typeName = text[..separator].Trim();
        var rest = text[(separator + 2)..];
        var open = rest.IndexOf('(');
        if (open < 0)
        {
            if (rest.Length == 0) return false;
            parsed = new(typeName, rest.Trim(), null);
            return true;
        }
        if (!rest.EndsWith(')')) return false;
        var methodName = rest[..open].Trim();
        if (methodName.Length == 0) return false;
        var inner = rest[(open + 1)..^1].Trim();
        if (inner.Length == 0)
        {
            parsed = new(typeName, methodName, []);
            return true;
        }
        var parts = new List<string>();
        var depth = 0;
        var start = 0;
        for (var i = 0; i < inner.Length; i++)
        {
            switch (inner[i])
            {
                case '<': depth++; break;
                case '>': if (--depth < 0) return false; break;
                case ',' when depth == 0:
                    parts.Add(inner[start..i].Trim());
                    start = i + 1;
                    break;
            }
        }
        if (depth != 0) return false;
        parts.Add(inner[start..].Trim());
        if (parts.Any(p => p.Length == 0)) return false;
        parsed = new(typeName, methodName, parts.ToArray());
        return true;
    }

    private static bool ParametersMatch(MethodDef method, string[] parameters) =>
        method.Parameters.Count == parameters.Length
        && method.Parameters.Select((parameter, i) => IcallTypeName(parameter.Type) == parameters[i]).All(same => same);

    private static string IcallTypeName(TypeRef type) => type switch
    {
        DefinitionRef { Arguments.Count: > 0 } definition => $"{IcallTypeName(definition.Definition)}<{string.Join(",", definition.Arguments.Select(IcallTypeName))}>",
        DefinitionRef definition => IcallTypeName(definition.Definition),
        PrimitiveRef primitive => primitive.Name,
        ArrayRef array => IcallTypeName(array.Element) + (array.Rank == 1 && array.IsVector ? "[]" : "[" + new string(',', array.Rank - 1) + "]"),
        ByRefRef reference => IcallTypeName(reference.Element) + "&",
        PointerRef pointer => IcallTypeName(pointer.Element) + "*",
        GenericParameterRef parameter => parameter.Name,
        _ => type.ToString() ?? "",
    };

    /// <summary>il2cpp 写进解析名的类型全名：嵌套类型用“/”分隔，泛型保留参数个数（List`1）。</summary>
    private static string IcallTypeName(TypeDef type) => type.DeclaringType is { } outer ? $"{IcallTypeName(outer)}/{type.Name}"
        : type.Namespace.Length == 0 ? type.Name : $"{type.Namespace}.{type.Name}";

    /// <summary>P/Invoke 签名只含可直接传递的值类型、枚举、指针与按值结构体引用时不产生封送转换。</summary>
    private static bool MarshalingFree(MethodDef method)
    {
        static bool Scalar(TypeRef type) => type is PointerRef or PrimitiveRef { Name: "void" } ? type is PointerRef
            : type is DefinitionRef { Definition: { Assembly: "mscorlib.dll", Namespace: "System", DeclaringType: null } definition, Arguments.Count: 0 }
                && definition.Name is "SByte" or "Byte" or "Int16" or "UInt16" or "Int32" or "UInt32" or "Int64" or "UInt64"
                    or "Single" or "Double" or "IntPtr" or "UIntPtr";
        bool Blittable(TypeRef type, int depth)
        {
            if (depth > 16) return false;
            switch (type)
            {
                case PointerRef:
                    return true;
                case ByRefRef reference:
                    return Blittable(reference.Element, depth + 1);
                case PrimitiveRef primitive:
                    return primitive.Name is not ("void" or "bool" or "char" or "string" or "object");
                case DefinitionRef definition:
                    {
                        if (Scalar(type)) return true;
                        if (definition.Definition.IsEnum) return true;
                        if (!definition.Definition.IsValueType) return false;
                        return definition.Definition.Fields.Where(field => !field.IsStatic)
                            .All(field => Blittable(field.Type.Substitute(definition.Arguments, []), depth + 1));
                    }
                default:
                    return false;
            }
        }
        return (ManagedTypes.IsVoid(method.ReturnType) || Blittable(method.ReturnType, 0))
            && method.Parameters.All(parameter => Blittable(parameter.Type, 0));
    }
}
