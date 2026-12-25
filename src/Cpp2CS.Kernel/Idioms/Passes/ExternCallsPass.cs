using System.Reflection;
using Cpp2CS.Facts;
using Cpp2CS.Ir;
using Cpp2CS.Machine.Flow;
using Cpp2CS.Machine.Ssa;
using Cpp2CS.Recovery.Calls;
using static Cpp2CS.Idioms.IdiomRewriter;

namespace Cpp2CS.Idioms;

/// <summary>
/// 内联的 extern 惰性解析。il2cpp 为 InternalCall 与 P/Invoke 声明生成的代码是 if (!缓存槽) 缓存槽 = 解析(…); 缓存槽(实参)：
/// InternalCall 的解析名是 “类型全名::方法名(参数类型…)” 的完整签名（il2cpp_codegen_resolve_icall），
/// P/Invoke 由入口桩把解析结果写入方法独占的缓存槽（il2cpp_codegen_resolve_pinvoke）。
/// <see cref="CompleteArm"/> 只留解析的一臂之后，调用目标就是解析的结果：能唯一确定是哪个 extern 方法时改写为对它的直接调用。
/// InternalCall 按解析名在元数据中唯一匹配；P/Invoke 按缓存槽唯一归属，且要求签名无封送转换。
/// </summary>
internal static class ExternCallsPass
{
    private sealed record ParsedName(string TypeName, string MethodName, string[]? Parameters);

    /// <summary>这个调用是在为缓存槽解析函数指针。</summary>
    internal static bool Resolves(IdiomState state, Call call, ulong slot) => state.owner.HelperOf(call)?.Kind is var kind
        && (kind == HelperKind.ResolveIcall || kind is null or HelperKind.Unknown && state.facts.PInvokeCaches.OwnerOf(slot) is not null);

    internal static bool ExternCalls(this IdiomState state)
    {
        state.defs = new Defs(state.function, state.facts.RuntimeLayout);
        // 循环展开之后，同一个缓存槽可以填几次。
        var fills = state.All.OfType<Store>().Where(s => s is { Target: Const, Value.Width: 64 }).ToArray();
        if (fills.Length == 0) return false;
        var resolvers = state.All.OfType<Call>().Where(c => c is { Op: null, Kind: CallKind.Direct, Target: Const, Defines: [{ }, ..] }).ToDictionary(c => c.Defines[0]);
        var changed = false;
        foreach (var fill in fills)
        {
            var slot = ((Const)fill.Target).Value;
            if (state.defs.Expand(fill.Value) is not Use { Width: 64 } resolved || !resolvers.TryGetValue(resolved.Variable, out var resolver) || !Resolves(state, resolver, slot)) continue;
            Dominators? dominators = null;
            var filled = state.function.Blocks.First(b => b.Statements.Contains(fill, ReferenceEqualityComparer.Instance));
            foreach (var block in state.function.Blocks)
                for (var i = 0; i < block.Statements.Count; i++)
                {
                    if (block.Statements[i] is not Call { Op: null, Kind: CallKind.Indirect or CallKind.TailIndirect } call) continue;
                    var target = state.defs.Expand(call.Target);
                    // 经缓存槽重新读取的，要在写入之后。
                    if (target != resolved && !(target is Load { Width: 64, Address: Const from } && from.Value == slot
                        && (block == filled ? block.Statements.IndexOf(fill) < i : (dominators ??= Dominators.Compute(state.function)).Dominates(filled.Index, block.Index)))) continue;
                    if (Named(state, resolver, slot, call.Address) is not { } named || Direct(state, call, named.Method, target, resolved) is not { } direct) continue;
                    block.Statements[i] = direct;
                    state.Result.Hit(named.Template);
                    state.resolvedSlots.Add(slot);
                    changed = true;
                }
        }
        foreach (var fill in fills.Where(f => state.resolvedSlots.Contains(((Const)f.Target).Value)))
            if (state.defs.Expand(fill.Value) is Use resolved && resolvers.TryGetValue(resolved.Variable, out var resolver)
                && Resolves(state, resolver, ((Const)fill.Target).Value) && !Remains(resolved, fill))
                foreach (var block in state.function.Blocks)
                    for (var i = 0; i < block.Statements.Count; i++)
                    {
                        if (!ReferenceEquals(block.Statements[i], fill) && !ReferenceEquals(block.Statements[i], resolver)) continue;
                        // 解析函数不在 helper 表里时，按约定还算它写了别的返回寄存器。那是残留在寄存器里的值，换成未定义值，带着它的调用仍有定义可引用。
                        var residual = block.Statements[i] == resolver ? resolver.Defines.Skip(1).Where(d => d is not null).ToArray() : [];
                        (block.Statements[i], changed) = (new Nop(block.Statements[i].Address, "函数指针解析"), true);
                        block.Statements.InsertRange(i + 1, residual.Select(d => new Define(resolver.Address, d, new Unknown("函数指针解析的返回值没有定义", d.Width, UnknownKind.Clobbered))));
                        i += residual.Length;
                    }
        return changed;

        // 解析的结果或缓存槽还有别的用处；折成直接调用之后没有人用的那次读取不算。
        bool Remains(Use resolved, Store fill) => state.All.Any(s => s is Phi phi ? phi.Sources.Contains(resolved.Variable)
            : !ReferenceEquals(s, fill) && !(s is Define define && !state.Used(define.Target, passed: true)) && (s is Store ? ExprMap.Operands(s).Where(o => o != fill.Target) : ExprMap.Operands(s)).SelectMany(ExprMap.Walk)
                .Any(e => e is Use or Load && state.defs.Expand(e) is var value && (value == resolved || value is Load { Address: var from } && from == fill.Target)));
    }

    /// <summary>解析的是哪个方法。方法自己的入口桩里就是它自己的实现，不是对它的调用。</summary>
    private static (MethodRef Method, Template Template)? Named(IdiomState state, Call resolver, ulong slot, ulong address)
    {
        if (state.owner.HelperOf(resolver)?.Kind != HelperKind.ResolveIcall)
            return state.facts.PInvokeCaches.OwnerOf(slot) is { } owner && owner != state.self?.Method && MarshalingFree(owner) ? (MethodRef.Open(owner), Template.PlatformInvokeWrapper) : null;
        if (resolver.Arguments.Length < 1 || state.defs.Expand(resolver.Arguments[0]) is not Const cstr
            || ImageStrings.CString(state.facts.Model.Image, cstr.Value) is not { } name || !TryParseName(name, out var parsed))
        {
            state.Reject("extern.icall", address, "内部调用名缺失或无法解析");
            return null;
        }
        var matches = state.facts.Model.Methods.Where(m => (m.ImplAttributes & MethodImplAttributes.InternalCall) != 0
            && IcallTypeName(m.Owner) == parsed.TypeName && m.Name == parsed.MethodName
            && (parsed.Parameters is null || ParametersMatch(m, parsed.Parameters))).ToArray();
        if (matches is not [var match])
        {
            state.Reject("extern.icall", address, matches.Length == 0 ? "内部调用名没有匹配的方法" : "内部调用名匹配多个方法");
            return null;
        }
        return match == state.self?.Method ? null : (MethodRef.Open(match), Template.InternalCallWrapper);
    }

    /// <summary>改写为直接调用。目标未知时按约定带上的寄存器里可能有函数指针本身：不是签名里的实参就去掉，是就说明认错了。</summary>
    private static Call? Direct(IdiomState state, Call call, MethodRef method, Expr target, Use resolved)
    {
        if (CallShapes.ExternMachine(state.owner.abi, method, out _) is not { } signature) return null;
        var read = signature.Arguments.SelectMany(a => a.Pieces).Select(p => p.Register).ToHashSet();
        if (signature.Return is { Transfer: Transfer.ResultBuffer } buffer) read.Add(buffer.Pieces[0].Register);
        if (signature.MethodInfo is { } info) read.Add(info.Register);
        bool Pointer(Expr argument) => ExprMap.Walk(argument).Any(e => e is Use or Load && state.defs.Expand(e) is var value && (value == resolved || value == target));
        var prefix = call.Arguments.Length - call.Sources.Length;
        if (prefix < 0 || call.Arguments.Take(prefix).Any(Pointer) || call.DelegateReceiver is { } receiver && Pointer(receiver)) return null;
        var kept = Enumerable.Range(0, call.Sources.Length).Where(k => !Pointer(call.Arguments[prefix + k])).ToArray();
        if (Enumerable.Range(0, call.Sources.Length).Except(kept).Any(k => read.Contains(call.Sources[k]))) return null;
        return call with
        {
            Kind = call.Kind == CallKind.Indirect ? CallKind.Direct : CallKind.Tail,
            Target = new Symbol(SymbolKind.Method, method),
            Resolved = method,
            Arguments = [.. call.Arguments.Take(prefix), .. kept.Select(k => call.Arguments[prefix + k])],
            Sources = [.. kept.Select(k => call.Sources[k])],
        };
    }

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
