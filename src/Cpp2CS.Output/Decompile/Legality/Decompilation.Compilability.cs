using ICSharpCode.Decompiler.CSharp.Resolver;
using ICSharpCode.Decompiler.CSharp.Syntax;
using ICSharpCode.Decompiler.CSharp.Transforms;
using ICSharpCode.Decompiler.Semantics;
using ICSharpCode.Decompiler.TypeSystem;
using ICSharpCode.Decompiler.TypeSystem.Implementation;
using TypeKind = ICSharpCode.Decompiler.TypeSystem.TypeKind;

namespace Cpp2CS.Output;

public static partial class Decompilation
{
    /// <summary>
    /// 特性的类型是别的程序集的内部类型时源码访问不到（CS0122）。这类特性只是构建工具留下的标记，
    /// 去掉它不影响方法体。元数据里的特性不变，只改源码。
    /// </summary>
    private sealed class InaccessibleAttributes : IAstTransform
    {
        public void Run(AstNode rootNode, TransformContext context)
        {
            foreach (var attribute in rootNode.Descendants.OfType<ICSharpCode.Decompiler.CSharp.Syntax.Attribute>().ToArray())
            {
                if (attribute.Type.Annotation<TypeResolveResult>()?.Type.GetDefinition() is not { } type
                    || ReferenceEquals(type.ParentModule, context.TypeSystem.MainModule) || type.Accessibility == Accessibility.Public) continue;
                var section = (AttributeSection)attribute.Parent!;
                attribute.Remove();
                if (!section.Attributes.Any()) section.Remove();
            }
        }
    }

    /// <summary>
    /// 接口实现上的元组元素名称存在 InterfaceImpl 的特性里，IL2CPP 的元数据没有保留，方法参数上的名称还在。
    /// C# 要求两处一致（CS8141），按方法签名把名称补回基类型列表。
    /// </summary>
    private sealed class InterfaceTupleNames : IAstTransform
    {
        public void Run(AstNode rootNode, TransformContext context)
        {
            foreach (var type in rootNode.Descendants.OfType<TypeDeclaration>())
            {
                var unnamed = type.BaseTypes.SelectMany(b => b.DescendantsAndSelf.OfType<TupleAstType>()).Where(t => t.Elements.All(e => string.IsNullOrEmpty(e.Name))).ToArray();
                if (unnamed.Length == 0) continue;
                var named = type.Members.OfType<MethodDeclaration>().SelectMany(m => m.Parameters.Select(p => p.Type).Append(m.ReturnType))
                    .OfType<AstType>().SelectMany(t => t.DescendantsAndSelf.OfType<TupleAstType>()).Where(t => t.Elements.Any(e => !string.IsNullOrEmpty(e.Name))).ToArray();
                foreach (var tuple in unnamed)
                {
                    var shape = tuple.Elements.Select(e => e.Type.ToString()).ToArray();
                    if (named.FirstOrDefault(t => t.Elements.Select(e => e.Type.ToString()).SequenceEqual(shape)) is not { } source) continue;
                    foreach (var (to, from) in tuple.Elements.Zip(source.Elements)) to.Name = from.Name;
                }
            }
        }
    }

    /// <summary>
    /// C# 要求成对运算符（==/!=、&lt;/&gt;、&lt;=/&gt;=、true/false）必须成对声明（CS0216）。
    /// 裁剪后只留下一半时补全另一半；!= 和 == 可互补取反，其余以 throw null 占位。
    /// </summary>
    private sealed class PairedOperators : IAstTransform
    {
        private static readonly (OperatorType First, OperatorType Second)[] Pairs =
        [
            (OperatorType.Equality, OperatorType.Inequality),
            (OperatorType.LessThan, OperatorType.GreaterThan),
            (OperatorType.LessThanOrEqual, OperatorType.GreaterThanOrEqual),
            (OperatorType.True, OperatorType.False),
        ];

        public void Run(AstNode rootNode, TransformContext context)
        {
            foreach (var type in rootNode.Descendants.OfType<TypeDeclaration>().Where(t => t.ClassType is ClassType.Class or ClassType.Struct))
            {
                var existing = type.Members.OfType<OperatorDeclaration>().ToArray();
                foreach (var op in existing)
                {
                    var partner = Partner(op.OperatorType);
                    if (partner is null) continue;
                    var signature = Signature(op);
                    if (type.Members.OfType<OperatorDeclaration>().Any(other => other.OperatorType == partner.Value && Signature(other) == signature)) continue;
                    var synthesized = new OperatorDeclaration
                    {
                        Modifiers = op.Modifiers & ~Modifiers.Extern,
                        OperatorType = partner.Value,
                        ReturnType = op.ReturnType.Clone(),
                        Body = PartnerBody(op, partner.Value),
                    };
                    var index = 0;
                    foreach (var parameter in op.Parameters)
                    {
                        var copy = (ParameterDeclaration)parameter.Clone();
                        if (string.IsNullOrEmpty(copy.Name)) copy.Name = $"arg{index}";
                        synthesized.Parameters.Add(copy);
                        index++;
                    }
                    type.Members.InsertAfter(op, synthesized);
                }
            }
        }

        private static OperatorType? Partner(OperatorType kind)
        {
            foreach (var (first, second) in Pairs)
            {
                if (kind == first) return second;
                if (kind == second) return first;
            }
            return null;
        }

        private static string Signature(OperatorDeclaration op) =>
            string.Join(",", op.Parameters.Select(p => p.Type?.ToString() ?? ""));

        private static BlockStatement PartnerBody(OperatorDeclaration op, OperatorType partner)
        {
            var body = new BlockStatement();
            if (partner is OperatorType.Equality or OperatorType.Inequality
                && op.ReturnType is PrimitiveType { Keyword: "bool" } && op.Parameters.Count == 2)
            {
                var leftName = op.Parameters.FirstOrDefault()?.Name is { Length: > 0 } l ? l : "arg0";
                var rightName = op.Parameters.LastOrDefault()?.Name is { Length: > 0 } r ? r : "arg1";
                var left = new IdentifierExpression(leftName);
                var right = new IdentifierExpression(rightName);
                var binaryOp = partner == OperatorType.Inequality ? BinaryOperatorType.Equality : BinaryOperatorType.InEquality;
                body.Statements.Add(new ReturnStatement(new UnaryOperatorExpression(UnaryOperatorType.Not,
                    new ParenthesizedExpression(new BinaryOperatorExpression(left, binaryOp, right)))));
                return body;
            }
            body.Statements.Add(new ThrowStatement(new NullReferenceExpression()));
            return body;
        }
    }

    /// <summary>
    /// 枚举成员引用带 [Obsolete(..., true)] 的同枚举成员时会触发 CS0619；直接写成其常量值，语义不变。
    /// </summary>
    private sealed class ObsoleteEnumValues : IAstTransform
    {
        public void Run(AstNode rootNode, TransformContext context)
        {
            foreach (var member in rootNode.Descendants.OfType<EnumMemberDeclaration>())
            {
                if (member.Initializer is null) continue;
                if (member.Initializer.Annotation<MemberResolveResult>()?.Member is not IField { IsConst: true } field || !IsObsoleteError(field)) continue;
                if (field.GetConstantValue() is { } constant)
                    member.Initializer = new PrimitiveExpression(constant);
            }
        }

        private static bool IsObsoleteError(IField field) =>
            field.GetAttributes().Any(a => a.AttributeType.FullName == "System.ObsoleteAttribute"
                && a.FixedArguments.Length >= 2 && a.FixedArguments[1].Value is true);
    }

    /// <summary>
    /// 特性属性被裁剪时，元数据里仍留着命名实参（如 AllInternalsVisible、VersionAdded），源码会触发 CS0617。
    /// 核验特性类型上确实存在可写的公开字段或属性；不存在时去掉该命名实参。
    /// </summary>
    private sealed class InvalidAttributeNamedArguments : IAstTransform
    {
        public void Run(AstNode rootNode, TransformContext context) => Strip(rootNode, context.TypeSystem);

        internal static void Strip(AstNode rootNode, IDecompilerTypeSystem typeSystem)
        {
            var usings = rootNode is SyntaxTree tree
                ? tree.Members.OfType<UsingDeclaration>().Select(u => u.Namespace).ToArray()
                : [];
            foreach (var attribute in rootNode.Descendants.OfType<ICSharpCode.Decompiler.CSharp.Syntax.Attribute>().ToArray())
            {
                var type = attribute.Type.Annotation<TypeResolveResult>()?.Type.GetDefinition()
                    ?? ResolveAttributeType(attribute.Type.ToString(), usings, typeSystem);
                if (type is null) continue;
                foreach (var argument in attribute.Arguments.ToArray())
                {
                    var name = argument switch
                    {
                        NamedExpression named => named.Name,
                        AssignmentExpression { Left: IdentifierExpression identifier } => identifier.Identifier,
                        _ => null,
                    };
                    if (name is null) continue;
                    var writable = type.GetFields(f => !f.IsStatic && !f.IsReadOnly && !f.IsConst && f.Accessibility == Accessibility.Public && f.Name == name).Any()
                        || type.GetProperties(p => !p.IsStatic && p.CanGet && p.Getter?.Accessibility == Accessibility.Public
                            && p.CanSet && p.Setter?.Accessibility == Accessibility.Public && p.Name == name).Any();
                    if (!writable) argument.Remove();
                }
            }
        }

        private static ITypeDefinition? ResolveAttributeType(string rawName, string[] usings, IDecompilerTypeSystem typeSystem)
        {
            var name = rawName.StartsWith("global::", StringComparison.Ordinal) ? rawName["global::".Length..] : rawName;
            var candidates = name.EndsWith("Attribute", StringComparison.Ordinal) ? new[] { name } : new[] { name + "Attribute", name };
            foreach (var candidate in candidates)
            {
                if (candidate.Contains('.'))
                {
                    if (typeSystem.Modules.SelectMany(m => m.TopLevelTypeDefinitions).FirstOrDefault(t => t.FullName == candidate) is { } direct)
                        return direct;
                    continue;
                }
                foreach (var ns in usings)
                {
                    var full = string.IsNullOrEmpty(ns) ? candidate : ns + "." + candidate;
                    if (typeSystem.Modules.SelectMany(m => m.TopLevelTypeDefinitions).FirstOrDefault(t => t.FullName == full) is { } match)
                        return match;
                }
            }
            return null;
        }
    }

    /// <summary>
    /// 多个引入命名空间存在同名可见类型时，仅写短名会触发 CS0104；按解析到的类型写成完全限定名。
    /// 工程编译时还会引用搜索目录下的全部程序集（含未直接引用的兄弟库），一并纳入可见类型检查。
    /// </summary>
    private sealed class AmbiguousSimpleTypes(IReadOnlyDictionary<(string Name, int Arity), HashSet<string>>? externalNamespaces = null) : IAstTransform
    {
        public void Run(AstNode rootNode, TransformContext context)
        {
            if (rootNode is SyntaxTree tree) Qualify(tree, context.TypeSystem, externalNamespaces);
        }

        internal static void Qualify(SyntaxTree tree, IDecompilerTypeSystem typeSystem,
            IReadOnlyDictionary<(string Name, int Arity), HashSet<string>>? externalNamespaces = null)
        {
            var mainModule = typeSystem.MainModule;
            var usings = tree.Members.OfType<UsingDeclaration>()
                .Where(u => !string.IsNullOrEmpty(u.Namespace))
                .Select(u => u.Namespace)
                .ToHashSet(StringComparer.Ordinal);
            if (usings.Count < 2) return;

            var byName = new Dictionary<(string Name, int Arity), HashSet<string>>();
            if (externalNamespaces is not null)
            {
                foreach (var (key, namespaces) in externalNamespaces)
                    byName[key] = new HashSet<string>(namespaces, StringComparer.Ordinal);
            }
            foreach (var module in typeSystem.Modules)
            {
                foreach (var top in module.TopLevelTypeDefinitions)
                {
                    if (!ReferenceEquals(module, mainModule) && top.Accessibility != Accessibility.Public) continue;
                    var key = (top.Name, top.TypeParameterCount);
                    if (!byName.TryGetValue(key, out var set)) byName[key] = set = new HashSet<string>(StringComparer.Ordinal);
                    set.Add(top.Namespace);
                }
            }

            bool IsAmbiguous(AstNode node, string identifier, ITypeDefinition def)
            {
                if (node.Ancestors.OfType<TypeDeclaration>().Any(t =>
                    t.TypeParameters.Any(p => p.Name == identifier)
                    || t.Members.OfType<TypeDeclaration>().Any(n => n.Name == identifier)
                    || (node is IdentifierExpression && t.Members.OfType<EntityDeclaration>().Any(m => m is not TypeDeclaration && m.Name == identifier))))
                    return false;
                if (!byName.TryGetValue((def.Name, def.TypeParameterCount), out var namespaces) || namespaces.Count < 2)
                    return false;
                var inScope = usings.ToHashSet(StringComparer.Ordinal);
                foreach (var ns in node.Ancestors.OfType<NamespaceDeclaration>())
                {
                    var parts = ns.FullName.Split('.');
                    for (var i = 1; i <= parts.Length; i++)
                        inScope.Add(string.Join('.', parts[..i]));
                }
                var matches = new HashSet<string>(StringComparer.Ordinal);
                foreach (var ns in namespaces)
                    if (inScope.Contains(ns)) matches.Add(ns);
                return matches.Count > 1;
            }

            foreach (var simple in tree.Descendants.OfType<SimpleType>().ToArray())
            {
                if (simple.Parent is MemberType or UsingDeclaration or UsingAliasDeclaration or NamespaceDeclaration) continue;
                if (string.IsNullOrEmpty(simple.Identifier)) continue;
                var resolved = (simple.Annotation<TypeResolveResult>() ?? simple.Parent?.Annotation<TypeResolveResult>())?.Type;
                if (resolved?.GetDefinition() is not { } def) continue;
                if (IsAmbiguous(simple, simple.Identifier, def))
                    simple.ReplaceWith(QualifiedTypes.ConvertType(resolved));
            }

            foreach (var id in tree.Descendants.OfType<IdentifierExpression>().ToArray())
            {
                if (id.Parent is not MemberReferenceExpression member || member.Target != id) continue;
                if (string.IsNullOrEmpty(id.Identifier)) continue;
                if (id.Annotation<TypeResolveResult>()?.Type is not { } resolved || resolved.GetDefinition() is not { } def) continue;
                if (IsAmbiguous(id, id.Identifier, def))
                    id.ReplaceWith(new TypeReferenceExpression(QualifiedTypes.ConvertType(resolved)));
            }
        }
    }

    /// <summary>
    /// 仅部分恢复（含 Unrecovered 占位）且仍引用外部不可访问成员或违反泛型约束的函数/Lambda 体，
    /// 由共享泛型或代码折叠串入不可编译类型时，退回对应位置的 Unrecovered.Fail 占位抛出。
    /// </summary>
    private sealed class InvalidUnrecoveredBodies : IAstTransform
    {
        public void Run(AstNode rootNode, TransformContext context)
        {
            var mainModule = context.TypeSystem.MainModule;
            var conversions = CSharpConversions.Get(context.TypeSystem);
            foreach (var block in rootNode.Descendants.OfType<BlockStatement>().Reverse().ToArray())
            {
                if (!IsFunctionBody(block)) continue;
                if (FirstUnrecoveredAddress(block) is not { Found: true } marker) continue;
                if (!HasCompilabilityDefect(block, mainModule, conversions)) continue;
                block.Statements.Clear();
                Expression failure = marker.Address is { } addr
                    ? new InvocationExpression(new MemberReferenceExpression(new TypeReferenceExpression(GlobalType("Cpp2CS", "Unrecovered")), "Fail"), addr.Clone())
                    : new NullReferenceExpression();
                block.Statements.Add(new ThrowStatement(failure));
            }
        }

        private static bool IsFunctionBody(BlockStatement block) => block.Parent is MethodDeclaration or ConstructorDeclaration
            or OperatorDeclaration or Accessor or LambdaExpression or AnonymousMethodExpression or LocalFunctionDeclarationStatement;

        private static bool IsNestedFunction(AstNode node) => node is LambdaExpression or AnonymousMethodExpression or LocalFunctionDeclarationStatement;

        private static IEnumerable<AstNode> OwnNodes(BlockStatement block)
        {
            var stack = new Stack<AstNode>();
            foreach (var child in block.Children) stack.Push(child);
            while (stack.Count > 0)
            {
                var current = stack.Pop();
                yield return current;
                if (IsNestedFunction(current)) continue;
                foreach (var child in current.Children) stack.Push(child);
            }
        }

        private static (bool Found, Expression? Address) FirstUnrecoveredAddress(BlockStatement block)
        {
            foreach (var call in OwnNodes(block).OfType<InvocationExpression>())
            {
                if (call.Target is not MemberReferenceExpression { MemberName: "At" or "Value" or "Ref" or "Fail", Target: { } owner }) continue;
                if (!owner.ToString().EndsWith("Unrecovered", StringComparison.Ordinal)) continue;
                return (true, call.Arguments.FirstOrDefault());
            }
            return (false, null);
        }

        private static bool HasCompilabilityDefect(BlockStatement block, IModule mainModule, CSharpConversions conversions)
        {
            var enclosingType = block.GetParent<TypeDeclaration>()?.Annotation<TypeResolveResult>()?.Type.GetDefinition();
            foreach (var node in OwnNodes(block))
            {
                if (node is AstType astType && astType.Parent is TypeReferenceExpression or CastExpression or ObjectCreateExpression
                    or TypeOfExpression or VariableDeclarationStatement or MemberReferenceExpression or SimpleType or MemberType
                    && astType.ToString() != "var")
                {
                    if (astType.Annotation<TypeResolveResult>()?.Type is { } resolvedType
                        && (!IsTypeAccessible(resolvedType, mainModule) || HasInvalidTypeConstraints(resolvedType, conversions)))
                        return true;
                }
                if (node is MemberReferenceExpression or IdentifierExpression or ObjectCreateExpression or InvocationExpression)
                {
                    switch (node.Annotation<ResolveResult>())
                    {
                        case InvocationResolveResult { Member: IMethod method }:
                            if (!IsMemberAccessible(method, enclosingType, mainModule)) return true;
                            if (method.TypeArguments.Any(a => !IsTypeAccessible(a, mainModule))) return true;
                            if (HasInvalidMethodConstraints(method, conversions)) return true;
                            break;
                        case MemberResolveResult { Member: { } member }:
                            if (!IsMemberAccessible(member, enclosingType, mainModule)) return true;
                            break;
                    }
                }
                if (node is AssignmentExpression { Operator: AssignmentOperatorType.Assign, Left: { } lhs, Right: { } rhs }
                    && lhs.Annotation<ResolveResult>()?.Type is { Kind: TypeKind.Class } lhsType
                    && rhs.Annotation<ResolveResult>()?.Type is { Kind: TypeKind.Class } rhsType
                    && !conversions.ImplicitConversion(rhsType, lhsType).IsValid)
                    return true;
            }
            return false;
        }

        private static bool IsTypeAccessible(IType type, IModule mainModule) => type switch
        {
            ParameterizedType parameterized => IsTypeAccessible(parameterized.GenericType, mainModule)
                && parameterized.TypeArguments.All(a => IsTypeAccessible(a, mainModule)),
            ArrayType array => IsTypeAccessible(array.ElementType, mainModule),
            PointerType pointer => IsTypeAccessible(pointer.ElementType, mainModule),
            ByReferenceType byRef => IsTypeAccessible(byRef.ElementType, mainModule),
            TupleType tuple => tuple.ElementTypes.All(e => IsTypeAccessible(e, mainModule)),
            _ when type.GetDefinition() is { } definition => IsDefinitionAccessible(definition, mainModule),
            _ => true,
        };

        private static bool IsDefinitionAccessible(ITypeDefinition definition, IModule mainModule)
        {
            if (ReferenceEquals(definition.ParentModule, mainModule)) return true;
            var friend = definition.ParentModule?.InternalsVisibleTo(mainModule) == true;
            for (var current = definition; current is not null; current = current.DeclaringTypeDefinition)
            {
                if (current.Accessibility == Accessibility.Public) continue;
                if (friend && current.Accessibility is Accessibility.Internal or Accessibility.ProtectedOrInternal) continue;
                return false;
            }
            return true;
        }

        private static bool IsMemberAccessible(IMember member, ITypeDefinition? enclosingType, IModule mainModule)
        {
            if (!IsTypeAccessible(member.DeclaringType, mainModule)) return false;
            if (ReferenceEquals(member.ParentModule, mainModule)) return true;
            if (member.Accessibility == Accessibility.Public) return true;
            if (member.ParentModule?.InternalsVisibleTo(mainModule) == true
                && member.Accessibility is Accessibility.Internal or Accessibility.ProtectedOrInternal)
                return true;
            if (member.Accessibility is Accessibility.Protected or Accessibility.ProtectedOrInternal
                && enclosingType is not null && member.DeclaringTypeDefinition is { } owner
                && enclosingType.IsDerivedFrom(owner))
                return true;
            return false;
        }

        private static bool HasInvalidTypeConstraints(IType type, CSharpConversions conversions)
        {
            if (type is not ParameterizedType parameterized || parameterized.GetDefinition() is not { } definition) return false;
            if (definition.TypeParameters.Count != parameterized.TypeArguments.Count) return false;
            var substitution = parameterized.GetSubstitution();
            for (var i = 0; i < definition.TypeParameters.Count; i++)
                if (!SatisfiesConstraints(parameterized.TypeArguments[i], definition.TypeParameters[i], substitution, conversions))
                    return true;
            return false;
        }

        private static bool HasInvalidMethodConstraints(IMethod method, CSharpConversions conversions)
        {
            if (method.DeclaringType is ParameterizedType owner && HasInvalidTypeConstraints(owner, conversions)) return true;
            if (method.TypeParameters.Count == 0 || method.TypeArguments.Count != method.TypeParameters.Count) return false;
            for (var i = 0; i < method.TypeParameters.Count; i++)
                if (!SatisfiesConstraints(method.TypeArguments[i], method.TypeParameters[i], method.Substitution, conversions))
                    return true;
            return false;
        }

        private static bool SatisfiesConstraints(IType arg, ITypeParameter param, TypeVisitor substitution, CSharpConversions conversions)
        {
            if (param.HasValueTypeConstraint && (arg.IsReferenceType != false || arg.IsKnownType(KnownTypeCode.NullableOfT))) return false;
            if (param.HasReferenceTypeConstraint && arg.IsReferenceType != true) return false;
            if (param.HasDefaultConstructorConstraint)
            {
                if (arg is ITypeParameter tp)
                {
                    if (!tp.HasDefaultConstructorConstraint && !tp.HasValueTypeConstraint) return false;
                }
                else if (arg.Kind == TypeKind.Class && !arg.GetConstructors(c => c.Parameters.Count == 0 && c.Accessibility == Accessibility.Public).Any())
                    return false;
            }
            foreach (var rawBase in param.DirectBaseTypes)
            {
                if (rawBase.IsKnownType(KnownTypeCode.Object) || (param.HasValueTypeConstraint && rawBase.IsKnownType(KnownTypeCode.ValueType))) continue;
                var target = rawBase.AcceptVisitor(substitution);
                var conversion = conversions.ImplicitConversion(arg, target);
                if (!conversion.IsValid || conversion.IsUserDefined) return false;
            }
            return true;
        }
    }
}
