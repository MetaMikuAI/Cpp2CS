using ICSharpCode.Decompiler.CSharp.Syntax;
using ICSharpCode.Decompiler.CSharp.Transforms;
using ICSharpCode.Decompiler.Semantics;
using ICSharpCode.Decompiler.TypeSystem;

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
}
