using ICSharpCode.Decompiler.CSharp;
using ICSharpCode.Decompiler.CSharp.Syntax;
using ICSharpCode.Decompiler.CSharp.Transforms;
using ICSharpCode.Decompiler.IL;
using ICSharpCode.Decompiler.TypeSystem;

namespace Cpp2CS.Output;

public static partial class Decompilation
{
    /// <summary>属性保留显式访问器时，IL 的直接字段访问使用源码中的实际后备字段。</summary>
    private sealed class ExplicitBackingFields : IAstTransform
    {
        public void Run(AstNode rootNode, TransformContext context)
        {
            foreach (var owner in rootNode.Descendants.OfType<TypeDeclaration>())
            {
                var fields = new Dictionary<string, (IField Field, string Name)>();
                foreach (var declaration in owner.Members.OfType<FieldDeclaration>())
                    foreach (var variable in declaration.Variables)
                        if ((variable.GetSymbol() ?? declaration.GetSymbol()) is IField field)
                            fields[field.Name] = (field, variable.Name);
                if (fields.Count == 0) continue;

                var names = new Dictionary<IMember, (IField Field, string Name, bool GetterOnly)>();
                foreach (var property in owner.Members.OfType<PropertyDeclaration>())
                {
                    if (property.Getter?.Body is null && property.Setter?.Body is null || property.GetSymbol() is not IProperty symbol
                        || symbol.ReturnType is ByReferenceType) continue;
                    if (!fields.TryGetValue($"<{symbol.Name}>k__BackingField", out var backing)
                        || backing.Field.IsStatic != symbol.IsStatic || !backing.Field.ReturnType.Equals(symbol.ReturnType)) continue;
                    names[backing.Field.MemberDefinition] = names[symbol.MemberDefinition] = (backing.Field, backing.Name, property.Setter is null);
                }
                if (names.Count == 0) continue;
                foreach (var expression in owner.Descendants.OfType<Expression>().Where(e => e is MemberReferenceExpression or IdentifierExpression).ToArray())
                {
                    if (expression.GetSymbol() is not IMember target
                        || !names.TryGetValue(target.MemberDefinition, out var backing)) continue;
                    var nested = expression.GetParent<TypeDeclaration>() != owner;
                    if (nested && expression is IdentifierExpression && !backing.Field.IsStatic) continue;
                    var direct = expression.Annotations.Any(a => a switch
                    {
                        LdFlda f => Equals(f.Field.MemberDefinition, backing.Field.MemberDefinition),
                        LdsFlda f => Equals(f.Field.MemberDefinition, backing.Field.MemberDefinition),
                        _ => false
                    });
                    if (!direct && !(backing.GetterOnly && !nested && expression.Parent is AssignmentExpression { Operator: AssignmentOperatorType.Assign } write
                        && write.Left == expression && write.GetParent<EntityDeclaration>() is ConstructorDeclaration ctor
                        && ctor.HasModifier(Modifiers.Static) == backing.Field.IsStatic)) continue;
                    if (expression is MemberReferenceExpression member) member.MemberName = backing.Name;
                    else if (expression is IdentifierExpression identifier)
                    {
                        Expression receiver = backing.Field.IsStatic ? new TypeReferenceExpression(QualifiedTypes.ConvertType(target.DeclaringType))
                            : new ThisReferenceExpression();
                        identifier.ReplaceWith(new MemberReferenceExpression(receiver, backing.Name));
                    }
                }
            }
        }
    }
}
