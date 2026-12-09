using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;
using ICSharpCode.Decompiler;
using ICSharpCode.Decompiler.CSharp;
using ICSharpCode.Decompiler.CSharp.Syntax;
using ICSharpCode.Decompiler.IL;
using ICSharpCode.Decompiler.Metadata;
using ICSharpCode.Decompiler.TypeSystem;

namespace Cpp2CS.Output;

public static partial class Decompilation
{
    private static DecompilerSettings ExplicitClosures(DecompilerSettings settings)
    {
        var visible = settings.Clone();
        visible.AnonymousMethods = false;
        visible.AnonymousTypes = false;
        visible.LocalFunctions = false;
        return visible;
    }

    /// <summary>按实际 MethodDef 找到被闭包折叠隐藏的成员。状态机有单独的源码投影。</summary>
    private static ILookup<TypeDefinitionHandle, int> ClosureTargets(PEFile file, DecompilerSettings settings, IReadOnlySet<int>? chosen)
    {
        var expanded = ExplicitClosures(settings);
        bool Hidden(EntityHandle entity) => CSharpDecompiler.MemberIsHidden(file, entity, settings)
            && !CSharpDecompiler.MemberIsHidden(file, entity, expanded);
        IEnumerable<(TypeDefinitionHandle Top, int Method)> Targets()
        {
            if (chosen is null) yield break;
            foreach (var token in chosen)
            {
                var method = (MethodDefinitionHandle)MetadataTokens.EntityHandle(token);
                var owner = file.Metadata.GetMethodDefinition(method).GetDeclaringType();
                var top = owner;
                var hidden = Hidden(method);
                while (file.Metadata.GetTypeDefinition(top).GetDeclaringType() is var parent && !parent.IsNil)
                {
                    hidden |= Hidden(top);
                    top = parent;
                }
                if (hidden) yield return (top, token);
            }
        }
        return Targets().ToLookup(t => t.Top, t => t.Method);
    }

    /// <summary>声明和已经提升成 lambda 的函数都算可见，只接受本模块的定义令牌。</summary>
    private static IEnumerable<int> VisibleMethods(SyntaxTree tree, IModule module)
    {
        foreach (var node in tree.Descendants)
        {
            var method = node switch
            {
                MethodDeclaration declaration => declaration.GetSymbol() as IMethod,
                LambdaExpression or AnonymousMethodExpression or LocalFunctionDeclarationStatement => node.Annotation<ILFunction>()?.Method,
                _ => null,
            };
            if (method?.ParentModule == module && method.MetadataToken.Kind == HandleKind.MethodDefinition)
                yield return MetadataTokens.GetToken(method.MetadataToken);
        }
    }
}
