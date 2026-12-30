using System.Reflection;
using Cpp2CS.Ir;
using Cpp2CS.Model;
using Cpp2CS.Recovery.Inlining;

namespace Cpp2CS.Tests;

/// <summary>访问不到的成员：源码里本来就是另一种写法，或者模板单独看时少了一点调用方才有的线索。每条配一个真的不同的反例。</summary>
internal static partial class InlineRulesChecks
{
    private static void Reach(Assertions check)
    {
        Reach_ExplicitImplementation(check);
    }

    /// <summary>using (scope) 的 Dispose 是显式实现的，私有：源码写的是受约束的接口调用，去虚化成了直接调用。</summary>
    private static void Reach_ExplicitImplementation(Assertions check)
    {
        foreach (var (name, hidden, implements) in new[] { ("显式实现的接口方法写成受约束调用", false, true), ("接口也引用不到时照旧", true, true), ("私有方法没有实现接口时照旧", false, false) })
        {
            var f = new Lab();
            var contract = f.E.AddType(f.E.Core, "Core", "ICloseable", (hidden ? TypeAttributes.NotPublic : TypeAttributes.Public) | TypeAttributes.Interface | TypeAttributes.Abstract);
            var declared = f.E.AddSlotted(contract, "Close", MethodAttributes.Public | MethodAttributes.Virtual | MethodAttributes.Abstract, 0, f.E.Void);
            var (scope, _) = f.Struct("Scope", ("id", f.E.Int32));
            var close = f.E.AddSlotted(scope, "Core.ICloseable.Close", MethodAttributes.Private | MethodAttributes.Virtual | MethodAttributes.Final, 2, f.E.Void);
            scope.VTable = [null, null, Env.Ref(close)];
            scope.InterfaceOffsets = [(Env.Ref(contract), implements ? 2 : 1)];
            var (caller, held) = (f.Caller(f.E.Void), f.Local(1, Env.Ref(scope)));
            var result = f.Fold(caller, f.One(caller, f.Call(0x10, f.Method(f.Pool, "Open", Env.Ref(scope)), held, null), f.Secret(0x11, close, null, new AddressValue(held)), new ManagedReturn(0x12, null)),
                (f.Look, f.One(f.Look, new ManagedReturn(1, null))));
            var written = result.Body.Blocks.SelectMany(b => b.Statements).OfType<ManagedCall>().Last().Invocation;
            check.Equal(implements && !hidden, written is { Virtual: true, Constraint: DefinitionRef { Definition: var owner } } && owner == scope && written.Method.Method == declared, $"可达：{name}");
        }
    }
}
