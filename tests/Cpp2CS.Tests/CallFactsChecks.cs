using System.Reflection;

namespace Cpp2CS.Tests;

/// <summary>可重写方法判定：虚方法可覆盖，封闭类型与 final 方法不可覆盖，非虚方法不可覆盖。</summary>
internal static class CallFactsChecks
{
    public static void Run(Assertions check)
    {
        var owner = new TypeDef { Index = 0, Assembly = "Tests.dll", Namespace = "Tests", Name = "Owner", Token = 0,
            Attributes = TypeAttributes.Public, IsValueType = false, IsEnum = false };
        var sealedOwner = new TypeDef { Index = 1, Assembly = "Tests.dll", Namespace = "Tests", Name = "Sealed", Token = 0,
            Attributes = TypeAttributes.Public | TypeAttributes.Sealed, IsValueType = false, IsEnum = false };
        var virtualMethod = new MethodDef { Index = 0, Owner = owner, Name = "Virtual", Token = 0,
            Attributes = MethodAttributes.Public | MethodAttributes.Virtual, ImplAttributes = 0, Slot = 0 };
        var finalMethod = new MethodDef { Index = 1, Owner = owner, Name = "Final", Token = 0,
            Attributes = MethodAttributes.Public | MethodAttributes.Virtual | MethodAttributes.Final, ImplAttributes = 0, Slot = 1 };
        var sealedVirtual = new MethodDef { Index = 2, Owner = sealedOwner, Name = "Virtual", Token = 0,
            Attributes = MethodAttributes.Public | MethodAttributes.Virtual, ImplAttributes = 0, Slot = 0 };
        var plain = new MethodDef { Index = 3, Owner = owner, Name = "Plain", Token = 0,
            Attributes = MethodAttributes.Public, ImplAttributes = 0, Slot = -1 };
        check.True(virtualMethod.IsOverridable, "开放类型上的非 final 虚方法可重写");
        check.True(!finalMethod.IsOverridable, "final 虚方法不可重写");
        check.True(!sealedVirtual.IsOverridable, "封闭类型上的虚方法不可重写");
        check.True(!plain.IsOverridable, "非虚方法不可重写");
    }
}
