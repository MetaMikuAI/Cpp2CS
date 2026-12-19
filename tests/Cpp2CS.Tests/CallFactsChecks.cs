using System.Reflection;
using Cpp2CS.Output;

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

        sealedOwner.BaseType = new DefinitionRef(owner, []);
        sealedOwner.VTable = [new(sealedVirtual, [], [])];
        var caller = new MethodRef(sealedVirtual, [], []);
        var receiver = new ArgumentValue(0, new DefinitionRef(sealedOwner, []), 64);
        var direct = new ManagedInvocation(new(virtualMethod, [], []), receiver, [], false);
        check.True(BodyValidation.ChangesDirectDispatch(direct, caller), "非当前实例的基类直调不可改调已重写的槽");
        check.True(!BodyValidation.ChangesDirectDispatch(direct with { Virtual = true }, caller), "原本虚分派的调用保留重写实现");
        check.True(!BodyValidation.ChangesDirectDispatch(direct with { Receiver = receiver with { Index = -1 } }, caller),
            "当前实例的基类直调使用 call");
        var root = new TypeDef { Index = 2, Assembly = "Tests.dll", Namespace = "Tests", Name = "Root", Token = 0,
            Attributes = TypeAttributes.Public, IsValueType = false, IsEnum = false };
        var original = new MethodDef { Index = 4, Owner = root, Name = "Virtual", Token = 0,
            Attributes = MethodAttributes.Public | MethodAttributes.Virtual, ImplAttributes = 0, Slot = 0 };
        root.VTable = [new(original, [], [])];
        owner.BaseType = new DefinitionRef(root, []);
        var boxed = direct with { Receiver = new ArgumentValue(0, owner.BaseType, 64) };
        check.True(!BodyValidation.ChangesDirectDispatch(boxed, caller), "接收者静态类型为目标祖类时同号槽不代表重写");
        check.True(BodyValidation.ChangesDirectDispatch(direct with { Method = new(original, [], []) }, caller),
            "隔代继承仍须核对基类槽");
        sealedOwner.VTable = [direct.Method];
        check.True(!BodyValidation.ChangesDirectDispatch(direct, caller), "继承原实现的槽不改变目标");
    }
}
