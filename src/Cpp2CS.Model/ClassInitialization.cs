using System.Reflection;

namespace Cpp2CS.Model;

/// <summary>
/// IL2CPP 类初始化（.cctor）触发规则的单处定义，供恢复内核与执行对照器共用。
/// 按生成代码的统计核对结果与 ECMA-335 II.10.5.3 确定：经统计核对的指令种类遵循 IL2CPP 生成规则，其余保持 ECMA 规则。
/// </summary>
public static class ClassInitialization
{
    /// <summary>类型是否定义静态构造函数（.cctor）。</summary>
    public static bool HasClassConstructor(TypeDef type) => type.Methods.Any(m => m.Name == ".cctor");

    public static bool HasClassConstructor(TypeRef type) => type is DefinitionRef d && HasClassConstructor(d.Definition);

    /// <summary>ECMA-335 II.10.5.3.1 精确初始化：无 beforefieldinit 且定义 .cctor。</summary>
    public static bool HasPreciseInitializer(TypeDef type) =>
        (type.Attributes & TypeAttributes.BeforeFieldInit) == 0 && HasClassConstructor(type);

    public static bool HasPreciseInitializer(TypeRef type) => type is DefinitionRef d && HasPreciseInitializer(d.Definition);

    /// <summary>静态字段读写或取址（ldsfld / stsfld / ldsflda，含线程静态字段）：定义 .cctor 即触发，不看 beforefieldinit。</summary>
    public static bool TriggersOnStaticField(TypeDef owner) => HasClassConstructor(owner);

    public static bool TriggersOnStaticField(TypeRef owner) => HasClassConstructor(owner);

    /// <summary>值类型装箱（box）：运行时 Object::Box 经 NewAllocSpecific 调用 Runtime::ClassInit，定义 .cctor 即触发。</summary>
    public static bool TriggersOnBox(TypeRef type) => HasClassConstructor(type);

    /// <summary>
    /// 对象创建（newobj）：
    /// 引用类型在运行时 Object::New（NewAllocSpecific）内触发 Runtime::ClassInit，定义 .cctor 即触发；
    /// 值类型在 IL2CPP 下展开为清零与构造调用，beforefieldinit 值类型不插初始化检查，无 beforefieldinit 维持 ECMA 精确规则。
    /// </summary>
    public static bool TriggersOnNewObject(TypeDef type) =>
        type.IsValueType ? HasPreciseInitializer(type) : HasClassConstructor(type);

    public static bool TriggersOnNewObject(TypeRef type) => type is DefinitionRef d && TriggersOnNewObject(d.Definition);

    /// <summary>
    /// 方法调用（call，及 constrained. callvirt 解析到的值类型实现）是否触发声明类型的类初始化：
    /// 引用类型静态方法、值类型实例方法（非 .ctor）与引用类型构造函数（call .ctor，同类构造链 this(..) 由带调用方重载排除）
    /// 定义 .cctor 即触发（不看 beforefieldinit）；
    /// 值类型静态方法（存在 System.UIntPtr 例外）与值类型构造函数（与 newobj 共用 call .ctor 形式，beforefieldinit 不插检查）
    /// 维持 ECMA 精确初始化规则；引用类型普通实例方法不触发。
    /// </summary>
    public static bool TriggersOnCall(MethodDef callee)
    {
        var owner = callee.Owner;
        if (!HasClassConstructor(owner)) return false;
        if (callee.IsStatic)
            return owner.IsValueType ? HasPreciseInitializer(owner) : true;
        if (callee.Name == ".ctor")
            return owner.IsValueType ? HasPreciseInitializer(owner) : true;
        return owner.IsValueType;
    }

    /// <summary>带调用方上下文的调用触发判定：排除本类 .cctor 内部调用及引用类型同类构造链（this(..)）。</summary>
    public static bool TriggersOnCall(MethodRef callee, MethodRef caller)
    {
        if (!TriggersOnCall(callee.Method)) return false;
        var sameOwner = TypeRefs.SameInstantiation(callee.DeclaringType, caller.DeclaringType);
        if (sameOwner && caller.Method.Name == ".cctor") return false;
        if (sameOwner && callee.Method.IsReferenceConstructor) return false;
        return true;
    }

    /// <summary>进入方法时声明类型是否已保证初始化完成：本类 .cctor 正在运行，或声明类型为精确初始化（非 beforefieldinit）。</summary>
    public static bool OwnerInitializedOnEntry(MethodDef method) =>
        method.Name == ".cctor" || HasPreciseInitializer(method.Owner);
}
