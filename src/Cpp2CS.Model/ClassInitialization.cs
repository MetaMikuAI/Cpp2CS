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

    /// <summary>
    /// 启动时提前构造的类型（<c>Il2CppEagerStaticClassConstruction</c>）：运行时在任何托管方法之前构造它，生成器在哪里都不为它插初始化检查，
    /// 因此没有哪个操作触发它的初始化。
    /// </summary>
    public static bool ConstructedAtStartup(TypeDef type) =>
        type.CustomAttributes.Any(a => a.Constructor.Owner is { Name: "Il2CppEagerStaticClassConstructionAttribute", Namespace: "Unity.IL2CPP.CompilerServices" });

    /// <summary>类型是否由触发它的操作来初始化：有静态构造函数，且不在启动时提前构造。</summary>
    private static bool InitializesOnUse(TypeDef type) => HasClassConstructor(type) && !ConstructedAtStartup(type);

    /// <summary>ECMA-335 II.10.5.3.1 精确初始化：无 beforefieldinit 且定义 .cctor。</summary>
    public static bool HasPreciseInitializer(TypeDef type) =>
        (type.Attributes & TypeAttributes.BeforeFieldInit) == 0 && HasClassConstructor(type);

    public static bool HasPreciseInitializer(TypeRef type) => type is DefinitionRef d && HasPreciseInitializer(d.Definition);

    /// <summary>静态字段读写或取址（ldsfld / stsfld / ldsflda，含线程静态字段）：定义 .cctor 即触发，不看 beforefieldinit。</summary>
    public static bool TriggersOnStaticField(TypeDef owner) => InitializesOnUse(owner);

    public static bool TriggersOnStaticField(TypeRef owner) => owner is DefinitionRef d && InitializesOnUse(d.Definition);

    /// <summary>值类型装箱（box）：运行时 Object::Box 经 NewAllocSpecific 调用 Runtime::ClassInit，定义 .cctor 即触发。</summary>
    public static bool TriggersOnBox(TypeRef type) => type is DefinitionRef d && InitializesOnUse(d.Definition);

    /// <summary>
    /// 对象创建（newobj）：
    /// 引用类型在运行时 Object::New（NewAllocSpecific）内触发 Runtime::ClassInit，定义 .cctor 即触发；
    /// 值类型在 IL2CPP 下展开为清零与构造调用，beforefieldinit 值类型不插初始化检查，无 beforefieldinit 维持 ECMA 精确规则。
    /// </summary>
    public static bool TriggersOnNewObject(TypeDef type) =>
        InitializesOnUse(type) && (!type.IsValueType || HasPreciseInitializer(type));

    public static bool TriggersOnNewObject(TypeRef type) => type is DefinitionRef d && TriggersOnNewObject(d.Definition);

    /// <summary>
    /// 方法调用（call，及 constrained. callvirt 解析到的值类型实现）是否触发声明类型的类初始化：
    /// 引用类型静态方法与引用类型构造函数（call .ctor，同类构造链 this(..) 由带调用方重载排除）定义 .cctor 即触发（不看 beforefieldinit）；
    /// 值类型实例方法（非 .ctor）随生成器的版本而定，见 <see cref="ValueInstanceCallsInitialize"/>；
    /// 值类型静态方法（存在 System.UIntPtr 例外）与值类型构造函数（与 newobj 共用 call .ctor 形式，beforefieldinit 不插检查）
    /// 维持 ECMA 精确初始化规则；引用类型普通实例方法不触发。
    /// </summary>
    private static bool TriggersOnCall(MethodDef callee, double metadataVersion)
    {
        var owner = callee.Owner;
        if (!InitializesOnUse(owner)) return false;
        if (callee.IsStatic)
            return owner.IsValueType ? HasPreciseInitializer(owner) : true;
        if (callee.Name == ".ctor")
            return owner.IsValueType ? HasPreciseInitializer(owner) : true;
        return owner.IsValueType && (HasPreciseInitializer(owner) || ValueInstanceCallsInitialize(metadataVersion));
    }

    /// <summary>
    /// 生成器在值类型实例方法的调用点前是否插初始化检查（声明类型是 beforefieldinit）。
    /// 依据是直接调用点的统计（目标唯一，调用方不是同一类型，不计启动时提前构造的类型）。元数据 v31：调用之前查过或取过这个类型的 8,574 处，
    /// 没有的 4 处，全是 System.UIntPtr。v29：没有的 1,176 处；紧邻调用有检查的 40 处，其中 38 处检查之后接着读静态存储，是为静态字段插的，另 2 处的检查一处在别的路径上，一处属于内联的静态方法。
    /// 没有 beforefieldinit 的类型在 v29 上只有 2 处调用，仍按 ECMA 精确规则。
    /// 同一份源码交给各版本的生成器，结果跟着元数据文件头的 31 走，与是哪个系列无关：2020.3、2021.1、2022.2（27、29）都不插，2021.3 的后期版本（31）插。
    /// </summary>
    private static bool ValueInstanceCallsInitialize(double metadataVersion) => metadataVersion >= 31;

    /// <summary>本类 .cctor 内部调用与引用类型的同类构造函数互调不触发本类初始化。</summary>
    public static bool TriggersOnCall(MethodRef callee, MethodRef caller, double metadataVersion)
    {
        if (!TriggersOnCall(callee.Method, metadataVersion)) return false;
        var sameOwner = TypeRefs.SameInstantiation(callee.DeclaringType, caller.DeclaringType);
        if (sameOwner && caller.Method.Name == ".cctor") return false;
        if (sameOwner && callee.Method.IsReferenceConstructor) return false;
        return true;
    }

    /// <summary>进入方法时声明类型是否已保证初始化完成：本类 .cctor 正在运行，声明类型为精确初始化（非 beforefieldinit），或在启动时提前构造。</summary>
    public static bool OwnerInitializedOnEntry(MethodDef method) =>
        method.Name == ".cctor" || HasPreciseInitializer(method.Owner) || ConstructedAtStartup(method.Owner);
}
