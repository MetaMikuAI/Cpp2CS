using System.Collections.Concurrent;
using System.Reflection;

namespace Cpp2CS.Model;

/// <summary>
/// 基础类库补入声明的固定清单：当样本裁剪掉了基础类库的公开成员、但所在类型仍存在于元数据中时，
/// 骨架按需补入对应无方法体的标准库声明，避免下降因缺少声明而留洞。清单固定写在此处，不按样本增减。
/// </summary>
public static class StandardLibrarySupplements
{
    public sealed record Entry(
        string Assembly,
        string OwnerFullName,
        string Name,
        string ReturnTypeFullName,
        IReadOnlyList<(string TypeFullName, string Name)> Parameters,
        MethodAttributes Attributes,
        MethodImplAttributes ImplAttributes,
        string Provenance)
    {
        public string Signature => $"{ReturnTypeFullName} {OwnerFullName}::{Name}({string.Join(", ", Parameters.Select(p => p.TypeFullName))})";
    }

    /// <summary>
    /// 固定清单（每项须核实基础类库公开签名及 libil2cpp 运行时对应关系）。
    /// 补入的只是方法签名（占位声明），不是真实实现；骨架里没有方法体的静态方法标成
    /// <see cref="MethodImplAttributes.InternalCall"/>，该实现标志不代表真实实现的形式。
    /// </summary>
    public static IReadOnlyList<Entry> Entries { get; } =
    [
        new(
            Assembly: "mscorlib.dll",
            OwnerFullName: "System.Runtime.CompilerServices.RuntimeHelpers",
            Name: "RunClassConstructor",
            ReturnTypeFullName: "System.Void",
            Parameters: [("System.RuntimeTypeHandle", "type")],
            Attributes: MethodAttributes.Public | MethodAttributes.Static | MethodAttributes.HideBySig,
            ImplAttributes: MethodImplAttributes.InternalCall,
            Provenance: "ECMA-335 第 IV 部分 / mscorlib 公开声明 public static void RunClassConstructor(RuntimeTypeHandle type)；"
                + "在 Mono 的 mscorlib 中该公开重载为托管包装（检查句柄非空后调用私有内部调用 RunClassConstructor(System.IntPtr)）；"
                + "libil2cpp 内部调用表仅登记 RunClassConstructor(System.IntPtr)（libil2cpp.icalls:250，实现于 icalls/mscorlib/System.Runtime.CompilerServices/RuntimeHelpers.cpp:77-86），"
                + "与初始化检查慢路径 codegen/il2cpp-codegen-il2cpp.cpp:250-253（il2cpp-codegen-il2cpp.h:665-671）同调 il2cpp::vm::Runtime::ClassInit；"
                + "由 ldtoken 所得句柄非空，两者在此行为等价（占位声明上的 InternalCall 标志仅为无体静态方法写法，不代表真实实现形式）"),
        // 生成代码把这些方法内联成一两条指令，游戏自己没有调用时连同声明一起被裁掉。
        Pure("Math", "Truncate", "Double", "Double", "d"),
        Pure("Math", "Floor", "Double", "Double", "d"),
        Pure("Math", "Ceiling", "Double", "Double", "a"),
        Pure("Math", "Round", "Double", "Double", "a"),
        Pure("Math", "Sqrt", "Double", "Double", "d"),
        Pure("Math", "Abs", "Double", "Double", "value"),
        Pure("Math", "Abs", "Single", "Single", "value"),
        Pure("BitConverter", "SingleToInt32Bits", "Int32", "Single", "value"),
        Pure("BitConverter", "Int32BitsToSingle", "Single", "Int32", "value"),
        Pure("BitConverter", "DoubleToInt64Bits", "Int64", "Double", "value"),
        Pure("BitConverter", "Int64BitsToDouble", "Double", "Int64", "value"),
    ];

    /// <summary>只由一个数值实参算出结果的公开静态方法。</summary>
    private static Entry Pure(string owner, string name, string result, string parameter, string parameterName) => new(
        "mscorlib.dll", $"System.{owner}", name, $"System.{result}", [($"System.{parameter}", parameterName)],
        MethodAttributes.Public | MethodAttributes.Static | MethodAttributes.HideBySig, MethodImplAttributes.InternalCall,
        $"mscorlib 公开声明 public static {result} {owner}.{name}({parameter})；占位声明上的 InternalCall 标志仅为无体静态方法写法");

    internal static MethodRef? TryGet(
        ManagedTypes types,
        ConcurrentDictionary<string, MethodDef> cache,
        string ownerFullName,
        string name,
        ReadOnlySpan<TypeRef> parameters)
    {
        foreach (var entry in Entries)
        {
            if (entry.OwnerFullName != ownerFullName || entry.Name != name || entry.Parameters.Count != parameters.Length)
                continue;
            if (types.CorlibDefinition(entry.OwnerFullName) is not { } owner) return null;
            if (types.CorlibDefinition(entry.ReturnTypeFullName) is not { } returnTypeDef) return null;
            var expectedParams = new ParameterDef[entry.Parameters.Count];
            var matched = true;
            for (var i = 0; i < entry.Parameters.Count; i++)
            {
                if (types.CorlibDefinition(entry.Parameters[i].TypeFullName) is not { } paramDef) { matched = false; break; }
                var paramRef = new DefinitionRef(paramDef, []);
                if (!paramRef.Equals(parameters[i])) { matched = false; break; }
                expectedParams[i] = new ParameterDef(entry.Parameters[i].Name, paramRef, ParameterAttributes.None, null, false);
            }
            if (!matched) continue;

            var method = cache.GetOrAdd(entry.Signature, _ => new MethodDef
            {
                Index = -1,
                Owner = owner,
                Name = entry.Name,
                Token = 0,
                Attributes = entry.Attributes,
                ImplAttributes = entry.ImplAttributes,
                Slot = -1,
                ReturnType = new DefinitionRef(returnTypeDef, []),
                Parameters = expectedParams,
                IsSupplemental = true,
                SupplementalProvenance = entry.Provenance,
            });
            return new MethodRef(method, [], []);
        }
        return null;
    }

    /// <summary>枚举在当前样本元数据下可适用（所在类型与参数/返回类型均存在，且元数据原缺失）的全部补入声明。</summary>
    public static IEnumerable<MethodRef> Applicable(ManagedTypes types)
    {
        foreach (var entry in Entries)
        {
            if (types.CorlibDefinition(entry.OwnerFullName) is null) continue;
            var paramRefs = new TypeRef[entry.Parameters.Count];
            var ok = true;
            for (var i = 0; i < entry.Parameters.Count; i++)
            {
                if (types.CorlibDefinition(entry.Parameters[i].TypeFullName) is not { } pDef) { ok = false; break; }
                paramRefs[i] = new DefinitionRef(pDef, []);
            }
            if (!ok) continue;
            if (types.CorlibMethod(entry.OwnerFullName, entry.Name, paramRefs) is { Method.IsSupplemental: true } method)
                yield return method;
        }
    }
}
