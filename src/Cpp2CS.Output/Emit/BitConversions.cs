using System.Runtime.CompilerServices;
using Mono.Cecil;
using Mono.Cecil.Cil;

namespace Cpp2CS.Output;

internal static class BitConversions
{
    public static bool Supports(ManagedTypes types, TypeRef from, TypeRef to)
    {
        if (from is not DefinitionRef || to is not DefinitionRef) return false;
        var width = types.Bits(from);
        return width == types.Bits(to) && (types.Kind(from), types.Kind(to), width) is
            (TypeKind.Int, TypeKind.Float, 32) or (TypeKind.Float, TypeKind.Int, 32)
            or (TypeKind.Int, TypeKind.Double, 64) or (TypeKind.Double, TypeKind.Int, 64);
    }

    internal const string StorageName = "FloatingPointBits";
    private static readonly ConditionalWeakTable<ModuleDefinition, TypeDefinition> storageTypes = new();

    // 内存中创建的核心库尚无 Cecil 的磁盘元数据读取器，直接采用本模块的作用域。
    internal static ModuleDefinition CoreLibrary(ModuleDefinition module) => module.TypeSystem.CoreLibrary switch
    {
        ModuleDefinition core => core,
        AssemblyNameReference reference => module.AssemblyResolver.Resolve(reference).MainModule,
        var scope => throw new NotSupportedException($"核心库作用域 {scope}"),
    };

    // 先使用目标核心库已声明的精确位转换。核心库自身不能通过调用自己实现位转换。
    public static void LoadLocal(ILProcessor il, VariableDefinition local, int width, bool floating)
    {
        var module = il.Body.Method.Module;
        var core = CoreLibrary(module);
        var (floatName, intName, converterName) = (width, floating) switch
        {
            (32, false) => ("Single", "Int32", "SingleToInt32Bits"),
            (32, true) => ("Single", "Int32", "Int32BitsToSingle"),
            (64, false) => ("Double", "Int64", "DoubleToInt64Bits"),
            (64, true) => ("Double", "Int64", "Int64BitsToDouble"),
            _ => throw new ArgumentOutOfRangeException(nameof(width)),
        };
        var from = floating ? intName : floatName;
        var to = floating ? floatName : intName;
        if (module != core && core.GetType("System", "BitConverter") is { IsPublic: true } converter
            && converter.Methods.Where(m => m.Name == converterName && m.IsPublic && m.IsStatic && !m.HasGenericParameters
                && m.Parameters.Count == 1 && m.Parameters[0].ParameterType.Resolve() == core.GetType("System", from)
                && m.ReturnType.Resolve() == core.GetType("System", to)).Take(2).ToArray() is [var method])
        {
            il.Emit(OpCodes.Ldloc, local);
            il.Emit(OpCodes.Call, module.ImportReference(method));
            return;
        }

        // 核心库或裁剪掉 BitConverter 的目标：数值字段在同一个局部的偏移 0 重叠，引用不离开局部。
        var storage = storageTypes.GetValue(module, m => DefineStorage(m, core));
        var bits = il.Body.Variables.FirstOrDefault(v => v.VariableType == storage);
        if (bits is null) il.Body.Variables.Add(bits = new VariableDefinition(storage));
        il.Emit(OpCodes.Ldloca, bits);
        il.Emit(OpCodes.Ldloc, local);
        il.Emit(OpCodes.Stfld, storage.Fields.Single(f => f.Name == from));
        il.Emit(OpCodes.Ldloca, bits);
        il.Emit(OpCodes.Ldfld, storage.Fields.Single(f => f.Name == to));
    }

    private static TypeDefinition DefineStorage(ModuleDefinition module, ModuleDefinition core)
    {
        var storage = new TypeDefinition(Skeleton.GeneratedNamespace(module, StorageName), StorageName, TypeAttributes.NotPublic | TypeAttributes.Sealed
            | TypeAttributes.SpecialName | TypeAttributes.ExplicitLayout, module.ImportReference(core.GetType("System", "ValueType")));
        foreach (var name in new[] { "Single", "Int32", "Double", "Int64" })
            storage.Fields.Add(new FieldDefinition(name, FieldAttributes.Assembly, module.ImportReference(core.GetType("System", name))) { Offset = 0 });
        module.Types.Add(storage);
        return storage;
    }
}
