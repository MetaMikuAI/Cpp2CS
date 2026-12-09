using Mono.Cecil;
using Mono.Cecil.Cil;

namespace Cpp2CS.Output;

public sealed partial class Skeleton
{
    internal sealed record HoleMarkers(MethodDefinition At, MethodDefinition Fail, MethodDefinition Value, MethodDefinition Ref)
    {
        internal bool Calls(Instruction instruction) => instruction.OpCode == OpCodes.Call
            && instruction.Operand is MethodReference reference && reference.GetElementMethod() is MethodDefinition method
            && (method == At || method == Fail || method == Value || method == Ref);
    }

    private readonly Dictionary<ModuleDefinition, HoleMarkers> markers = [];

    public bool HasUnrecovered(MethodDef definition)
    {
        var method = Method(definition);
        return method.HasBody && markers.TryGetValue(method.Module, out var helpers)
            && method.Body.Instructions.Any(helpers.Calls);
    }

    internal static string GeneratedNamespace(ModuleDefinition module, string name)
    {
        var ns = "Cpp2CS";
        for (var i = 1; module.GetType(ns, name) is not null; i++) ns = $"Cpp2CS.Generated{i}";
        return ns;
    }

    internal static bool IsGeneratedNamespace(string ns) => ns == "Cpp2CS" || ns.StartsWith("Cpp2CS.Generated", StringComparison.Ordinal);

    internal static bool IsMarkerType(string name, string ns, bool specialName) => specialName && name == "Unrecovered" && IsGeneratedNamespace(ns);

    /// <summary>检查已经落盘的程序集。标记方法由所属模块定义，调用外部库中同名方法不算此模块的占位体。</summary>
    public static bool HasPublishedMarker(MethodDefinition method) => method.HasBody && method.Body.Instructions.Any(i =>
        i.OpCode == OpCodes.Call && i.Operand is MethodReference reference
        && reference.GetElementMethod().DeclaringType is TypeDefinition type && type.Module == method.Module
        && IsMarkerType(type.Name, type.Namespace, type.IsSpecialName) && reference.Name is "Fail" or "At" or "Value" or "Ref");

    private void EmitMissingBody(ILProcessor il, ulong address)
    {
        il.Emit(OpCodes.Ldc_I8, unchecked((long)address));
        il.Emit(OpCodes.Call, Markers(il.Body.Method.Module).Fail);
        il.Emit(OpCodes.Throw);
    }

    internal HoleMarkers Markers(ModuleDefinition module)
    {
        if (markers.TryGetValue(module, out var existing)) return existing;
        var type = new TypeDefinition(GeneratedNamespace(module, "Unrecovered"), "Unrecovered", TypeAttributes.NotPublic | TypeAttributes.Abstract
            | TypeAttributes.Sealed | TypeAttributes.SpecialName | TypeAttributes.BeforeFieldInit, Import(module, Corlib("System.Object")));
        module.Types.Add(type);
        MethodDefinition Method(string name, string returns)
        {
            var method = new MethodDefinition(name, MethodAttributes.Public | MethodAttributes.Static | MethodAttributes.HideBySig, Import(module, Corlib(returns)));
            method.Parameters.Add(new ParameterDefinition("address", ParameterAttributes.None, Import(module, Corlib("System.UInt64"))));
            var il = method.Body.GetILProcessor();
            il.Emit(OpCodes.Ldnull);
            il.Emit(OpCodes.Throw);
            type.Methods.Add(method);
            return method;
        }
        var value = Method("Value", "System.Object");
        var parameter = new GenericParameter("T", value);
        value.GenericParameters.Add(parameter);
        value.ReturnType = parameter;
        return markers[module] = new(Method("At", "System.Void"), Method("Fail", "System.Exception"), value, AddRefMarker(value));
    }

    internal static MethodDefinition AddRefMarker(MethodDefinition value)
    {
        var byRef = new MethodDefinition("Ref", value.Attributes, value.ReturnType);
        var element = new GenericParameter("T", byRef);
        byRef.GenericParameters.Add(element);
        byRef.ReturnType = new ByReferenceType(element);
        byRef.Parameters.Add(new ParameterDefinition("address", ParameterAttributes.None, value.Parameters[0].ParameterType));
        var il = byRef.Body.GetILProcessor();
        il.Emit(OpCodes.Ldnull);
        il.Emit(OpCodes.Throw);
        value.DeclaringType.Methods.Add(byRef);
        return byRef;
    }
}
