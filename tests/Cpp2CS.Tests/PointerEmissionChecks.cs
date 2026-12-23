using System.Reflection;
using Cpp2CS.Ir;
using Cpp2CS.Output;
using Cpp2CS.Pipeline;

namespace Cpp2CS.Tests;

/// <summary>引用当指针用、指针局部怎样写：引用得到核心库的 Unsafe 时写成过得了 ILVerify 的样子，引用不到时照旧。</summary>
internal static class PointerEmissionChecks
{
    internal static void Run(Assertions check)
    {
        const MethodAttributes shared = MethodAttributes.Public | MethodAttributes.Static;
        var f = new FoldedCallChecks.Fixture();
        uint token = 0x06000a00;
        TypeRef Own(string name, int position = 0) => new GenericParameterRef(name, true, position) { Parameter = new GenericParameterDef { Name = name, Position = position, Attributes = 0 } };
        var helpers = f.AddType("mscorlib.dll", "Unsafe", TypeAttributes.NotPublic | TypeAttributes.Abstract | TypeAttributes.Sealed, ns: "System.Runtime.CompilerServices");
        foreach (var (name, returned, parameter) in new (string, TypeRef, TypeRef)[] { ("AsPointer", new PointerRef(f.Void), new ByRefRef(Own("T"))), ("AsRef", new ByRefRef(Own("T")), new PointerRef(f.Void)) })
            f.AddMethod(helpers, name, shared, returned, token++, f.Param("value", parameter)).GenericParameters = [new GenericParameterDef { Name = "T", Position = 0, Attributes = 0 }];
        var pointer = new PointerRef(f.Int64);
        var emitter = new BodyEmitter(new Skeleton(f.Model), f.Types);
        // 每种写法各有一个方法体，写在 assembly 里；返回写出的 CIL。
        (MethodDef Method, ManagedBody Body) Written(string assembly, Func<MethodRef, ManagedBlock> block, params ParameterDef[] parameters)
        {
            var method = f.AddMethod(f.AddType(assembly, $"Host{token}", TypeAttributes.Public), "Caller", shared, f.Void, token++, parameters);
            var self = new MethodRef(method, [], []);
            return (method, new(self, [block(self)]));
        }
        var value = new ArgumentValue(0, f.Int64, 64);
        ManagedStatement Take(string assembly, ManagedValue at) => new ManagedCall(1, new ManagedInvocation(new MethodRef(f.AddMethod(f.AddType(assembly, $"Taker{token}", TypeAttributes.Public), "Take", shared, f.Void, token++, f.Param("at", pointer)), [], []), null, [at], false), null);
        string Shape(Mono.Cecil.Cil.MethodBody body) => string.Join(" ", body.Instructions.Select(i => i.OpCode.Name == "call" ? ((Mono.Cecil.MethodReference)i.Operand).Name : i.OpCode.Name).Where(n => n is "AsPointer" or "AsRef" or "Take" or "add" or "conv.u" or "conv.i"));

        // 变量的地址当指针传；变量的地址加偏移再当指针传。
        var bodies = new List<(MethodDef Method, ManagedBody Body)>();
        string Passed(string assembly, bool moved)
        {
            ManagedValue at = new AddressValue(value);
            if (moved) at = new BinaryValue(BinOp.Add, at, new ArgumentValue(1, f.Int64, 64), pointer, 64);
            var made = Written(assembly, _ => new(0, [Take(assembly, at), new ManagedReturn(2, null)]), f.Param("x", f.Int64), f.Param("by", f.Int64));
            if (assembly == "mscorlib.dll") bodies.Add(made);
            emitter = new BodyEmitter(new Skeleton(f.Model), f.Types);
            return Shape(emitter.BuildInstance(made.Body));
        }
        check.Equal("AsPointer Take", Passed("mscorlib.dll", false), "引用转成指针写成 Unsafe.AsPointer");
        check.Equal("conv.u Take", Passed("Tests.dll", false), "反例：引用不到 Unsafe 时照旧转换");
        check.True(Passed("mscorlib.dll", true) is ['A', 's', 'P', 'o', 'i', 'n', 't', 'e', 'r', ..] offset && offset.Contains("add"), "引用加偏移当指针用：先转成指针再加");

        // 指针局部：先存进局部再传出去；addressed 时另外取它的地址。
        string Declared(string assembly, bool addressed)
        {
            var local = new LocalValue(new Variable(Storage.Temp(1), 1), pointer, 64);
            var made = Written(assembly, _ => new(0, [new ManagedAssignment(0, local, new AddressValue(value)), Take(assembly, local),
                .. addressed ? [new ManagedCall(1, new ManagedInvocation(new MethodRef(f.AddMethod(f.AddType(assembly, $"Taker{token}", TypeAttributes.Public), "Take", shared, f.Void, token++, f.Param("at", new ByRefRef(pointer))), [], []), null, [new AddressValue(local)], false), null)] : Array.Empty<ManagedStatement>(),
                new ManagedReturn(2, null)]), f.Param("x", f.Int64));
            if (assembly == "mscorlib.dll" && !addressed) bodies.Add(made);
            emitter = new BodyEmitter(new Skeleton(f.Model), f.Types);
            return string.Join(",", emitter.BuildInstance(made.Body).Variables.Select(v => v.VariableType.Name));
        }
        check.Equal("UIntPtr", Declared("mscorlib.dll", false), "指针局部按 native int 声明");
        check.Equal("Int64*", Declared("mscorlib.dll", true), "反例：取过地址的指针局部保持指针类型");
        check.Equal("Int64*", Declared("Tests.dll", false), "反例：引用不到 Unsafe 时照旧声明成指针");

        // 这些写法都过得了 ILVerify。
        var skeleton = new Skeleton(f.Model);
        emitter = new BodyEmitter(skeleton, f.Types);
        check.Equal(0, emitter.Emit(bodies.Select(b => b.Body), EmissionPolicy.Recovered).Count, "写出检查通过");
        var directory = Path.Combine(Path.GetTempPath(), "cpp2cs-pointers-" + Guid.NewGuid().ToString("N"));
        try
        {
            skeleton.Write(directory);
            var images = Directory.GetFiles(directory, "*.dll").ToDictionary(p => Path.GetFileNameWithoutExtension(p)!, p => Path.GetFileName(p)!);
            var failures = PublishedCilVerifier.Check(directory, images, [.. bodies.Select(b => new PublishedCilVerifier.MethodToken(Skeleton.ImageFileName(b.Method.Owner.Assembly), checked((int)skeleton.Method(b.Method).MetadataToken.ToUInt32())))]);
            check.Equal("", string.Join("；", failures.Values.Select(p => p.Detail)), "过得了 ILVerify");
        }
        finally
        {
            if (Directory.Exists(directory)) Directory.Delete(directory, recursive: true);
        }
    }
}
