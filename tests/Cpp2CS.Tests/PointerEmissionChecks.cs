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

        // 两条路径各存一个对象，之后当接口用：合流的类型只求到 object，局部按用处声明成接口。
        TypeDef Implementing(string name, params TypeRef[] interfaces)
        {
            var type = f.AddType("Tests.dll", name, TypeAttributes.Public);
            type.Interfaces = interfaces;
            f.AddMethod(type, ".ctor", MethodAttributes.Public | MethodAttributes.SpecialName | MethodAttributes.RTSpecialName, f.Void, token++);
            return type;
        }
        var contract = new DefinitionRef(f.AddType("Tests.dll", "IContract", TypeAttributes.Public | TypeAttributes.Interface | TypeAttributes.Abstract), []);
        var (first, second, other) = (Implementing("First", contract), Implementing("Second", contract), Implementing("Other"));
        string Merged(TypeDef one, TypeDef two, TypeRef merged)
        {
            var local = new LocalValue(new Variable(Storage.Temp(1), 1), merged, 64);
            ManagedValue Made(TypeDef type) => new NewObjectValue(new MethodRef(type.Methods[0], [], []), []);
            var use = new ManagedCall(5, new ManagedInvocation(new MethodRef(f.AddMethod(f.AddType("Tests.dll", $"Taker{token}", TypeAttributes.Public), "Take", shared, f.Void, token++, f.Param("at", contract)), [], []), null, [local], false), null);
            var made = Written("Tests.dll", _ => new(0, [new ManagedBranch(0, new ComparisonValue(Cond.Eq, value, new ConstantValue(0, f.Int64, 64), f.Types.Boolean), new ManagedEdge(1, []), new ManagedEdge(2, []))]), f.Param("x", f.Int64));
            var body = made.Body with { Blocks = [.. made.Body.Blocks, new(1, [new ManagedAssignment(1, local, Made(one)), new ManagedJump(1, new ManagedEdge(3, []))]), new(2, [new ManagedAssignment(2, local, Made(two)), new ManagedJump(2, new ManagedEdge(3, []))]), new(3, [use, new ManagedReturn(6, null)])] };
            if (two == second) bodies.Add((made.Method, body));
            emitter = new BodyEmitter(new Skeleton(f.Model), f.Types);
            return string.Join(",", emitter.BuildInstance(body).Variables.Select(v => v.VariableType.Name));
        }
        check.Equal("IContract", Merged(first, second, f.Object), "各来源都实现的接口：局部声明成它");
        check.Equal("Object", Merged(first, other, f.Object), "反例：有一个来源没有实现时照旧");
        check.Equal("First", Merged(first, first, new DefinitionRef(first, [])), "反例：原来的类型够用时不改声明");

        // 大小随类型实参而变的结构体数组：取元素里字段的地址，要先取元素的地址，不能把元素读出来。
        var (entry, owner) = (f.AddType("Tests.dll", "Entry", TypeAttributes.Public, valueType: true), f.AddType("Tests.dll", "EntryHost", TypeAttributes.Public));
        foreach (var type in new[] { entry, owner }) type.GenericParameters = [new GenericParameterDef { Name = "T", Position = 0, Attributes = 0 }];
        FieldDef Part(int index, string name, TypeRef type) => new() { Index = index, Owner = entry, Name = name, Type = type, Attributes = FieldAttributes.Public, Offset = index * 8 };
        TypeRef Open(TypeDef of) => new GenericParameterRef("T", false, 0) { Parameter = of.GenericParameters[0], Binding = new(NativeBindingKind.Shared, f.Object, 0) };
        entry.Fields = [Part(0, "count", f.Int32), Part(1, "value", new GenericParameterRef("T", false, 0) { Parameter = entry.GenericParameters[0] })];
        var element = new DefinitionRef(entry, [Open(owner)]);
        var walker = f.AddMethod(owner, "Caller", shared, f.Void, token++, f.Param("items", new ArrayRef(element, 1)), f.Param("at", f.Int32));
        var inside = new AddressValue(new FieldValue(new ArrayElementValue(new ArgumentValue(0, new ArrayRef(element, 1), 64), new ArgumentValue(1, f.Int32, 32), element, 0), new FieldRef(entry.Fields[0], element), f.Int32, 32));
        var taker = new MethodRef(f.AddMethod(f.AddType("Tests.dll", "EntryTaker", TypeAttributes.Public), "Take", shared, f.Void, token++, f.Param("at", new ByRefRef(f.Int32))), [], []);
        var walked = new ManagedBody(new(walker, [Open(owner)], []), [new(0, [new ManagedCall(1, new ManagedInvocation(taker, null, [inside], false), null), new ManagedReturn(2, null)])]);
        emitter = new BodyEmitter(new Skeleton(f.Model), f.Types);
        check.Equal("ldarg ldarg ldelema ldflda call ret", string.Join(" ", emitter.BuildInstance(walked).Instructions.Select(i => i.OpCode.Name).Where(n => n != "nop")), "大小可变的结构体数组：从元素的地址取字段的地址");

        // 前面几种写法都过得了 ILVerify。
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

        // 读自己的字段不会抛出：try 里赋值之前只有它时，处理块读到的局部算有定义。
        bool Defined(bool own)
        {
            var node = f.AddType("Tests.dll", $"Node{token}", TypeAttributes.Public);
            node.Fields = [new() { Index = 0, Owner = node, Name = "at", Type = f.Int64, Attributes = FieldAttributes.Public, Offset = 0x10 }];
            var self = new DefinitionRef(node, []);
            var method = f.AddMethod(node, "Run", MethodAttributes.Public, f.Int64, token++, f.Param("other", self));
            var (read, kept) = (new LocalValue(new Variable(Storage.Temp(1), 1), f.Int64, 64), new LocalValue(new Variable(Storage.Temp(2), 1), f.Int64, 64));
            var use = new ManagedCall(3, new ManagedInvocation(new MethodRef(f.AddMethod(node, "Use", shared, f.Void, token++), [], []), null, [], false), null);
            return Cpp2CS.Managed.Analysis.LocalDefinitions.Check(new(new MethodRef(method, [], []),
            [
                new(0, [new ManagedJump(0, new ManagedEdge(1, []))]),
                new(1, [new ManagedAssignment(1, read, new FieldValue(new ArgumentValue(own ? -1 : 0, self, 64), new FieldRef(node.Fields[0], self), f.Int64, 64)), new ManagedAssignment(2, kept, new ConstantValue(0, f.Int64, 64)), use, new ManagedReturn(4, read)]),
                new(5, [new ManagedReturn(5, kept)]),
            ]) { Regions = [new([1], 5, [5], new LocalValue(new Variable(Storage.Temp(3), 1), f.Object, 64), ManagedRegionKind.Catch)] }) is null;
        }
        check.True(Defined(true), "try 里赋值之前只读了自己的字段：处理块里的局部有定义");
        check.True(!Defined(false), "反例：读别的对象的字段可能抛出，那时局部还没有赋值");
    }
}
