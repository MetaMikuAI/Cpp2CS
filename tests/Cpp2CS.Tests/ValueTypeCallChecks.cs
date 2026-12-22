using System.Buffers.Binary;
using System.Reflection;
using Cpp2CS.Image;
using Cpp2CS.Ir;
using Cpp2CS.Output;
using Cpp2CS.Recovery.Calls;
using Cpp2CS.Recovery.Inlining;
using Cpp2CS.Recovery.Lowering;
using Mono.Cecil.Cil;

namespace Cpp2CS.Tests;

/// <summary>值类型与引用类型调用的写法：无约束的值类型实例方法写成 call，引用的非虚方法与受约束调用保持 callvirt。</summary>
internal static class ValueTypeCallChecks
{
    private sealed class Layouts : ITypeLayouts
    {
        public TypeLayout? Of(DefinitionRef type) => null;
        public (int Size, int Alignment) SizeAndAlignment(TypeRef type) => (8, 8);
        public (int Size, int Alignment)? TrySizeAndAlignment(TypeRef type) => (8, 8);
    }

    private sealed class Fixture
    {
        public required ProgramModel Model { get; init; }
        public required ManagedTypes Types { get; init; }
        public required TypeRef ValueType { get; init; }
        public required TypeRef ReferenceType { get; init; }
        public required MethodDef ValueMethod { get; init; }
        public required MethodDef ValueVirtualMethod { get; init; }
        public required MethodDef ReferenceMethod { get; init; }
        public required MethodDef CallerMethod { get; init; }
    }

    public static void Run(Assertions check)
    {
        var fixture = Build();
        var types = fixture.Types;
        var valueMethod = new MethodRef(fixture.ValueMethod, [], []);
        var valueVirtualMethod = new MethodRef(fixture.ValueVirtualMethod, [], []);
        var referenceMethod = new MethodRef(fixture.ReferenceMethod, [], []);
        var valueReceiver = new AddressValue(new LocalValue(new Variable(Storage.Temp(0), 1), fixture.ValueType, 0));
        var referenceReceiver = new LocalValue(new Variable(Storage.Temp(1), 1), fixture.ReferenceType, 64);

        check.Equal(false, Legality.Dispatched(types, valueMethod, valueReceiver), "值类型无约束实例方法不写成 callvirt");
        check.Equal(false, Legality.Dispatched(types, valueVirtualMethod, valueReceiver), "值类型虚方法在地址上直接调用");
        check.Equal(true, Legality.Dispatched(types, referenceMethod, referenceReceiver), "引用类型非虚方法仍写成 callvirt");

        check.True(!BodyBuilder.VirtualCall(valueMethod, valueReceiver, false, false, null)
            && !BodyBuilder.VirtualCall(valueMethod, valueReceiver, true, false, null),
            "无 constrained. 前缀的值类型调用不改写成 callvirt");
        check.True(BodyBuilder.VirtualCall(valueVirtualMethod, valueReceiver, true, false, fixture.ValueType),
            "带 constrained. 的值类型虚调用保持 callvirt");
        check.True(BodyBuilder.VirtualCall(referenceMethod, referenceReceiver, false, true, null),
            "引用类型的吸收判空调用保持 callvirt");
        // 分派与确切入口：同样是经指针的调用，只有前者写成 callvirt。
        CallShape Through(CallKind kind, bool exact) => new(new Call(0, kind, Expr.C(0, 64)) { Resolved = referenceMethod, ExactEntry = exact }, [referenceMethod], null);
        foreach (var kind in new[] { CallKind.Indirect, CallKind.TailIndirect })
        {
            check.True(BodyBuilder.Dispatches(Through(kind, exact: false)), $"经虚表槽解析的 {kind} 调用按接收者分派");
            check.True(!BodyBuilder.Dispatches(Through(kind, exact: true)), $"经 MethodInfo 方法指针的 {kind} 调用直接进入该方法体，不分派");
        }
        check.True(!BodyBuilder.Dispatches(Through(CallKind.Direct, exact: false)), "直接调用解析出目标后仍是直接调用");
        check.True(new[] { CallKind.Tail, CallKind.TailIndirect }.All(k => BodyBuilder.ReturnsAfter(new Call(0, k, Expr.C(0, 64))))
            && !new[] { CallKind.Direct, CallKind.Indirect }.Any(k => BodyBuilder.ReturnsAfter(new Call(0, k, Expr.C(0, 64)))),
            "两种尾调用之后都是返回，普通调用之后继续执行");

        var body = new ManagedBody(new MethodRef(fixture.CallerMethod, [], []), [new(0, [
            new ManagedCall(0, new ManagedInvocation(valueMethod, valueReceiver, [], false), null),
            new ManagedCall(4, new ManagedInvocation(valueVirtualMethod, valueReceiver, [], true) { Constraint = fixture.ValueType }, null),
            new ManagedCall(8, new ManagedInvocation(referenceMethod, referenceReceiver, [], true), null),
            new ManagedReturn(12, null),
        ])]);
        var emitted = new BodyEmitter(new Skeleton(fixture.Model), types).BuildInstance(body).Instructions;
        check.True(emitted.Any(i => i.OpCode == OpCodes.Call && (i.Operand as Mono.Cecil.MethodReference)?.Name == "Step"),
            "无约束的值类型实例方法写出为 call");
        var constrained = emitted.ToList();
        var constrainedAt = constrained.FindIndex(i => i.OpCode == OpCodes.Constrained);
        check.True(constrainedAt >= 0 && constrainedAt + 1 < constrained.Count
            && constrained[constrainedAt + 1].OpCode == OpCodes.Callvirt
            && (constrained[constrainedAt + 1].Operand as Mono.Cecil.MethodReference)?.Name == "Describe",
            "带 constrained. 的值类型虚调用写出为 constrained + callvirt");
        check.True(emitted.Any(i => i.OpCode == OpCodes.Callvirt && (i.Operand as Mono.Cecil.MethodReference)?.Name == "Touch"),
            "引用类型方法写出为 callvirt");
    }

    private static Fixture Build()
    {
        var image = MinimalImage();
        var types = new List<TypeDef>();
        TypeDef AddType(string assembly, string @namespace, string name, bool valueType, TypeAttributes attributes)
        {
            var type = new TypeDef
            {
                Index = types.Count, Assembly = assembly, Namespace = @namespace, Name = name, Token = 0,
                Attributes = attributes, IsValueType = valueType, IsEnum = false,
            };
            types.Add(type);
            return type;
        }
        var corlib = new List<TypeDef>();
        string[] primitives =
        [
            "Void", "Boolean", "Char", "SByte", "Byte", "Int16", "UInt16", "Int32", "UInt32", "Int64", "UInt64",
            "Single", "Double", "IntPtr", "UIntPtr", "TypedReference", "RuntimeTypeHandle", "RuntimeFieldHandle", "RuntimeMethodHandle",
        ];
        foreach (var name in primitives)
            corlib.Add(AddType("mscorlib.dll", "System", name, true, TypeAttributes.Public | TypeAttributes.Sealed));
        corlib.Add(AddType("mscorlib.dll", "System", "Object", false, TypeAttributes.Public));
        corlib.Add(AddType("mscorlib.dll", "System", "String", false, TypeAttributes.Public | TypeAttributes.Sealed));

        var valueOwner = AddType("Tests.dll", "Tests", "ValueCounter", true, TypeAttributes.Public | TypeAttributes.SequentialLayout | TypeAttributes.Sealed);
        var referenceOwner = AddType("Tests.dll", "Tests", "ReferenceCounter", false, TypeAttributes.Public);
        var callerOwner = AddType("Tests.dll", "Tests", "Caller", false, TypeAttributes.Public | TypeAttributes.Sealed);

        var methods = new List<MethodDef>();
        MethodDef AddMethod(TypeDef owner, string name, MethodAttributes attributes)
        {
            var method = new MethodDef
            {
                Index = methods.Count, Owner = owner, Name = name, Token = 0, Attributes = attributes,
                ImplAttributes = 0, Slot = -1, ReturnType = new DefinitionRef(types[0], []),
            };
            methods.Add(method);
            return method;
        }
        var step = AddMethod(valueOwner, "Step", MethodAttributes.Public);
        var describe = AddMethod(valueOwner, "Describe", MethodAttributes.Public | MethodAttributes.Virtual | MethodAttributes.Final | MethodAttributes.NewSlot);
        var touch = AddMethod(referenceOwner, "Touch", MethodAttributes.Public);
        var run = AddMethod(callerOwner, "Run", MethodAttributes.Public | MethodAttributes.Static);
        valueOwner.Methods = [step, describe];
        referenceOwner.Methods = [touch];
        callerOwner.Methods = [run];

        var mscorlib = new AssemblyDef
        {
            Name = "mscorlib.dll", AssemblyName = "mscorlib", Version = new Version(4, 0, 0, 0),
            Culture = "", PublicKey = [], Types = corlib,
        };
        var tests = new AssemblyDef
        {
            Name = "Tests.dll", AssemblyName = "Tests", Version = new Version(1, 0, 0, 0),
            Culture = "", PublicKey = [], Types = [valueOwner, referenceOwner, callerOwner],
        };
        var model = new ProgramModel
        {
            Image = image, MetadataVersion = 31, Assemblies = [mscorlib, tests], Types = types, Methods = methods,
            Fields = [], RuntimeTypes = [], MethodSpecs = [], FieldRefs = [], StringLiterals = [],
            Code = new Dictionary<ulong, IReadOnlyList<CodeOwner>>(),
        };
        var managedTypes = new ManagedTypes(model, new Layouts());
        return new()
        {
            Model = model, Types = managedTypes, ValueType = new DefinitionRef(valueOwner, []),
            ReferenceType = new DefinitionRef(referenceOwner, []), ValueMethod = step, ValueVirtualMethod = describe,
            ReferenceMethod = touch, CallerMethod = run,
        };
    }

    private static ImageDocument MinimalImage()
    {
        var bytes = new byte[120];
        bytes[0] = 0x7f; bytes[1] = (byte)'E'; bytes[2] = (byte)'L'; bytes[3] = (byte)'F';
        bytes[4] = 2; bytes[5] = 1; bytes[6] = 1;
        BinaryPrimitives.WriteUInt16LittleEndian(bytes.AsSpan(16), 3);
        BinaryPrimitives.WriteUInt16LittleEndian(bytes.AsSpan(18), 183);
        BinaryPrimitives.WriteUInt32LittleEndian(bytes.AsSpan(20), 1);
        BinaryPrimitives.WriteUInt64LittleEndian(bytes.AsSpan(32), 64);
        BinaryPrimitives.WriteUInt16LittleEndian(bytes.AsSpan(52), 64);
        BinaryPrimitives.WriteUInt16LittleEndian(bytes.AsSpan(54), 56);
        BinaryPrimitives.WriteUInt16LittleEndian(bytes.AsSpan(56), 1);
        BinaryPrimitives.WriteUInt32LittleEndian(bytes.AsSpan(64), 1);
        BinaryPrimitives.WriteUInt32LittleEndian(bytes.AsSpan(68), 4);
        BinaryPrimitives.WriteUInt64LittleEndian(bytes.AsSpan(96), 120);
        BinaryPrimitives.WriteUInt64LittleEndian(bytes.AsSpan(104), 120);
        return ImageDocument.Parse(bytes);
    }
}
