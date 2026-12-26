using System.Buffers.Binary;
using System.Reflection;
using Cpp2CS.Image;
using Cpp2CS.Model;
using Cpp2CS.Output;

namespace Cpp2CS.Tests;

/// <summary>规则检查共用的最小程序模型：基元类型、位重解释目标、只读字段持有者与调用者。</summary>
internal static class RuleCheckModel
{
    private sealed class Layouts : ITypeLayouts
    {
        public TypeLayout? Of(DefinitionRef type) => null;
        public (int Size, int Alignment) SizeAndAlignment(TypeRef type) => (type is DefinitionRef { Definition.IsValueType: true } ? 8 : 8, 8);
        public (int Size, int Alignment)? TrySizeAndAlignment(TypeRef type) => (8, 8);
    }

    internal sealed class Fixture
    {
        public required ProgramModel Model { get; init; }
        public required ManagedTypes Types { get; init; }
        public required Skeleton Skeleton { get; init; }
        public required TypeRef Target { get; init; }
        public required TypeRef HolderClass { get; init; }
        public required TypeRef HolderStruct { get; init; }
        public required FieldDef ClassReadonlyField { get; init; }
        public required FieldDef StructReadonlyField { get; init; }
        public required MethodDef Read { get; init; }
        public required Dictionary<string, MethodDef> Callers { get; init; }
    }

    internal static Fixture Build(bool includeUnsafe, bool dispatch = false, bool runtimeHelpers = false, MethodAttributes predicate = MethodAttributes.Public, bool hiddenUnsafe = false)
    {
        var image = MinimalImage();
        var types = new List<TypeDef>();
        TypeDef AddType(string assembly, string ns, string name, bool valueType, TypeAttributes attributes)
        {
            var type = new TypeDef
            {
                Index = types.Count, Assembly = assembly, Namespace = ns, Name = name, Token = 0,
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
        var objectType = AddType("mscorlib.dll", "System", "Object", false, TypeAttributes.Public);
        var stringType = AddType("mscorlib.dll", "System", "String", false, TypeAttributes.Public | TypeAttributes.Sealed);
        corlib.Add(objectType); corlib.Add(stringType);
        var bitConverter = AddType("mscorlib.dll", "System", "BitConverter", false, TypeAttributes.Public | TypeAttributes.Abstract | TypeAttributes.Sealed);
        corlib.Add(bitConverter);
        var nre = AddType("mscorlib.dll", "System", "NullReferenceException", false, TypeAttributes.Public);
        corlib.Add(nre);
        var unsafeType = includeUnsafe ? AddType("mscorlib.dll", "System.Runtime.CompilerServices", "Unsafe", false, (hiddenUnsafe ? TypeAttributes.NotPublic : TypeAttributes.Public) | TypeAttributes.Abstract | TypeAttributes.Sealed) : null;
        if (unsafeType is not null) corlib.Add(unsafeType);
        var helpers = runtimeHelpers ? AddType("mscorlib.dll", "System.Runtime.CompilerServices", "RuntimeHelpers", false, TypeAttributes.Public | TypeAttributes.Abstract | TypeAttributes.Sealed) : null;
        if (helpers is not null) corlib.Add(helpers);
        var targetType = AddType("Tests.dll", "Tests", "Target", true, TypeAttributes.Public | TypeAttributes.SequentialLayout | TypeAttributes.Sealed);
        var holderClass = AddType("Tests.dll", "Tests", "HolderClass", false, TypeAttributes.Public);
        var holderStruct = AddType("Tests.dll", "Tests", "HolderStruct", true, TypeAttributes.Public | TypeAttributes.SequentialLayout | TypeAttributes.Sealed);
        var caller = AddType("Tests.dll", "Tests", "Caller", false, TypeAttributes.Public | TypeAttributes.Sealed);
        var methods = new List<MethodDef>();
        var fields = new List<FieldDef>();
        MethodDef AddMethod(TypeDef owner, string name, MethodAttributes attributes, TypeRef returnType, params ParameterDef[] parameters)
        {
            var method = new MethodDef
            {
                Index = methods.Count, Owner = owner, Name = name, Token = 0, Attributes = attributes,
                ImplAttributes = 0, Slot = -1, ReturnType = returnType, Parameters = parameters,
            };
            methods.Add(method);
            return method;
        }
        TypeRef Ref(TypeDef t) => new DefinitionRef(t, []);
        var int32 = Ref(types.First(t => t.Name == "Int32"));
        var doubleType = Ref(types.First(t => t.Name == "Double"));
        var int64 = Ref(types.First(t => t.Name == "Int64"));
        var objectRef = Ref(objectType);
        DefinitionRef targetRef = new(targetType, []);
        var read = AddMethod(targetType, "Read", MethodAttributes.Public, int32);
        read.Parameters = [new ParameterDef("this", new ByRefRef(targetRef), 0, null, false)];
        targetType.Methods = [read];
        var nreCtor = AddMethod(nre, ".ctor", MethodAttributes.Public | MethodAttributes.HideBySig | MethodAttributes.SpecialName | MethodAttributes.RTSpecialName,
            new PrimitiveRef("void"));
        nre.Methods = [nreCtor];
        void AddBitConverter(string name, TypeRef from, TypeRef to)
        {
            var method = AddMethod(bitConverter, name, MethodAttributes.Public | MethodAttributes.Static, to,
                new ParameterDef("value", from, 0, null, false));
            bitConverter.Methods = [.. bitConverter.Methods, method];
        }
        AddBitConverter("DoubleToInt64Bits", doubleType, int64);
        AddBitConverter("Int64BitsToDouble", int64, doubleType);
        AddBitConverter("SingleToInt32Bits", Ref(types.First(t => t.Name == "Single")), int32);
        AddBitConverter("Int32BitsToSingle", int32, Ref(types.First(t => t.Name == "Single")));
        if (unsafeType is not null)
        {
            var from = new GenericParameterDef { Name = "TFrom", Position = 0, Attributes = 0 };
            var to = new GenericParameterDef { Name = "TTo", Position = 1, Attributes = 0 };
            var asMethod = AddMethod(unsafeType, "As", MethodAttributes.Public | MethodAttributes.Static, new ByRefRef(new GenericParameterRef("TTo", true, 1) { Parameter = to }),
                new ParameterDef("source", new ByRefRef(new GenericParameterRef("TFrom", true, 0) { Parameter = from }), 0, null, false));
            asMethod.GenericParameters = [from, to];
            unsafeType.Methods = [asMethod];
        }
        if (helpers is not null)
        {
            var condition = AddMethod(helpers, "IsReferenceOrContainsReferences", predicate | MethodAttributes.Static, Ref(types.First(t => t.Name == "Boolean")));
            condition.GenericParameters = [new() { Name = "T", Position = 0, Attributes = 0 }];
            helpers.Methods = [condition];
        }
        FieldDef AddField(TypeDef owner, string name, TypeRef type, int offset, FieldAttributes attributes)
        {
            var field = new FieldDef
            {
                Index = fields.Count, Owner = owner, Name = name, Type = type, Attributes = attributes, Offset = offset,
            };
            fields.Add(field);
            return field;
        }
        var classField = AddField(holderClass, "Value", targetRef, 0x10, FieldAttributes.Private | FieldAttributes.InitOnly);
        var structField = AddField(holderStruct, "Value", targetRef, 0, FieldAttributes.Private | FieldAttributes.InitOnly);
        holderClass.Fields = [classField];
        holderStruct.Fields = [structField];
        var convert = AddMethod(caller, "Convert", MethodAttributes.Public | MethodAttributes.Static, int64, new ParameterDef("value", doubleType, 0, null, false));
        var store = AddMethod(caller, "Store", MethodAttributes.Public | MethodAttributes.Static, new PrimitiveRef("void"),
            new ParameterDef("array", new ArrayRef(objectRef, 1), 0, null, false),
            new ParameterDef("index", int32, 0, null, false),
            new ParameterDef("value", objectRef, 0, null, false));
        var callRead = AddMethod(caller, "CallRead", MethodAttributes.Public | MethodAttributes.Static, new PrimitiveRef("void"),
            new ParameterDef("holder", objectRef, 0, null, false));
        caller.Methods = [convert, store, callRead];
        if (dispatch)
        {
            void Override(TypeDef owner, TypeDef? parent)
            {
                if (parent is not null) owner.BaseType = Ref(parent);
                var implementation = new MethodDef
                {
                    Index = methods.Count, Owner = owner, Name = "Virtual", Token = 0,
                    Attributes = MethodAttributes.Public | MethodAttributes.Virtual, ImplAttributes = 0, Slot = 0,
                };
                methods.Add(implementation);
                owner.Methods = [.. owner.Methods, implementation];
                owner.VTable = [new(implementation, [], [])];
            }
            Override(objectType, null);
            Override(holderClass, objectType);
            Override(caller, holderClass);
            Override(((DefinitionRef)int32).Definition, objectType);
            foreach (var owner in new[] { holderClass, caller })
                owner.Methods = [.. owner.Methods, AddMethod(owner, ".ctor", MethodAttributes.Public | MethodAttributes.SpecialName
                    | MethodAttributes.RTSpecialName, new PrimitiveRef("void"))];
        }
        var mscorlib = new AssemblyDef { Name = "mscorlib.dll", AssemblyName = "mscorlib", Version = new Version(4, 0, 0, 0), Culture = "", PublicKey = [], Types = corlib };
        var tests = new AssemblyDef { Name = "Tests.dll", AssemblyName = "Tests", Version = new Version(1, 0, 0, 0), Culture = "", PublicKey = [], Types = [targetType, holderClass, holderStruct, caller] };
        var model = new ProgramModel
        {
            Image = image, MetadataVersion = 31, Assemblies = [mscorlib, tests], Types = types, Methods = methods,
            Fields = fields, RuntimeTypes = [], MethodSpecs = [], FieldRefs = [], StringLiterals = [],
            Code = new Dictionary<ulong, IReadOnlyList<CodeOwner>>(),
        };
        var managed = new ManagedTypes(model, new Layouts());
        return new Fixture
        {
            Model = model, Types = managed, Skeleton = new Skeleton(model), Target = targetRef,
            HolderClass = Ref(holderClass), HolderStruct = Ref(holderStruct), ClassReadonlyField = classField, StructReadonlyField = structField,
            Read = read, Callers = new Dictionary<string, MethodDef> { ["Convert"] = convert, ["Store"] = store, ["CallRead"] = callRead },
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
