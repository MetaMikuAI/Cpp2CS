using System.Buffers.Binary;
using System.Reflection;
using Cpp2CS.Image;
using Cpp2CS.Ir;
using Cpp2CS.Output;
using Cpp2CS.Pipeline;
using Mono.Cecil.Cil;

namespace Cpp2CS.Tests;

/// <summary>结构体首字段取址与只读地址副本的正反例。</summary>
internal static class AddressEmissionChecks
{
    private sealed class Layouts : ITypeLayouts
    {
        private readonly Dictionary<TypeDef, TypeLayout> layouts = [];
        private readonly Dictionary<TypeDef, int> primitives = [];

        public void Primitive(TypeDef type, int size) => primitives[type] = size;

        public void Struct(TypeDef type, TypeRef self, params (FieldDef Field, TypeRef Type, int Size, int Offset)[] fields)
        {
            var slots = fields.OrderBy(f => f.Offset).Select(f => new FieldSlot(f.Field, f.Type, TypeLayout.ObjectHeaderSize + f.Offset)).ToArray();
            var size = fields.Length == 0 ? 1 : fields.Max(f => f.Offset + f.Size);
            var alignment = size >= 8 ? 8 : size >= 4 ? 4 : size >= 2 ? 2 : 1;
            layouts[type] = new TypeLayout
            {
                Type = (DefinitionRef)self,
                InstanceSize = TypeLayout.ObjectHeaderSize + size,
                ActualSize = TypeLayout.ObjectHeaderSize + size,
                MinimumAlignment = alignment,
                HasReferences = false,
                Fields = slots,
                Statics = [],
                StaticSize = 0,
                ThreadStatics = [],
                FromMetadata = true,
            };
        }

        public TypeLayout? Of(DefinitionRef type) =>
            type.Arguments.Count == 0 && layouts.TryGetValue(type.Definition, out var layout) && layout.Type.Equals(type) ? layout : null;

        public (int Size, int Alignment) SizeAndAlignment(TypeRef type) =>
            TrySizeAndAlignment(type) ?? throw new InvalidDataException($"测试类型 {type} 没有布局");

        public (int Size, int Alignment)? TrySizeAndAlignment(TypeRef type) => type switch
        {
            DefinitionRef d when d.Arguments.Count == 0 && primitives.TryGetValue(d.Definition, out var size) => (size, Math.Min(size, 8)),
            DefinitionRef d when d.Arguments.Count == 0 && layouts.TryGetValue(d.Definition, out var layout) =>
                (layout.InstanceSize - TypeLayout.ObjectHeaderSize, layout.MinimumAlignment),
            DefinitionRef d when d.Arguments.Count == 0 && !d.Definition.IsValueType => (8, 8),
            _ => null,
        };
    }

    private sealed class Fixture
    {
        public required Skeleton Skeleton { get; init; }
        public required ManagedTypes Types { get; init; }
        public required MethodDef ReadMethod { get; init; }
        public required MethodDef ConsumeMethod { get; init; }
        public required DefinitionRef Target { get; init; }
        public required DefinitionRef Outer { get; init; }
        public required DefinitionRef MultiOuter { get; init; }
        public required DefinitionRef Holder { get; init; }
        public required DefinitionRef HolderNested { get; init; }
        public required DefinitionRef OffsetOuter { get; init; }
        public required DefinitionRef PrivateOuter { get; init; }
        public required DefinitionRef PathOuter { get; init; }
        public required DefinitionRef Union { get; init; }
        public required FieldDef HolderLeaf { get; init; }
        public required FieldDef HolderNestedField { get; init; }
        public required FieldDef HolderNestedLeaf { get; init; }
        public required FieldDef HolderPointer { get; init; }
        public required FieldDef HolderOwned { get; init; }
        public required DefinitionRef Owned { get; init; }
        public required FieldDef OwnedLeaf { get; init; }
        public required FieldDef TargetValueField { get; init; }
        public required Dictionary<string, MethodDef> Callers { get; init; }
    }

    public static void Run(Assertions check)
    {
        var fixture = Build();
        var emitter = new BodyEmitter(fixture.Skeleton, fixture.Types);
        var positive = new List<MethodDef>();

        List<Instruction> Positive(string name, ManagedBody body)
        {
            var emitted = emitter.BuildInstance(body);
            var method = fixture.Skeleton.Method(body.Method.Method);
            var stack = CilStackTypes.Check(method, emitted);
            check.True(stack is null, $"{name} 通过求值栈类型检查" + (stack is null ? "" : $"：{stack}"));
            var instructions = emitted.Instructions.ToList();
            method.Body = emitted;
            positive.Add(body.Method.Method);
            return instructions;
        }

        var single = fixture.Callers["SinglePath"];
        var singleInstructions = Positive("单层偏移 0 首字段",
            Body(single, Call(0, fixture.ReadMethod, new ArgumentValue(0, new ByRefRef(fixture.Outer), 64)), new ManagedReturn(4, null)));
        check.Equal(1, singleInstructions.Count(i => i.OpCode == OpCodes.Ldflda), "单层偏移 0 首字段只补一条 ldflda");
        check.True(singleInstructions.First(i => i.OpCode == OpCodes.Ldflda).Operand is Mono.Cecil.FieldReference field
            && field.FieldType.FullName == fixture.Target.ToString(), "单层 ldflda 指向目标字段类型");

        var multi = fixture.Callers["MultiPath"];
        var multiInstructions = Positive("多层偏移 0 首字段",
            Body(multi, Call(0, fixture.ReadMethod, new ArgumentValue(0, new ByRefRef(fixture.MultiOuter), 64)), new ManagedReturn(4, null)));
        check.Equal(2, multiInstructions.Count(i => i.OpCode == OpCodes.Ldflda), "多层偏移 0 首字段补两级 ldflda");

        // 核心库自己的方法里用多维数组：运行时提供的方法的签名不能到别的程序集里找 void 与 int。
        var int32 = fixture.Types.Int32;
        var grid = new ArrayRef(int32, 2);
        var made = new NewMultiArrayValue(grid, [new ConstantValue(2, int32, 32), new ConstantValue(3, int32, 32)]);
        var gridBody = emitter.BuildInstance(Body(fixture.Callers["CorlibGrid"],
            new ManagedStore(0, new MultiArrayElementValue(made, [new ConstantValue(1, int32, 32), new ConstantValue(2, int32, 32)], int32, 32), new ConstantValue(7, int32, 32)), new ManagedReturn(4, null)));
        check.True(gridBody.Instructions.Select(i => i.Operand).OfType<Mono.Cecil.MethodReference>().Select(m => $"{m.Name}:{m.ReturnType.FullName}:{m.Parameters.Count}").SequenceEqual([".ctor:System.Void:2", "Set:System.Void:3"]),
            "多维数组的构造与写入引用核心库自己的 void 与 int");

        var readonlyRun = fixture.Callers["ReadonlyReceiver"];
        var holderField = new FieldRef(fixture.HolderLeaf, fixture.Holder);
        var readonlyReceiver = new AddressValue(new FieldValue(
            new ArgumentValue(0, new ByRefRef(fixture.Holder), 64), holderField, fixture.Target, 0));
        var readonlyInstructions = Positive("只读字段接收者",
            Body(readonlyRun, Call(0, fixture.ReadMethod, readonlyReceiver), new ManagedReturn(4, null)));
        check.True(readonlyInstructions.Any(i => i.OpCode == OpCodes.Ldfld)
            && !readonlyInstructions.Any(i => i.OpCode == OpCodes.Ldflda)
            && readonlyInstructions.Any(i => i.OpCode == OpCodes.Ldloca), "只读字段接收者按字段读取加局部地址写出");

        var nestedRun = fixture.Callers["NestedReadonlyReceiver"];
        var holderNestedFieldRef = new FieldRef(fixture.HolderNestedField, fixture.Holder);
        var holderNestedLeafRef = new FieldRef(fixture.HolderNestedLeaf, fixture.HolderNested);
        var nestedReadonlyReceiver = new AddressValue(new FieldValue(new FieldValue(
            new ArgumentValue(0, new ByRefRef(fixture.Holder), 64), holderNestedFieldRef, fixture.HolderNested, 0),
            holderNestedLeafRef, fixture.Target, 0));
        var nestedReadonlyInstructions = Positive("嵌套只读字段接收者",
            Body(nestedRun, Call(0, fixture.ReadMethod, nestedReadonlyReceiver), new ManagedReturn(4, null)));
        check.True(nestedReadonlyInstructions.Count(i => i.OpCode == OpCodes.Ldfld) >= 2
            && nestedReadonlyInstructions.Any(i => i.OpCode == OpCodes.Ldloca)
            && nestedReadonlyInstructions.All(i => i.OpCode != OpCodes.Ldflda && i.OpCode != OpCodes.Unbox),
            "嵌套只读字段链按字段读取加局部地址写出");

        var pathRun = fixture.Callers["PathThroughReadonly"];
        var pathInstructions = Positive("途经只读字段的路径",
            Body(pathRun, Call(0, fixture.ReadMethod, new ArgumentValue(0, new ByRefRef(fixture.PathOuter), 64)),
                new ManagedReturn(4, null)));
        check.True(pathInstructions.Count(i => i.OpCode == OpCodes.Ldfld) >= 2
            && pathInstructions.Any(i => i.OpCode == OpCodes.Ldloca)
            && pathInstructions.All(i => i.OpCode != OpCodes.Ldflda), "途经只读字段的偏移 0 路径复制目标叶子");

        var unboxRun = fixture.Callers["UnboxReceiver"];
        var unboxReceiver = new UnboxAddressValue(new ArgumentValue(0, fixture.Types.Object, 64), fixture.Target);
        var unboxInstructions = Positive("拆箱地址接收者",
            Body(unboxRun, Call(0, fixture.ReadMethod, unboxReceiver), new ManagedReturn(4, null)));
        check.True(unboxInstructions.Any(i => i.OpCode == OpCodes.Unbox_Any)
            && !unboxInstructions.Any(i => i.OpCode == OpCodes.Unbox)
            && unboxInstructions.Any(i => i.OpCode == OpCodes.Ldloca), "拆箱地址接收者写成 unbox.any 与局部地址");

        var unboxLocalRun = fixture.Callers["UnboxLocal"];
        var unboxLocal = new LocalValue(new Variable(Storage.Temp(0), 1), new ByRefRef(fixture.Target), 64);
        var unboxLocalInstructions = Positive("拆箱地址局部",
            Body(unboxLocalRun,
                new ManagedAssignment(0, unboxLocal, unboxReceiver),
                Call(4, fixture.ReadMethod, unboxLocal),
                new ManagedReturn(8, null)));
        check.Equal(1, unboxLocalInstructions.Count(i => i.OpCode == OpCodes.Unbox_Any), "拆箱地址存入引用局部前先转成值副本");

        List<Instruction> Emit(ManagedBody body) => emitter.BuildInstance(body).Instructions.ToList();

        var intToUInt = fixture.Callers["IntToUInt"];
        var intInstructions = Emit(Body(intToUInt, Call(0, fixture.ConsumeMethod, null,
            new ArgumentValue(0, new ByRefRef(fixture.Types.Int32), 64)), new ManagedReturn(4, null)));
        check.True(intInstructions.All(i => i.OpCode != OpCodes.Ldflda), "偏移 0 无匹配字段的地址不补 ldflda");

        var offsetRun = fixture.Callers["NonZeroOffset"];
        var offsetInstructions = Emit(Body(offsetRun, Call(0, fixture.ReadMethod,
            new ArgumentValue(0, new ByRefRef(fixture.OffsetOuter), 64)), new ManagedReturn(4, null)));
        check.True(offsetInstructions.All(i => i.OpCode != OpCodes.Ldflda), "非零偏移字段不补 ldflda");

        var privateRun = fixture.Callers["PrivateField"];
        var privateInstructions = Emit(Body(privateRun, Call(0, fixture.ReadMethod,
            new ArgumentValue(0, new ByRefRef(fixture.PrivateOuter), 64)), new ManagedReturn(4, null)));
        check.True(privateInstructions.All(i => i.OpCode != OpCodes.Ldflda), "不可访问字段不补 ldflda");

        var unionRun = fixture.Callers["AmbiguousUnion"];
        var unionInstructions = Emit(Body(unionRun, Call(0, fixture.ReadMethod,
            new ArgumentValue(0, new ByRefRef(fixture.Union), 64)), new ManagedReturn(4, null)));
        check.True(unionInstructions.All(i => i.OpCode != OpCodes.Ldflda), "偏移 0 歧义联合体不补 ldflda");

        var checkedReadonly = new BodyValidation(fixture.Types, EmissionPolicy.Checked,
            new MethodRef(fixture.Callers["ReadonlyReceiver"], [], []))
            .Check(Body(fixture.Callers["ReadonlyReceiver"],
                Call(0, fixture.ReadMethod, readonlyReceiver), new ManagedReturn(4, null)), true);
        check.True(checkedReadonly is null, "严格写出检查不拦截只读字段的防御性副本读取");

        var storeRun = fixture.Callers["StoreReadonly"];
        var storeAddress = new AddressValue(new FieldValue(new ArgumentValue(0, new ByRefRef(fixture.Holder), 64),
            holderField, fixture.Target, 0));
        var storeInstructions = Emit(Body(storeRun,
            new ManagedStore(0, new IndirectValue(storeAddress, fixture.Target, 0), new ArgumentValue(1, fixture.Target, 0)),
            new ManagedReturn(4, null)));
        check.True(storeInstructions.Any(i => i.OpCode == OpCodes.Ldflda) && storeInstructions.Any(i => i.OpCode == OpCodes.Stobj)
            && storeInstructions.All(i => i.OpCode != OpCodes.Ldloca), "stobj 写入只读字段地址时不复制");
        var checkedStore = new BodyValidation(fixture.Types, EmissionPolicy.Checked,
            new MethodRef(storeRun, [], []))
            .Check(Body(storeRun,
                new ManagedStore(0, new IndirectValue(storeAddress, fixture.Target, 0), new ArgumentValue(1, fixture.Target, 0)),
                new ManagedReturn(4, null)), true);
        check.True(checkedStore?.Kind == EmissionProblemKind.ReadonlyInstanceField, "严格写出检查仍拒绝写入只读字段地址");

        var fieldStoreRun = fixture.Callers["StoreFieldReadonly"];
        var nestedField = new FieldRef(fixture.HolderNestedField, fixture.Holder);
        var innerField = new FieldRef(fixture.HolderNestedLeaf, fixture.HolderNested);
        var innerTarget = new FieldValue(new AddressValue(new FieldValue(
            new ArgumentValue(0, new ByRefRef(fixture.Holder), 64), nestedField, fixture.HolderNested, 0)),
            innerField, fixture.Target, 0);
        var fieldStoreInstructions = Emit(Body(fieldStoreRun,
            new ManagedStore(0, innerTarget, new ArgumentValue(1, fixture.Target, 0)),
            new ManagedReturn(4, null)));
        check.True(fieldStoreInstructions.Any(i => i.OpCode == OpCodes.Ldflda) && fieldStoreInstructions.Any(i => i.OpCode == OpCodes.Stfld)
            && fieldStoreInstructions.All(i => i.OpCode != OpCodes.Ldloca), "stfld 写入只读字段地址时不复制");

        // 只读字段里装着引用或指针：只读的是字段，所指的内存可以写，也要把原来的地址交出去。
        var pointerRun = fixture.Callers["ReadonlyPointer"];
        foreach (TypeRef held in new TypeRef[] { new PointerRef(fixture.Target), new ByRefRef(fixture.Target) })
        {
            var pointed = new IndirectValue(new FieldValue(new ArgumentValue(0, new ByRefRef(fixture.Holder), 64), new FieldRef(fixture.HolderPointer, fixture.Holder), held, 64), fixture.Target, 0);
            var passed = Emit(Body(pointerRun, Call(0, fixture.ReadMethod, new AddressValue(pointed)), new ManagedReturn(4, null)));
            check.True(passed.Any(i => i.OpCode == OpCodes.Ldfld) && passed.All(i => i.OpCode != OpCodes.Ldloca && i.OpCode != OpCodes.Ldobj), $"只读字段里的 {held} 所指的内存直接交出地址，不复制");
            var written = Body(pointerRun, new ManagedStore(0, pointed, new ArgumentValue(1, fixture.Target, 0)), new ManagedReturn(4, null));
            check.True(new BodyValidation(fixture.Types, EmissionPolicy.Checked, new MethodRef(pointerRun, [], [])).Check(written, true)?.Kind != EmissionProblemKind.ReadonlyInstanceField, $"经只读字段里的 {held} 写入时，写的不是这个字段");
        }
        // 只读字段里装着对象：对象自己的字段不是只读的。
        var ownedCount = new AddressValue(new FieldValue(new FieldValue(new ArgumentValue(0, new ByRefRef(fixture.Holder), 64), new FieldRef(fixture.HolderOwned, fixture.Holder), fixture.Owned, 64),
            new FieldRef(fixture.OwnedLeaf, fixture.Owned), fixture.Target, 0));
        var owned = Emit(Body(pointerRun, Call(0, fixture.ReadMethod, ownedCount), new ManagedReturn(4, null)));
        check.True(owned.Any(i => i.OpCode == OpCodes.Ldflda) && owned.All(i => i.OpCode != OpCodes.Ldloca), "只读字段里的对象，它的字段直接取地址，不复制");

        var directory = Path.Combine(Path.GetTempPath(), "cpp2cs-address-" + Guid.NewGuid().ToString("N"));
        try
        {
            fixture.Skeleton.Write(directory);
            var images = Directory.GetFiles(directory, "*.dll").ToDictionary(f => Path.GetFileNameWithoutExtension(f)!, f => Path.GetFileName(f)!);
            var tokens = positive.Select(m => new PublishedCilVerifier.MethodToken(
                Skeleton.ImageFileName(m.Owner.Assembly), checked((int)fixture.Skeleton.Method(m).MetadataToken.ToUInt32()))).ToArray();
            var failures = PublishedCilVerifier.Check(directory, images, tokens);
            foreach (var (token, failure) in failures)
                check.True(false, $"正例 ILVerify 不合法 {token.Module} 0x{token.Token:x}：{failure.Detail}");
            check.Equal(0, failures.Count, "地址补路径与防御性副本正例全部通过 ILVerify");
        }
        finally
        {
            if (Directory.Exists(directory)) Directory.Delete(directory, recursive: true);
        }
    }

    private static ManagedCall Call(ulong address, MethodDef callee, ManagedValue? receiver, params ManagedValue[] arguments) =>
        new(address, new ManagedInvocation(new MethodRef(callee, [], []), receiver, arguments, false), null);

    private static ManagedBody Body(MethodDef method, params ManagedStatement[] statements) =>
        new(new MethodRef(method, [], []), [new ManagedBlock(0, statements)]);

    private static Fixture Build()
    {
        var image = MinimalImage();
        var types = new List<TypeDef>();
        var fields = new List<FieldDef>();
        var methods = new List<MethodDef>();
        var layouts = new Layouts();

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
        static TypeRef Ref(TypeDef type) => new DefinitionRef(type, []);

        var corlib = new List<TypeDef>();
        var primitives = new Dictionary<string, (TypeDef Type, int Size)>();
        var allPrimitives = new Dictionary<string, TypeDef>();
        string[] primitiveNames =
        [
            "Void", "Boolean", "Char", "SByte", "Byte", "Int16", "UInt16", "Int32", "UInt32", "Int64", "UInt64",
            "Single", "Double", "IntPtr", "UIntPtr", "TypedReference", "RuntimeTypeHandle", "RuntimeFieldHandle", "RuntimeMethodHandle",
        ];
        var sizes = new Dictionary<string, int>
        {
            ["Boolean"] = 1, ["Char"] = 2, ["SByte"] = 1, ["Byte"] = 1, ["Int16"] = 2, ["UInt16"] = 2,
            ["Int32"] = 4, ["UInt32"] = 4, ["Int64"] = 8, ["UInt64"] = 8, ["Single"] = 4, ["Double"] = 8,
            ["IntPtr"] = 8, ["UIntPtr"] = 8, ["RuntimeTypeHandle"] = 8, ["RuntimeFieldHandle"] = 8, ["RuntimeMethodHandle"] = 8,
            ["TypedReference"] = 0, ["Void"] = 0,
        };
        foreach (var name in primitiveNames)
        {
            var type = AddType("mscorlib.dll", "System", name, true, TypeAttributes.Public | TypeAttributes.Sealed);
            corlib.Add(type);
            allPrimitives[name] = type;
            if (sizes[name] > 0)
            {
                primitives[name] = (type, sizes[name]);
                layouts.Primitive(type, sizes[name]);
            }
        }
        var valueType = AddType("mscorlib.dll", "System", "ValueType", false, TypeAttributes.Public | TypeAttributes.Abstract);
        corlib.Add(valueType);
        var objectType = AddType("mscorlib.dll", "System", "Object", false, TypeAttributes.Public);
        corlib.Add(objectType);
        var stringType = AddType("mscorlib.dll", "System", "String", false, TypeAttributes.Public | TypeAttributes.Sealed);
        corlib.Add(stringType);
        valueType.BaseType = Ref(objectType);
        stringType.BaseType = Ref(objectType);
        foreach (var name in primitiveNames) allPrimitives[name].BaseType = Ref(valueType);

        var target = AddType("Tests.dll", "Tests", "Target", true, TypeAttributes.Public | TypeAttributes.Sealed | TypeAttributes.SequentialLayout);
        var outer = AddType("Tests.dll", "Tests", "Outer", true, TypeAttributes.Public | TypeAttributes.Sealed | TypeAttributes.SequentialLayout);
        var mid = AddType("Tests.dll", "Tests", "Mid", true, TypeAttributes.Public | TypeAttributes.Sealed | TypeAttributes.SequentialLayout);
        var multiOuter = AddType("Tests.dll", "Tests", "MultiOuter", true, TypeAttributes.Public | TypeAttributes.Sealed | TypeAttributes.SequentialLayout);
        var holder = AddType("Tests.dll", "Tests", "Holder", true, TypeAttributes.Public | TypeAttributes.Sealed | TypeAttributes.SequentialLayout);
        var holderNested = AddType("Tests.dll", "Tests", "HolderNested", true, TypeAttributes.Public | TypeAttributes.Sealed | TypeAttributes.SequentialLayout);
        var offsetOuter = AddType("Tests.dll", "Tests", "OffsetOuter", true, TypeAttributes.Public | TypeAttributes.Sealed | TypeAttributes.SequentialLayout);
        var privateOuter = AddType("Tests.dll", "Tests", "PrivateOuter", true, TypeAttributes.Public | TypeAttributes.Sealed | TypeAttributes.SequentialLayout);
        var pathOuter = AddType("Tests.dll", "Tests", "PathOuter", true, TypeAttributes.Public | TypeAttributes.Sealed | TypeAttributes.SequentialLayout);
        var union = AddType("Tests.dll", "Tests", "Union", true, TypeAttributes.Public | TypeAttributes.Sealed | TypeAttributes.ExplicitLayout);
        var caller = AddType("Tests.dll", "Tests", "Caller", false, TypeAttributes.Public | TypeAttributes.Sealed);
        foreach (var type in new[] { target, outer, mid, multiOuter, holder, holderNested, offsetOuter, privateOuter, pathOuter, union }) type.BaseType = Ref(valueType);
        caller.BaseType = Ref(objectType);
        var owned = AddType("Tests.dll", "Tests", "Owned", false, TypeAttributes.Public | TypeAttributes.Sealed);
        owned.BaseType = Ref(objectType);
        var testsTypes = new List<TypeDef> { target, outer, mid, multiOuter, holder, holderNested, offsetOuter, privateOuter, pathOuter, union, caller, owned };

        FieldDef AddField(TypeDef owner, string name, TypeRef type, int offset, FieldAttributes attributes)
        {
            var field = new FieldDef
            {
                Index = fields.Count, Owner = owner, Name = name, Type = type, Attributes = attributes, Offset = offset,
            };
            fields.Add(field);
            owner.Fields = [.. owner.Fields, field];
            return field;
        }
        var targetValue = AddField(target, "Value", Ref(primitives["Int32"].Type), 0, FieldAttributes.Public);
        var outerLeaf = AddField(outer, "Leaf", Ref(target), 0, FieldAttributes.Public);
        var midLeaf = AddField(mid, "Leaf", Ref(target), 0, FieldAttributes.Public);
        var multiFirst = AddField(multiOuter, "First", Ref(mid), 0, FieldAttributes.Public);
        var holderLeaf = AddField(holder, "Leaf", Ref(target), 0, FieldAttributes.Public | FieldAttributes.InitOnly);
        var holderNestedField = AddField(holder, "R", Ref(holderNested), 0, FieldAttributes.Public | FieldAttributes.InitOnly);
        var holderNestedLeaf = AddField(holderNested, "Leaf", Ref(target), 0, FieldAttributes.Public);
        var holderPointer = AddField(holder, "Pointer", new PointerRef(Ref(target)), 8, FieldAttributes.Public | FieldAttributes.InitOnly);
        var holderOwned = AddField(holder, "Owned", Ref(owned), 16, FieldAttributes.Public | FieldAttributes.InitOnly);
        var ownedLeaf = AddField(owned, "Leaf", Ref(target), 0, FieldAttributes.Public);
        var offsetPad = AddField(offsetOuter, "Pad", Ref(primitives["Int32"].Type), 0, FieldAttributes.Public);
        var offsetLeaf = AddField(offsetOuter, "Leaf", Ref(target), 4, FieldAttributes.Public);
        var privateLeaf = AddField(privateOuter, "Leaf", Ref(target), 0, FieldAttributes.Private);
        var pathOuterR = AddField(pathOuter, "R", Ref(holderNested), 0, FieldAttributes.Public | FieldAttributes.InitOnly);
        var unionLeft = AddField(union, "Left", Ref(target), 0, FieldAttributes.Public);
        var unionRight = AddField(union, "Right", Ref(target), 0, FieldAttributes.Public);

        MethodDef AddMethod(TypeDef owner, string name, MethodAttributes attributes, TypeRef returnType, params TypeRef[] parameters)
        {
            var method = new MethodDef
            {
                Index = methods.Count, Owner = owner, Name = name, Token = 0, Attributes = attributes,
                ImplAttributes = 0, Slot = -1, ReturnType = returnType,
                Parameters = parameters.Select((p, i) => new ParameterDef($"p{i}", p, 0, null, false)).ToArray(),
            };
            methods.Add(method);
            owner.Methods = [.. owner.Methods, method];
            return method;
        }
        var read = AddMethod(target, "Read", MethodAttributes.Public, Ref(primitives["Int32"].Type));
        var consume = AddMethod(caller, "Consume", MethodAttributes.Public | MethodAttributes.Static,
            Ref(allPrimitives["Void"]), new ByRefRef(Ref(primitives["UInt32"].Type)));
        var names = new (string Name, TypeRef[] Parameters)[]
        {
            ("SinglePath", [new ByRefRef(Ref(outer))]),
            ("MultiPath", [new ByRefRef(Ref(multiOuter))]),
            ("ReadonlyReceiver", [new ByRefRef(Ref(holder))]),
            ("NestedReadonlyReceiver", [new ByRefRef(Ref(holder))]),
            ("PathThroughReadonly", [new ByRefRef(Ref(pathOuter))]),
            ("UnboxReceiver", [Ref(objectType)]),
            ("UnboxLocal", [Ref(objectType)]),
            ("IntToUInt", [new ByRefRef(Ref(primitives["Int32"].Type))]),
            ("NonZeroOffset", [new ByRefRef(Ref(offsetOuter))]),
            ("PrivateField", [new ByRefRef(Ref(privateOuter))]),
            ("AmbiguousUnion", [new ByRefRef(Ref(union))]),
            ("StoreReadonly", [new ByRefRef(Ref(holder)), Ref(target)]),
            ("StoreFieldReadonly", [new ByRefRef(Ref(holder)), Ref(target)]),
            ("ReadonlyPointer", [new ByRefRef(Ref(holder)), Ref(target)]),
        };
        var callers = names.ToDictionary(n => n.Name, n => AddMethod(caller, n.Name,
            MethodAttributes.Public | MethodAttributes.Static, Ref(allPrimitives["Void"]), n.Parameters));
        callers["CorlibGrid"] = AddMethod(objectType, "Grid", MethodAttributes.Public | MethodAttributes.Static, Ref(allPrimitives["Void"]));

        layouts.Struct(target, Ref(target), (targetValue, Ref(primitives["Int32"].Type), 4, 0));
        layouts.Struct(outer, Ref(outer), (outerLeaf, Ref(target), 4, 0));
        layouts.Struct(mid, Ref(mid), (midLeaf, Ref(target), 4, 0));
        layouts.Struct(multiOuter, Ref(multiOuter), (multiFirst, Ref(mid), 4, 0));
        layouts.Struct(holder, Ref(holder), (holderLeaf, Ref(target), 4, 0), (holderNestedField, Ref(holderNested), 4, 0),
            (holderPointer, new PointerRef(Ref(target)), 8, 8), (holderOwned, Ref(owned), 8, 16));
        layouts.Struct(holderNested, Ref(holderNested), (holderNestedLeaf, Ref(target), 4, 0));
        layouts.Struct(offsetOuter, Ref(offsetOuter), (offsetPad, Ref(primitives["Int32"].Type), 4, 0), (offsetLeaf, Ref(target), 4, 4));
        layouts.Struct(privateOuter, Ref(privateOuter), (privateLeaf, Ref(target), 4, 0));
        layouts.Struct(pathOuter, Ref(pathOuter), (pathOuterR, Ref(holderNested), 4, 0));
        layouts.Struct(union, Ref(union), (unionLeft, Ref(target), 4, 0), (unionRight, Ref(target), 4, 0));

        var mscorlib = new AssemblyDef
        {
            Name = "mscorlib.dll", AssemblyName = "mscorlib", Version = new Version(4, 0, 0, 0),
            Culture = "", PublicKey = [], Types = corlib,
        };
        var tests = new AssemblyDef
        {
            Name = "Tests.dll", AssemblyName = "Tests", Version = new Version(1, 0, 0, 0),
            Culture = "", PublicKey = [], Types = testsTypes,
        };
        var model = new ProgramModel
        {
            Image = image, MetadataVersion = 31, Assemblies = [mscorlib, tests], Types = types, Methods = methods,
            Fields = fields, RuntimeTypes = [], MethodSpecs = [], FieldRefs = [], StringLiterals = [],
            Code = new Dictionary<ulong, IReadOnlyList<CodeOwner>>(),
        };
        var managedTypes = new ManagedTypes(model, layouts);
        return new Fixture
        {
            Skeleton = new Skeleton(model), Types = managedTypes, ReadMethod = read, ConsumeMethod = consume,
            Target = new DefinitionRef(target, []), Outer = new DefinitionRef(outer, []), MultiOuter = new DefinitionRef(multiOuter, []),
            Holder = new DefinitionRef(holder, []), HolderNested = new DefinitionRef(holderNested, []),
            OffsetOuter = new DefinitionRef(offsetOuter, []), PrivateOuter = new DefinitionRef(privateOuter, []),
            PathOuter = new DefinitionRef(pathOuter, []),
            Union = new DefinitionRef(union, []), HolderLeaf = holderLeaf, HolderNestedField = holderNestedField,
            HolderNestedLeaf = holderNestedLeaf, TargetValueField = targetValue, Callers = callers,
            HolderPointer = holderPointer, HolderOwned = holderOwned, Owned = new DefinitionRef(owned, []), OwnedLeaf = ownedLeaf,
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
