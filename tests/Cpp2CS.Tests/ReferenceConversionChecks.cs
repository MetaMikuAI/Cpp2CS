using System.Buffers.Binary;
using System.Reflection;
using Cpp2CS.Image;
using Cpp2CS.Ir;
using Cpp2CS.Model;
using Cpp2CS.Output;
using Cpp2CS.Pipeline;
using Cpp2CS.Recovery.Control;
using Mono.Cecil.Cil;

namespace Cpp2CS.Tests;

/// <summary>引用类型具体化、泛型参数装箱/拆箱与 default(T) 的正反例；写入体用真实 ILVerify 校验。</summary>
internal static class ReferenceConversionChecks
{
    private sealed class Layouts : ITypeLayouts
    {
        private readonly Dictionary<TypeDef, (int Size, int Alignment)> primitives = [];
        private readonly Dictionary<TypeDef, TypeLayout> layouts = [];

        public void Primitive(TypeDef type, int size) => primitives[type] = (size, Math.Min(size, 8));

        public void Struct(TypeDef owner, TypeRef self, params (FieldDef Field, TypeRef Type, int Offset, int Size)[] fields)
        {
            var slots = fields.Select(f => new FieldSlot(f.Field, f.Type, TypeLayout.ObjectHeaderSize + f.Offset)).ToArray();
            var size = fields.Length == 0 ? 1 : fields.Max(f => f.Offset + f.Size);
            layouts[owner] = new TypeLayout
            {
                Type = (DefinitionRef)self,
                InstanceSize = TypeLayout.ObjectHeaderSize + size,
                ActualSize = TypeLayout.ObjectHeaderSize + size,
                MinimumAlignment = Math.Min(size, 8),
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
            DefinitionRef d when d.Arguments.Count == 0 && primitives.TryGetValue(d.Definition, out var size) => size,
            DefinitionRef d when d.Arguments.Count == 0 && layouts.TryGetValue(d.Definition, out var layout) =>
                (layout.InstanceSize - TypeLayout.ObjectHeaderSize, layout.MinimumAlignment),
            DefinitionRef d when d.Arguments.Count == 0 && !d.Definition.IsValueType => (8, 8),
            _ => null,
        };
    }

    /// <summary>对象引用用作没有引用约束的 T：空值取 default(T)，类型测试的结果转换成同一个 T 不会失败。</summary>
    private static void ParameterPositions(Assertions check, ManagedTypes types, GenericParameterRef parameter, TypeRef objectType)
    {
        var held = new LocalValue(new Variable(Storage.Temp(0), 1), objectType, 64);
        ManagedValue? As(ManagedValue value) => Cpp2CS.Recovery.Inlining.RegionProver.AsParameter(value, parameter, types);
        check.True(As(held) is ChoiceValue { Condition: ComparisonValue { Condition: Cond.Ne }, True: UnboxValue, False: ComposedValue { Leaves.Count: 0 } } && As(new ConstantValue(0, objectType, 64)) is ComposedValue { Leaves.Count: 0 },
            "证明写回时，对象引用在 T 的位置为空则取 default(T)");
        check.True(As(new ChoiceValue(new ConstantValue(1, types.Boolean, 1), held, new ConstantValue(0, objectType, 64), objectType, 64)) is ChoiceValue { Type: GenericParameterRef, True: ChoiceValue, False: ComposedValue }
            && As(new CheckedCastValue(held, objectType)) is null, "条件选择的各路分别转换；两次求值不一定相同的值写不出");

        var terms = new Cpp2CS.Recovery.Inlining.TermTable(types);
        var source = terms.Atom(Cpp2CS.Recovery.Inlining.AtomKind.Argument, 0, 64, false);
        var other = new GenericParameterRef("U", true, 1);
        var tested = terms.Operation(Cpp2CS.Recovery.Inlining.OpCode.IsInst, 0, 64, parameter, source);
        Cpp2CS.Recovery.Inlining.Term Fails(TypeRef target, Cpp2CS.Recovery.Inlining.Term value, int aux = 0) => terms.Operation(Cpp2CS.Recovery.Inlining.OpCode.CastFails, aux, 1, target, value);
        check.True(Fails(parameter, tested) is { IsConstant: true, Bits: 0 } && !Fails(other, tested).IsConstant && !Fails(parameter, source).IsConstant && !Fails(parameter, tested, aux: 1).IsConstant,
            "isinst T 的结果再转换成 T 不会失败；转换成别的类型、没有测试过的值、数组存储检查仍可能失败");
        var zero = terms.Constant(0, 64);
        var (present, absent) = (terms.Compare(Cond.Ne, tested, zero), terms.Compare(Cond.Eq, tested, zero));
        check.True(ReferenceEquals(terms.Choice(present, tested, zero, 64), tested) && ReferenceEquals(terms.Choice(absent, zero, tested, 64), tested)
            && !ReferenceEquals(terms.Choice(terms.Compare(Cond.Ne, source, zero), tested, zero, 64), tested), "测试结果为空时取 default(T) 与测试结果本身是同一个项；按别的条件取舍时不是");
    }

    private sealed class Fixture
    {
        public required ProgramModel Model { get; init; }
        public required Skeleton Skeleton { get; init; }
        public required ManagedTypes Types { get; init; }
        public required TypeDef ObjectType { get; init; }
        public required TypeDef ValueType { get; init; }
        public required TypeDef BooleanType { get; init; }
        public required TypeDef Int32Type { get; init; }
        public required TypeDef InterfaceType { get; init; }
        public required TypeDef StructType { get; init; }
        public required TypeDef BaseType { get; init; }
        public required TypeDef DerivedType { get; init; }
        public required TypeDef CallerType { get; init; }
        public required GenericParameterDef Unconstrained { get; init; }
        public required GenericParameterDef OtherUnconstrained { get; init; }
        public required GenericParameterDef ClassConstrained { get; init; }
        public required Dictionary<string, MethodDef> Methods { get; init; }
    }

    public static void Run(Assertions check)
    {
        var fixture = Build();
        var emitter = new BodyEmitter(fixture.Skeleton, fixture.Types);
        var positive = new List<MethodDef>();
        var negative = new List<(MethodDef Method, string Name)>();

        List<Instruction> Emit(MethodDef method, ManagedBody body, bool attach = true)
        {
            var definition = fixture.Skeleton.Method(method);
            var built = emitter.BuildInstance(body);
            if (attach) definition.Body = built;
            return built.Instructions.ToList();
        }

        // 第 1 类：装箱值保持具体类型，引用位置写出 castclass；成功类型检查支配处补 castclass，无依据的不补。
        var iface = new DefinitionRef(fixture.InterfaceType, []);
        var structType = new DefinitionRef(fixture.StructType, []);
        var box = new BoxValue(new ComposedValue(structType, []), structType, new DefinitionRef(fixture.ObjectType, []));
        var makeIface = fixture.Methods["MakeIface"];
        var direct = Emit(makeIface, Body(makeIface, new ManagedReturn(0, box)));
        check.True(direct.Any(i => i.OpCode == OpCodes.Box && (i.Operand as Mono.Cecil.TypeReference)?.FullName == structType.ToString()),
            "装箱值返回接口时写出 box 具体类型");
        check.True(direct.Any(i => i.OpCode == OpCodes.Castclass && (i.Operand as Mono.Cecil.TypeReference)?.FullName == iface.ToString()),
            "装箱值保留的具体类型在接口位置写出 castclass");
        positive.Add(makeIface);

        var makeIfaceLocal = fixture.Methods["MakeIfaceLocal"];
        var objectType = new DefinitionRef(fixture.ObjectType, []);
        var localBox = new LocalValue(new Variable(Storage.Temp(0), 1), objectType, 64);
        var local = Emit(makeIfaceLocal, Body(makeIfaceLocal,
            new ManagedAssignment(0, localBox, box),
            new ManagedReturn(4, localBox)));
        check.True(local.Any(i => i.OpCode == OpCodes.Box && (i.Operand as Mono.Cecil.TypeReference)?.FullName == structType.ToString()),
            "装箱值经局部后仍保留具体装箱类型");
        check.True(local.All(i => i.OpCode != OpCodes.Castclass),
            "装箱值局部直接声明为接口，不再补无运行时作用的 castclass");
        positive.Add(makeIfaceLocal);

        var referenceView = fixture.Methods["ReferenceView"];
        var baseType = new DefinitionRef(fixture.BaseType, []);
        var derivedType = new DefinitionRef(fixture.DerivedType, []);
        var booleanType = new DefinitionRef(fixture.BooleanType, []);
        var flag = new LocalValue(new Variable(Storage.Temp(1), 1), booleanType, 8);
        var isDerived = new ComparisonValue(Cond.Ne, new IsInstValue(new ArgumentValue(0, baseType, 64), derivedType),
            new ConstantValue(0, objectType, 64), booleanType);
        var checkedBody = new ManagedBody(new MethodRef(fixture.Methods["ReferenceView"], [], []), [
            new ManagedBlock(0, [
                new ManagedAssignment(0, flag, isDerived),
                new ManagedBranch(4, flag, new ManagedEdge(8, []), new ManagedEdge(12, [])),
            ]),
            new ManagedBlock(8, [new ManagedReturn(8, new ArgumentValue(0, baseType, 64))]),
            new ManagedBlock(12, [new ManagedReturn(12, new ConstantValue(0, derivedType, 64))]),
        ]);
        checkedBody = ReferenceViews.Run(checkedBody, fixture.Types);
        var checkedIl = Emit(referenceView, checkedBody);
        check.True(checkedIl.Any(i => i.OpCode == OpCodes.Castclass && (i.Operand as Mono.Cecil.TypeReference)?.FullName == derivedType.ToString()),
            "isinst 成功分支支配的值在具体类型位置写出 castclass");
        positive.Add(referenceView);

        var badReturn = fixture.Methods["BadReturn"];
        var badIl = Emit(badReturn, Body(badReturn, new ManagedReturn(0, new ArgumentValue(0, baseType, 64))));
        check.True(badIl.All(i => i.OpCode != OpCodes.Castclass), "没有成功类型检查支配的基类到具体类不补 castclass");
        negative.Add((badReturn, "无类型检查支配的基类到具体类"));

        var intType = fixture.Types.Int32;
        var guard = new LocalValue(new Variable(Storage.Temp(2), 2), intType, 32);
        var selectBody = new ManagedBody(new MethodRef(referenceView, [], []), [
            new ManagedBlock(0, [
                new ManagedAssignment(0, flag, isDerived),
                new ManagedBranch(4, flag,
                    new ManagedEdge(8, [new ManagedCopy(guard, new ConstantValue(1, intType, 32))]),
                    new ManagedEdge(8, [new ManagedCopy(guard, new ConstantValue(0, intType, 32))])),
            ]),
            new ManagedBlock(8, [
                new ManagedReturn(8, new ChoiceValue(
                    new ComparisonValue(Cond.Ne, guard, new ConstantValue(0, intType, 32), booleanType),
                    new ArgumentValue(0, baseType, 64),
                    new ConstantValue(0, baseType, 64),
                    baseType, 64)),
            ]),
        ]);
        var narrowedSelect = ReferenceViews.Run(selectBody, fixture.Types);
        check.True(narrowedSelect.Blocks[1].Statements[0] is ManagedReturn { Value: ChoiceValue { Type: var narrowedType, True: CheckedCastValue } }
            && narrowedType.Equals(derivedType), "经边拷贝 0/1 标记关联条件的选择表达式在真分支补 castclass");
        var badGuardBody = new ManagedBody(new MethodRef(badReturn, [], []), [
            new ManagedBlock(0, [
                new ManagedAssignment(0, flag, isDerived),
                new ManagedBranch(4, flag,
                    new ManagedEdge(8, [new ManagedCopy(guard, new ConstantValue(1, intType, 32))]),
                    new ManagedEdge(8, [new ManagedCopy(guard, new ConstantValue(1, intType, 32))])),
            ]),
            new ManagedBlock(8, [
                new ManagedReturn(8, new ChoiceValue(
                    new ComparisonValue(Cond.Ne, guard, new ConstantValue(0, intType, 32), booleanType),
                    new ArgumentValue(0, baseType, 64),
                    new ConstantValue(0, baseType, 64),
                    baseType, 64)),
            ]),
        ]);
        var unnarrowed = ReferenceViews.Run(badGuardBody, fixture.Types);
        check.True(unnarrowed.Blocks[1].Statements[0] is ManagedReturn { Value: ChoiceValue { True: ArgumentValue } },
            "反例：两边都赋同一标记值时不把选择分支精化为派生类");

        // 第 2 类：object / 引用到泛型参数 T 写出 unbox.any T；同类型不转换。
        var toT = fixture.Methods["ToT"];
        var toTIl = Emit(toT, Body(toT, new ManagedReturn(0, new ArgumentValue(0, objectType, 64))));
        check.True(toTIl.Any(i => i.OpCode == OpCodes.Unbox_Any && i.Operand is Mono.Cecil.GenericParameter),
            "object 到泛型参数 T 写出 unbox.any T");
        check.True(toTIl.All(i => i.OpCode != OpCodes.Box), "object 到泛型参数 T 不写出 box");
        positive.Add(toT);

        var asT = fixture.Methods["AsT"];
        var tUnconstrained = new GenericParameterRef("T", true, 0) { Parameter = fixture.Unconstrained };
        var asTIl = Emit(asT, Body(asT, new ManagedReturn(0,
            new IsInstValue(new ArgumentValue(0, objectType, 64), tUnconstrained))));
        check.True(asTIl.Any(i => i.OpCode == OpCodes.Isinst && i.Operand is Mono.Cecil.GenericParameter)
            && asTIl.Any(i => i.OpCode == OpCodes.Unbox_Any && i.Operand is Mono.Cecil.GenericParameter),
            "isinst T 的引用结果在 T 位置写出 unbox.any T");
        positive.Add(asT);

        // 类型测试的结果保留为对象引用：直接与 null 比较，不拆箱。拆箱再与 default(T) 比较时，值类型实例的 0 会被当成不匹配，null 会抛出。
        check.True(objectType.Equals(Cpp2CS.Recovery.Runtime.RuntimeOps.BoxedResult(tUnconstrained, fixture.Types))
            && objectType.Equals(Cpp2CS.Recovery.Runtime.RuntimeOps.BoxedResult(intType, fixture.Types)), "对类型形参与值类型的 isinst 结果保留为 object");
        check.True(Cpp2CS.Recovery.Runtime.RuntimeOps.BoxedResult(derivedType, fixture.Types) is null, "对具体引用类型的 isinst 结果就是该类型");
        check.True(Cpp2CS.Recovery.Runtime.RuntimeOps.BoxedResult(new GenericParameterRef("T", true, 0) { Parameter = fixture.ClassConstrained }, fixture.Types) is null,
            "约束为引用类型的 T 没有值类型的实例，isinst 结果仍是 T");
        ParameterPositions(check, fixture.Types, tUnconstrained, objectType);
        var isT = fixture.Methods["ObjectIsT"];
        var isTIl = Emit(isT, Body(isT, new ManagedReturn(0, new ComparisonValue(Cond.Ne,
            new IsInstValue(new ArgumentValue(0, objectType, 64), tUnconstrained, objectType), new ConstantValue(0, objectType, 64), booleanType))));
        check.True(isTIl.Any(i => i.OpCode == OpCodes.Isinst) && isTIl.Any(i => i.OpCode == OpCodes.Ldnull) && isTIl.All(i => i.OpCode != OpCodes.Unbox_Any && i.OpCode != OpCodes.Initobj),
            "x is T 写出 isinst T 与 null 比较，不拆箱");
        positive.Add(isT);
        check.True(new BodyValidation(fixture.Types, EmissionPolicy.Recovered, new MethodRef(asT, [], [])).Check(Body(asT, new ManagedReturn(0, new IsInstValue(new ArgumentValue(0, objectType, 64), new GenericParameterRef("T", true, 0)))), true)
            is { Kind: EmissionProblemKind.Unsupported }, "没有保留对象引用的 isinst T 会在写出时立即拆箱，不接受");

        var same = fixture.Methods["Same"];
        var sameIl = Emit(same, Body(same, new ManagedReturn(0, new ArgumentValue(0, tUnconstrained, 64))));
        check.True(sameIl.All(i => i.OpCode != OpCodes.Unbox_Any && i.OpCode != OpCodes.Box), "期待泛型参数且已是 T 时不写 unbox.any 或 box");
        positive.Add(same);

        var otherGeneric = fixture.Methods["GenericToOther"];
        var otherIl = Emit(otherGeneric, Body(otherGeneric, new ManagedReturn(0, new ArgumentValue(0, tUnconstrained, 64))));
        check.True(otherIl.All(i => i.OpCode != OpCodes.Unbox_Any && i.OpCode != OpCodes.Box), "不同泛型参数之间不擅自写 unbox.any 或 box");
        negative.Add((otherGeneric, "不同泛型参数之间缺少转换"));

        // 第 3 类：泛型参数 T（无约束与 class 约束）到 object 写出 box T；T 位置不写。
        var boxToObject = fixture.Methods["BoxToObject"];
        var boxIl = Emit(boxToObject, Body(boxToObject, new ManagedReturn(0, new ArgumentValue(0, tUnconstrained, 64))));
        check.True(boxIl.Any(i => i.OpCode == OpCodes.Box && i.Operand is Mono.Cecil.GenericParameter), "无约束泛型参数到 object 写出 box T");
        positive.Add(boxToObject);

        var boxClassToObject = fixture.Methods["BoxClassToObject"];
        var tClass = new GenericParameterRef("T", true, 0) { Parameter = fixture.ClassConstrained };
        var boxClassIl = Emit(boxClassToObject, Body(boxClassToObject, new ManagedReturn(0, new ArgumentValue(0, tClass, 64))));
        check.True(boxClassIl.Any(i => i.OpCode == OpCodes.Box && i.Operand is Mono.Cecil.GenericParameter), "class 约束泛型参数到 object 也写出 box T");
        positive.Add(boxClassToObject);

        // 约束说明 T 就是要的类型：装箱后直接用，不写转换；没有约束、约束说明不了时照写。
        foreach (var (name, converts) in new[] { ("BaseFromDerived", false), ("InterfaceFromInterface", false), ("BaseFromAny", true), ("BaseFromInterface", true) })
        {
            var used = fixture.Methods[name];
            var usedIl = Emit(used, Body(used, new ManagedReturn(0, new ArgumentValue(0, used.Parameters[0].Type, 64))));
            check.True(usedIl.Any(i => i.OpCode == OpCodes.Box && i.Operand is Mono.Cecil.GenericParameter) && usedIl.Any(i => i.OpCode == OpCodes.Castclass) == converts,
                $"{name}：{(converts ? "约束说明不了，装箱后转换" : "约束说明它就是，装箱后直接用")}");
            positive.Add(used);
        }

        var noBox = fixture.Methods["NoBox"];
        var noBoxIl = Emit(noBox, Body(noBox, new ManagedReturn(0, new ArgumentValue(0, tUnconstrained, 64))));
        check.True(noBoxIl.All(i => i.OpCode != OpCodes.Box), "泛型参数返回 T 位置不写 box");
        positive.Add(noBox);

        var structToObject = fixture.Methods["StructToObject"];
        var structObjectIl = Emit(structToObject, Body(structToObject, new ManagedReturn(0, new ArgumentValue(0, structType, 0))));
        check.True(structObjectIl.All(i => i.OpCode != OpCodes.Box), "具体结构体到 object 不由泛型装箱规则补 box");
        negative.Add((structToObject, "具体结构体到引用位置缺少装箱"));

        // 第 4 类：null / 0 到泛型参数 T 写出 default(T)（initobj T）；普通引用保持 ldnull。
        var defaultT = fixture.Methods["DefaultT"];
        var defaultIl = Emit(defaultT, Body(defaultT, new ManagedReturn(0, new ConstantValue(0, objectType, 64))));
        check.True(defaultIl.Any(i => i.OpCode == OpCodes.Initobj && i.Operand is Mono.Cecil.GenericParameter), "null 返回泛型参数 T 写出 initobj T");
        check.True(defaultIl.All(i => i.OpCode != OpCodes.Ldnull), "null 返回泛型参数 T 不再写 ldnull");
        positive.Add(defaultT);

        var isDefault = fixture.Methods["IsDefault"];
        var isDefaultIl = Emit(isDefault, Body(isDefault, new ManagedReturn(0,
            new ComparisonValue(Cond.Eq, new ArgumentValue(0, tUnconstrained, 64), new ConstantValue(0, objectType, 64), booleanType))));
        // 引用共享的代码里 T 与零比较就是判空：源码只能写 x == null，装箱后比较。写成与 default(T) 比较时，值类型实例的全零值会被当成空。
        check.True(isDefaultIl.Any(i => i.OpCode == OpCodes.Box && i.Operand is Mono.Cecil.GenericParameter) && isDefaultIl.Any(i => i.OpCode == OpCodes.Ldnull)
            && isDefaultIl.All(i => i.OpCode != OpCodes.Initobj), "泛型参数与 null 比较：装箱后与 null 比较，不与 default(T) 比较");
        positive.Add(isDefault);
        // 零写成 T 的常量时也一样：不能写成装箱的 default(T)，值类型的实例会多分配两个对象。
        var isDefaultT = Emit(isDefault, Body(isDefault, new ManagedReturn(0,
            new ComparisonValue(Cond.Eq, new ArgumentValue(0, tUnconstrained, 64), new ConstantValue(0, tUnconstrained, 64), booleanType))));
        check.True(isDefaultT.Count(i => i.OpCode == OpCodes.Box) == 1 && isDefaultT.Any(i => i.OpCode == OpCodes.Ldnull) && isDefaultT.All(i => i.OpCode != OpCodes.Initobj), "泛型参数与 T 类型的零比较：装箱一次，与 null 比较");
        var scalarT = tUnconstrained with { Binding = new(NativeBindingKind.Scalar, intType) };
        var scalarIl = Emit(isDefault, Body(isDefault, new ManagedReturn(0,
            new ComparisonValue(Cond.Eq, new ArgumentValue(0, scalarT, 32), new ConstantValue(0, intType, 32), booleanType))));
        check.True(scalarIl.Any(i => i.OpCode == OpCodes.Initobj) && scalarIl.All(i => i.OpCode != OpCodes.Ldnull), "反例：原生实例就是标量时按值比较");

        var nullObject = fixture.Methods["NullObject"];
        var nullObjIl = Emit(nullObject, Body(nullObject, new ManagedReturn(0, new ConstantValue(0, objectType, 64))));
        check.True(nullObjIl.Any(i => i.OpCode == OpCodes.Ldnull) && nullObjIl.All(i => i.OpCode != OpCodes.Initobj),
            "普通引用返回 null 保持 ldnull，不写 initobj");
        positive.Add(nullObject);

        var concreteDefault = fixture.Methods["ConcreteValueDefault"];
        var concreteDefaultIl = Emit(concreteDefault, Body(concreteDefault, new ManagedReturn(0, new ConstantValue(0, objectType, 64))));
        check.True(concreteDefaultIl.All(i => i.OpCode != OpCodes.Initobj), "非泛型值类型目标不写 default(T)");
        negative.Add((concreteDefault, "null 到具体值类型缺少默认值构造"));

        var openPairUnbox = fixture.Methods["OpenPairUnbox"];
        var openPairRef = new DefinitionRef(openPairUnbox.Owner, [new GenericParameterRef("T", false, 0) { Parameter = openPairUnbox.Owner.GenericParameters[0] }]);
        var pairPtr = new LocalValue(new Variable(Storage.Temp(4), 1), new ByRefRef(openPairRef), 64);
        var pairCopy = new LocalValue(new Variable(Storage.Temp(5), 1), openPairRef, 0);
        var openPairIl = Emit(openPairUnbox, Body(openPairUnbox,
            new ManagedAssignment(0, pairPtr, new UnboxAddressValue(new ArgumentValue(0, objectType, 64), openPairRef)),
            new ManagedAssignment(4, pairCopy, new IndirectValue(pairPtr, openPairRef, 0)),
            new ManagedReturn(8, pairCopy)));
        check.True(openPairIl.Any(i => i.OpCode == OpCodes.Unbox || i.OpCode == OpCodes.Unbox_Any) && openPairIl.Any(i => i.OpCode == OpCodes.Ldobj),
            "含开放泛型参数的变长值类型支持拆箱取址、位宽 0 局部与间接加载");
        positive.Add(openPairUnbox);

        var directory = Path.Combine(Path.GetTempPath(), "cpp2cs-reference-" + Guid.NewGuid().ToString("N"));
        try
        {
            fixture.Skeleton.Write(directory);
            var images = Directory.GetFiles(directory, "*.dll").ToDictionary(f => Path.GetFileNameWithoutExtension(f)!, f => Path.GetFileName(f)!);
            PublishedCilVerifier.MethodToken Token(MethodDef method) =>
                new(Skeleton.ImageFileName(method.Owner.Assembly), checked((int)fixture.Skeleton.Method(method).MetadataToken.ToUInt32()));
            var failures = PublishedCilVerifier.Check(directory, images, positive.Select(Token));
            foreach (var (token, failure) in failures)
                check.True(false, $"正例 ILVerify 不合法 {token.Module} 0x{token.Token:x}：{failure.Detail}");
            check.Equal(0, failures.Count, "引用转换正例全部通过 ILVerify");
            foreach (var (method, name) in negative)
            {
                var negativeFailures = PublishedCilVerifier.Check(directory, images, [Token(method)]);
                check.True(negativeFailures.Count == 1 && negativeFailures.Values.Single().Detail.Contains("StackUnexpected"),
                    $"{name}保持不合法（ILVerify StackUnexpected）");
            }
        }
        finally
        {
            if (Directory.Exists(directory)) Directory.Delete(directory, recursive: true);
        }
    }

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
        var primitives = new Dictionary<string, TypeDef>();
        foreach (var name in new[]
        {
            "Void", "Boolean", "Char", "SByte", "Byte", "Int16", "UInt16", "Int32", "UInt32", "Int64", "UInt64",
            "Single", "Double", "IntPtr", "UIntPtr", "TypedReference", "RuntimeTypeHandle", "RuntimeFieldHandle", "RuntimeMethodHandle",
        })
        {
            var type = AddType("mscorlib.dll", "System", name, true, TypeAttributes.Public | TypeAttributes.Sealed);
            corlib.Add(type);
            primitives[name] = type;
            if (name is not ("Void" or "TypedReference"))
                layouts.Primitive(type, name switch { "Boolean" or "SByte" or "Byte" => 1, "Char" or "Int16" or "UInt16" => 2, "Int32" or "UInt32" or "Single" => 4, _ => 8 });
        }
        var valueType = AddType("mscorlib.dll", "System", "ValueType", false, TypeAttributes.Public | TypeAttributes.Abstract);
        var objectType = AddType("mscorlib.dll", "System", "Object", false, TypeAttributes.Public);
        var stringType = AddType("mscorlib.dll", "System", "String", false, TypeAttributes.Public | TypeAttributes.Sealed);
        corlib.AddRange([valueType, objectType, stringType]);
        valueType.BaseType = Ref(objectType);
        stringType.BaseType = Ref(objectType);
        foreach (var type in primitives.Values) type.BaseType = Ref(valueType);

        var interfaceType = AddType("Tests.dll", "Tests", "ITest", false, TypeAttributes.Public | TypeAttributes.Interface | TypeAttributes.Abstract);
        var structType = AddType("Tests.dll", "Tests", "StructA", true, TypeAttributes.Public | TypeAttributes.Sealed | TypeAttributes.SequentialLayout);
        var baseType = AddType("Tests.dll", "Tests", "Base", false, TypeAttributes.Public);
        var derivedType = AddType("Tests.dll", "Tests", "Derived", false, TypeAttributes.Public);
        var callerType = AddType("Tests.dll", "Tests", "Caller", false, TypeAttributes.Public | TypeAttributes.Sealed);
        structType.BaseType = Ref(valueType);
        structType.Interfaces = [Ref(interfaceType)];
        baseType.BaseType = Ref(objectType);
        derivedType.BaseType = Ref(baseType);
        callerType.BaseType = Ref(objectType);

        var structValue = new FieldDef
        {
            Index = fields.Count, Owner = structType, Name = "Value", Type = Ref(primitives["Int32"]),
            Attributes = System.Reflection.FieldAttributes.Public, Offset = 0,
        };
        fields.Add(structValue);
        structType.Fields = [structValue];
        layouts.Struct(structType, Ref(structType), (structValue, Ref(primitives["Int32"]), 0, 4));

        MethodDef AddMethodWith(TypeDef owner, string name, TypeRef returnType, TypeRef[] parameters, MethodAttributes attributes)
        {
            var method = new MethodDef
            {
                Index = methods.Count, Owner = owner, Name = name, Token = 0,
                Attributes = attributes,
                ImplAttributes = 0, Slot = -1, ReturnType = returnType,
                Parameters = parameters.Select((p, i) => new ParameterDef($"p{i}", p, 0, null, false)).ToArray(),
            };
            methods.Add(method);
            owner.Methods = [.. owner.Methods, method];
            return method;
        }
        MethodDef AddMethod(TypeDef owner, string name, TypeRef returnType, params TypeRef[] parameters) =>
            AddMethodWith(owner, name, returnType, parameters,
                MethodAttributes.Public | MethodAttributes.Static | MethodAttributes.HideBySig);
        AddMethodWith(interfaceType, "Touch", Ref(primitives["Void"]), [],
            MethodAttributes.Public | MethodAttributes.Virtual | MethodAttributes.Abstract | MethodAttributes.NewSlot | MethodAttributes.HideBySig);

        var unconstrained = new GenericParameterDef { Name = "T", Position = 0, Attributes = GenericParameterAttributes.None };
        var otherUnconstrained = new GenericParameterDef { Name = "U", Position = 1, Attributes = GenericParameterAttributes.None };
        var classConstrained = new GenericParameterDef { Name = "T", Position = 0, Attributes = GenericParameterAttributes.ReferenceTypeConstraint };
        var boxForIface = AddMethod(callerType, "MakeIface", Ref(interfaceType));
        var boxForLocal = AddMethod(callerType, "MakeIfaceLocal", Ref(interfaceType));
        var referenceView = AddMethod(callerType, "ReferenceView", Ref(derivedType), Ref(baseType));
        var badReturn = AddMethod(callerType, "BadReturn", Ref(derivedType), Ref(baseType));
        var toT = AddMethod(callerType, "ToT", new GenericParameterRef("T", true, 0) { Parameter = unconstrained }, Ref(objectType));
        toT.GenericParameters = [unconstrained];
        var asT = AddMethod(callerType, "AsT", new GenericParameterRef("T", true, 0) { Parameter = unconstrained }, Ref(objectType));
        asT.GenericParameters = [unconstrained];
        var objectIsT = AddMethod(callerType, "ObjectIsT", Ref(primitives["Boolean"]), Ref(objectType));
        objectIsT.GenericParameters = [unconstrained];
        var same = AddMethod(callerType, "Same", new GenericParameterRef("T", true, 0) { Parameter = unconstrained }, new GenericParameterRef("T", true, 0) { Parameter = unconstrained });
        same.GenericParameters = [unconstrained];
        var genericToOther = AddMethod(callerType, "GenericToOther",
            new GenericParameterRef("U", true, 1) { Parameter = otherUnconstrained }, new GenericParameterRef("T", true, 0) { Parameter = unconstrained });
        genericToOther.GenericParameters = [unconstrained, otherUnconstrained];
        var structToObject = AddMethod(callerType, "StructToObject", Ref(objectType), Ref(structType));
        var boxToObject = AddMethod(callerType, "BoxToObject", Ref(objectType), new GenericParameterRef("T", true, 0) { Parameter = unconstrained });
        boxToObject.GenericParameters = [unconstrained];
        var boxClassToObject = AddMethod(callerType, "BoxClassToObject", Ref(objectType), new GenericParameterRef("T", true, 0) { Parameter = classConstrained });
        boxClassToObject.GenericParameters = [classConstrained];
        // 返回类型、T 的约束。
        MethodDef Constrained(string name, TypeRef returned, params TypeRef[] constraints)
        {
            var parameter = new GenericParameterDef { Name = "T", Position = 0, Attributes = GenericParameterAttributes.None, Constraints = constraints };
            var method = AddMethod(callerType, name, returned, new GenericParameterRef("T", true, 0) { Parameter = parameter });
            method.GenericParameters = [parameter];
            return method;
        }
        var constrained = new[] { Constrained("BaseFromDerived", Ref(baseType), Ref(derivedType)), Constrained("InterfaceFromInterface", Ref(interfaceType), Ref(interfaceType)),
            Constrained("BaseFromAny", Ref(baseType)), Constrained("BaseFromInterface", Ref(baseType), Ref(interfaceType)) };
        var noBox = AddMethod(callerType, "NoBox", new GenericParameterRef("T", true, 0) { Parameter = unconstrained }, new GenericParameterRef("T", true, 0) { Parameter = unconstrained });
        noBox.GenericParameters = [unconstrained];
        var defaultT = AddMethod(callerType, "DefaultT", new GenericParameterRef("T", true, 0) { Parameter = unconstrained });
        defaultT.GenericParameters = [unconstrained];
        var isDefault = AddMethod(callerType, "IsDefault", Ref(primitives["Boolean"]), new GenericParameterRef("T", true, 0) { Parameter = unconstrained });
        isDefault.GenericParameters = [unconstrained];
        var nullObject = AddMethod(callerType, "NullObject", Ref(objectType));
        var concreteValueDefault = AddMethod(callerType, "ConcreteValueDefault", Ref(structType));

        var pairType = AddType("Tests.dll", "Tests", "OpenPair`1", true, TypeAttributes.Public | TypeAttributes.Sealed | TypeAttributes.SequentialLayout);
        var pairParam = new GenericParameterDef { Name = "T", Position = 0, Attributes = GenericParameterAttributes.None };
        pairType.GenericParameters = [pairParam];
        pairType.BaseType = Ref(valueType);
        var pairField = new FieldDef
        {
            Index = fields.Count, Owner = pairType, Name = "Item",
            Type = new GenericParameterRef("T", false, 0) { Parameter = pairParam },
            Attributes = System.Reflection.FieldAttributes.Public, Offset = 0,
        };
        fields.Add(pairField);
        pairType.Fields = [pairField];
        var openPairInst = new DefinitionRef(pairType, [new GenericParameterRef("T", false, 0) { Parameter = pairParam }]);
        var openPairUnbox = AddMethod(pairType, "UnboxSelf", openPairInst, Ref(objectType));

        var map = new Dictionary<string, MethodDef>
        {
            ["MakeIface"] = boxForIface, ["MakeIfaceLocal"] = boxForLocal, ["ReferenceView"] = referenceView,
            ["BadReturn"] = badReturn, ["ToT"] = toT, ["AsT"] = asT, ["ObjectIsT"] = objectIsT, ["Same"] = same, ["GenericToOther"] = genericToOther,
            ["BoxToObject"] = boxToObject, ["BoxClassToObject"] = boxClassToObject, ["NoBox"] = noBox, ["StructToObject"] = structToObject,
            ["DefaultT"] = defaultT, ["IsDefault"] = isDefault, ["NullObject"] = nullObject, ["ConcreteValueDefault"] = concreteValueDefault,
            ["OpenPairUnbox"] = openPairUnbox,
        };
        foreach (var method in constrained) map.Add(method.Name, method);
        var mscorlib = new AssemblyDef
        {
            Name = "mscorlib.dll", AssemblyName = "mscorlib", Version = new Version(4, 0, 0, 0),
            Culture = "", PublicKey = [], Types = corlib,
        };
        var tests = new AssemblyDef
        {
            Name = "Tests.dll", AssemblyName = "Tests", Version = new Version(1, 0, 0, 0),
            Culture = "", PublicKey = [], Types = [interfaceType, structType, baseType, derivedType, callerType, pairType],
        };
        var model = new ProgramModel
        {
            Image = image, MetadataVersion = 31, Assemblies = [mscorlib, tests], Types = types, Methods = methods,
            Fields = fields, RuntimeTypes = [], MethodSpecs = [], FieldRefs = [], StringLiterals = [],
            Code = new Dictionary<ulong, IReadOnlyList<CodeOwner>>(),
        };
        var managed = new ManagedTypes(model, layouts);
        return new Fixture
        {
            Model = model, Skeleton = new Skeleton(model), Types = managed, ObjectType = objectType, ValueType = valueType,
            BooleanType = primitives["Boolean"], Int32Type = primitives["Int32"], InterfaceType = interfaceType, StructType = structType,
            BaseType = baseType, DerivedType = derivedType, CallerType = callerType, Unconstrained = unconstrained,
            OtherUnconstrained = otherUnconstrained, ClassConstrained = classConstrained, Methods = map,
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
