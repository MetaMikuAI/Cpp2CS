using System.Reflection;
using Cpp2CS.Ir;
using Cpp2CS.Managed;
using Cpp2CS.Model;
using Cpp2CS.Output;
using Cpp2CS.Recovery;
using Cpp2CS.Recovery.Lowering;

namespace Cpp2CS.Tests;

/// <summary>泛型定义里按某个实例的样子写出的几处，换回对每个实例都成立的写法。</summary>
internal static class InstanceDefinitionChecks
{
    private sealed class Layouts(TypeDef withReferences) : ITypeLayouts
    {
        public TypeLayout? Of(DefinitionRef type) => type.Definition.IsValueType ? new TypeLayout
        {
            Type = type, InstanceSize = 24, ActualSize = 24, MinimumAlignment = 8, HasReferences = type.Definition == withReferences,
            Fields = [], Statics = [], StaticSize = 0, ThreadStatics = [], FromMetadata = false,
        } : null;
        public (int Size, int Alignment) SizeAndAlignment(TypeRef type) => ManagedTypes.PrimitiveName(type) switch { "Boolean" => (1, 1), "Int32" => (4, 4), _ => (8, 8) };
        public (int Size, int Alignment)? TrySizeAndAlignment(TypeRef type) => SizeAndAlignment(type);
    }

    private static RuleCheckModel.Fixture f = null!;
    private static ManagedTypes types = null!;
    private static MethodDef method = null!;

    public static void Run(Assertions check)
    {
        f = RuleCheckModel.Build(false, runtimeHelpers: true);
        types = new ManagedTypes(f.Model, new Layouts(((DefinitionRef)f.HolderStruct).Definition));
        method = f.Callers["Store"];
        method.GenericParameters = [new() { Name = "U", Position = 0, Attributes = 0 }];
        var u = MethodRef.Open(method).MethodArguments[0];
        method.Parameters = [new("counts", new ArrayRef(types.Int32, 1), 0, null, false), new("value", u, 0, null, false), new("held", types.Object, 0, null, false)];
        Casts(check, u);
        Witnessed(check, u);
        Places(check, u);
        Boxes(check, u);
        OwnMethods(check);
    }

    private static ManagedStatement Set(LocalValue target, ManagedValue value) => new ManagedAssignment(0, target, value);
    private static ManagedStatement Go(ulong to, params ManagedCopy[] copies) => new ManagedJump(0, new(to, copies));
    private static ManagedStatement If(ManagedValue condition, ulong yes, ulong no) => new ManagedBranch(0, condition, new(yes, []), new(no, []));
    private static ManagedValue Compared(Cond condition, ManagedValue left, ManagedValue right) => new ComparisonValue(condition, left, right, types.Boolean);
    private static ManagedStatement Return(ManagedValue? value = null) => new ManagedReturn(0, value);
    private static ManagedStatement Call(params ManagedValue[] arguments) => new ManagedCall(0, new(new(f.Callers["CallRead"], [], []), null, arguments, false), null);
    private static ManagedBody Body(MethodRef owner, params ManagedStatement[][] blocks) => new(owner, blocks.Select((s, i) => new ManagedBlock((ulong)(0x10 * (i + 1)), s)).ToArray());

    /// <summary>定义取自值类型的实例，原生直接调用它重写的 ToString：写成对 object 方法的受约束调用，不再提到那个类型。</summary>
    private static void OwnMethods(Assertions check)
    {
        TypeDef Type(string name, TypeDef? parent, bool value) => new() { Index = 0, Assembly = value ? "Tests.dll" : "mscorlib.dll", Namespace = value ? "Tests" : "System", Name = name, Token = 0, Attributes = 0, IsValueType = value, IsEnum = false, BaseType = parent is null ? null : new DefinitionRef(parent, []) };
        MethodDef Method(TypeDef owner, string name, MethodAttributes attributes, int slot) => new() { Index = 0, Owner = owner, Name = name, Token = 0, Attributes = attributes, ImplAttributes = 0, Slot = slot, ReturnType = types.String, Parameters = [] };
        var root = Type("Object", null, false);
        var declared = Method(root, "ToString", MethodAttributes.Public | MethodAttributes.Virtual | MethodAttributes.NewSlot, 0);
        root.Methods = [declared];
        var structure = Type("Amount", Type("ValueType", root, false), true);
        var (own, plain) = (Method(structure, "ToString", MethodAttributes.Public | MethodAttributes.Virtual, 0), Method(structure, "Describe", MethodAttributes.Public, -1));
        structure.Methods = [own, plain];
        structure.VTable = [new MethodRef(own, [], [])];
        var t = new GenericParameterRef("T", false, 0) { Parameter = new GenericParameterDef { Name = "T", Position = 0, Attributes = 0 }, Binding = new(NativeBindingKind.Aggregate, new DefinitionRef(structure, []), 0) };
        (GenericParameterRef Parameter, MethodRef Method)? Through(MethodDef called) => new ManagedInvocation(new MethodRef(called, [], []), new ArgumentValue(0, new ByRefRef(t), 64), [], false).ThroughConstraint();
        check.True(Through(own) is { Method.Method: var target } && target == declared, "重写的 ToString：不需要约束就写成对 object 方法的受约束调用");
        check.True(Through(plain) is null, "反例：不是重写的方法不变");
        // 约束是 IComparable<T>，实例实现的是 IComparable<Amount>。
        var comparable = new TypeDef { Index = 0, Assembly = "mscorlib.dll", Namespace = "System", Name = "IComparable", Token = 0, Attributes = TypeAttributes.Interface | TypeAttributes.Abstract, IsValueType = false, IsEnum = false };
        comparable.GenericParameters = [new() { Name = "T", Position = 0, Attributes = 0 }];
        var compare = Method(comparable, "CompareTo", MethodAttributes.Public | MethodAttributes.Virtual | MethodAttributes.Abstract, 0);
        comparable.Methods = [compare];
        structure.VTable = [new MethodRef(own, [], []), new MethodRef(plain, [], [])];
        structure.InterfaceOffsets = [(new DefinitionRef(comparable, [new DefinitionRef(structure, [])]), 1)];
        t.Parameter!.Constraints = [new DefinitionRef(comparable, [t])];
        check.True(Through(plain) is { Method: { Method: var declaring, TypeArguments: [GenericParameterRef] } } && declaring == compare, "约束 IComparable<T> 对上实例实现的 IComparable<Amount>");
        t.Parameter.Constraints = [new DefinitionRef(comparable, [types.Int32])];
        check.True(Through(plain) is null, "反例：约束的是别的实参");
    }

    /// <summary>为空取空、否则测试类型、失败抛出：换回一次 unbox.any。</summary>
    private static void Casts(Assertions check, TypeRef u)
    {
        var open = MethodRef.Open(method);
        var (held, nothing) = (new ArgumentValue(2, types.Object, 64), new ConstantValue(0, types.Object, 64));
        LocalValue Kept(int n) => new(new Variable(Storage.Temp(3000 + n), 1), types.Object, 64);
        var failure = new MethodRef(new MethodDef { Index = 0, Owner = new TypeDef { Index = 0, Assembly = "mscorlib.dll", Namespace = "System", Name = "InvalidCastException", Token = 0, Attributes = 0, IsValueType = false, IsEnum = false }, Name = ".ctor", Token = 0, Attributes = 0, ImplAttributes = 0, Slot = -1, ReturnType = types.Object, Parameters = [] }, [], []);
        ManagedValue Used(LocalValue kept, ManagedValue? otherwise = null) => new ChoiceValue(Compared(Cond.Ne, kept, nothing), new UnboxValue(kept, u, types.ValueWidth(u)), otherwise ?? new ComposedValue(u, []), u, types.ValueWidth(u));
        ManagedBody Cast(bool merged, ManagedStatement use, ManagedValue? tested = null)
        {
            var (result, joined) = (Kept(0), merged ? Kept(1) : Kept(0));
            return Body(open, [If(Compared(Cond.Eq, held, nothing), 0x20, 0x30)], [Go(0x40, new ManagedCopy(joined, nothing))],
                [Set(result, new IsInstValue(tested ?? held, u, types.Object)), new ManagedCheck(0, Compared(Cond.Eq, result, nothing), failure), merged ? Go(0x40, new ManagedCopy(joined, result)) : Go(0x40)], [use, Return()]);
        }
        bool Folded(ManagedBody body) => ParameterCasts.Run(body, types) is { Blocks: [{ Statements: [ManagedAssignment { Value: UnboxValue { Operand: ArgumentValue { Index: 2 }, Target: GenericParameterRef } }, ManagedJump] }, { Statements: [ManagedCall { Invocation.Arguments: [LocalValue { Type: GenericParameterRef }] }, ManagedReturn] }] };
        check.True(Folded(Cast(false, Call(Used(Kept(0))))) && Folded(Cast(true, Call(Used(Kept(1))))), "(T)x：判空、测试、抛出换回一次 unbox.any");
        check.True(!Folded(Cast(true, Call(Used(Kept(1)), Kept(1)))), "反例：测试的结果还有别的用处");
        check.True(!Folded(Cast(true, Call(Used(Kept(1), new ArgumentValue(1, u, types.ValueWidth(u)))))), "反例：为空时取的不是默认值");
        check.True(!Folded(Cast(true, Call(Used(Kept(1))), new ArgumentValue(1, types.Object, 64))), "反例：测试的不是判过空的那个对象");
        // 判空、测试；失败跳到共用的抛出块，两次转换与一路 default(T) 都在同一处合流。
        ManagedBody Twice(ManagedValue nothingElse, bool throws = true, ManagedValue? source = null, NewObjectValue? thrown = null)
        {
            var joined = Kept(1);
            ManagedStatement[] Tests(ulong next) => [Set(joined, new IsInstValue(source ?? held, u, types.Object)), If(Compared(Cond.Ne, joined, nothing), 0x80, next)];
            return Body(open, [If(new ArgumentValue(3, types.Boolean, 8), 0x20, 0x30)], [If(Compared(Cond.Eq, source ?? held, nothing), 0x70, 0x40)], [If(Compared(Cond.Eq, source ?? held, nothing), 0x70, 0x50)], Tests(0x60), Tests(0x60),
                throws ? [new ManagedThrow(0, thrown ?? new NewObjectValue(failure, []))] : [Return()], [Go(0x80, new ManagedCopy(joined, nothing))], [If(new ArgumentValue(3, types.Boolean, 8), 0x90, 0xa0)], [Call(Used(joined)), Return()], [Go(0x80, new ManagedCopy(joined, nothingElse))]);
        }
        var twice = ParameterCasts.Run(Twice(nothing), types);
        check.True(twice.Blocks.SelectMany(b => b.Statements).Count(s => s is ManagedAssignment { Value: UnboxValue { Operand: ArgumentValue { Index: 2 } }, Target.Type: GenericParameterRef }) == 2 && twice.Blocks.All(b => b.Address is not (0x40 or 0x50 or 0x60 or 0x70))
            && twice.Blocks.SelectMany(b => b.Statements).OfType<ManagedJump>().SelectMany(j => j.Edge.Copies).All(c => c is { Target.Type: GenericParameterRef, Value: ConstantValue { Bits: 0, Type: GenericParameterRef } }), "同一处合流的几次转换一起换回，别的路径放入的空是 default(T)，只为测试留着的块去掉");
        check.True(ParameterCasts.Run(Twice(held), types).Blocks.Count == 10, "反例：合流处还放入了别的对象");
        check.True(ParameterCasts.Run(Twice(nothing, throws: false), types).Blocks.Count == 10, "反例：测试失败不抛出");
        var described = failure with { Method = new MethodDef { Index = 0, Owner = failure.Method.Owner, Name = ".ctor", Token = 0, Attributes = 0, ImplAttributes = 0, Slot = -1, ReturnType = types.Object, Parameters = [new("message", types.String, 0, null, false)] } };
        check.True(ParameterCasts.Run(Twice(nothing, thrown: new(described, [new StringValue("x", types.String)])), types).Blocks.Count == 10, "反例：失败时抛出的是源码自己带消息的 InvalidCastException，不是转换的那个");
        var spinning = Twice(nothing);
        check.True(ParameterCasts.Run(spinning with { Blocks = spinning.Blocks.Select(b => b.Address == 0x60 ? b with { Statements = [Go(0x60)] } : b).ToArray() }, types).Blocks.Count == 10, "反例：测试失败之后原地空转");
        // 两次转换在 try 里，共用的抛出块在外面：换回之后异常会在 try 里抛出，被处理块接住。
        ManagedBody Guarded(params ulong[] inside) => Twice(nothing) is var plain ? plain with { Blocks = [.. plain.Blocks, new(0xb0, [Return()])], Regions = [new(inside, 0xb0, [0xb0], null, ManagedRegionKind.Fault)] } : plain;
        check.True(ParameterCasts.Run(Guarded(0x20, 0x30, 0x40, 0x50), types).Blocks.Count == 11, "反例：抛出的块与转换不在同样的异常区里");
        check.True(ParameterCasts.Run(Guarded(0x20, 0x30, 0x40, 0x50, 0x60), types).Blocks.Count < 11, "抛出的块与转换都在 try 里时照样换回");
        check.True(ParameterCasts.Run(Twice(nothing, source: new ArgumentValue(1, u, types.ValueWidth(u))), types).Blocks.SelectMany(b => b.Statements).Any(s => s is ManagedAssignment { Value: UnboxValue { Operand: BoxValue } }), "转换的本来就是 T：先装箱再拆，值类型的实例照样装箱");
    }
    /// <summary>T 从字段或数组元素读到局部再调用：写成对原位置的受约束调用。</summary>
    private static void Places(Assertions check, TypeRef u)
    {
        var open = MethodRef.Open(method);
        var (value, index) = (new LocalValue(new Variable(Storage.Temp(1), 1), u, 64), new LocalValue(new Variable(Storage.Temp(2), 1), types.Int32, 32));
        var element = new ArrayElementValue(new ArgumentValue(0, new ArrayRef(u, 1), 64), index, u, 64);
        ManagedValue Field(FieldAttributes attributes) => new FieldValue(new ArgumentValue(2, f.HolderStruct, 64), new(new FieldDef { Index = 0, Owner = ((DefinitionRef)f.HolderStruct).Definition, Name = "item", Token = 0, Attributes = attributes, Type = u, Offset = 0 }, (DefinitionRef)f.HolderStruct), u, 64);
        ManagedStatement Invoke(params ManagedValue[] arguments) => new ManagedCall(0, new(new(f.Callers["CallRead"], [], []), value, arguments, true), null);
        ManagedStatement Null(ulong yes, ulong no) => If(Compared(Cond.Eq, value, new ConstantValue(0, u, 64)), yes, no);
        bool Placed(params ManagedStatement[][] blocks) => ConstrainedReceivers.InPlace(Body(open, blocks)).Blocks.SelectMany(b => b.Statements).Any(s => s is ManagedCall { Invocation: { Receiver: AddressValue { Target: ArrayElementValue or FieldValue }, Constraint: GenericParameterRef } });
        check.True(Placed([Set(value, element), Null(0x20, 0x30)], [Return()], [Invoke(), Return()]) && Placed([Set(value, Field(FieldAttributes.Public)), Invoke(), Return()]), "数组元素与字段：读出之后只判过空就调用");
        check.True(!Placed([Set(value, Field(FieldAttributes.Public | FieldAttributes.InitOnly)), Invoke(), Return()]), "反例：只读字段，编译器先复制");
        check.True(!Placed([Set(value, element), Call(), Invoke(), Return()]), "反例：读取与调用之间有别的调用");
        check.True(!Placed([Set(value, element), Set(index, new ConstantValue(1, types.Int32, 32)), Invoke(), Return()]), "反例：下标在中间改了");
        check.True(!Placed([Set(value, element), Go(0x30)], [Set(value, element), Go(0x30)], [Invoke(), Return()]), "反例：有两处读取");
        var written = new BodyEmitter(new Skeleton(f.Model, types), types).BuildInstance(Body(open, [Set(index, new ConstantValue(0, types.Int32, 32)), new ManagedCall(0, new(new(f.Callers["CallRead"], [], []), new AddressValue(element with { Array = new ArgumentValue(0, new ArrayRef(u, 1), 64) }), [], true) { Constraint = u }, null), Return()])).Instructions.Select(i => i.OpCode.Code).Where(c => c != Mono.Cecil.Cil.Code.Nop).ToArray();
        check.True(written.AsSpan().IndexOf([Mono.Cecil.Cil.Code.Readonly, Mono.Cecil.Cil.Code.Ldelema, Mono.Cecil.Cil.Code.Constrained]) >= 0, "数组元素上的受约束调用写 readonly. ldelema，不查数组的确切类型");
    }

    /// <summary>见证类型的局部只接过 T 的值：它就是 T。</summary>
    private static void Witnessed(Assertions check, TypeRef u)
    {
        var witnessed = (GenericParameterRef)u with { Binding = new(NativeBindingKind.Scalar, types.Int32, 0) };
        var copy = new LocalValue(new Variable(Storage.Temp(3), 1), types.Int32, 32);
        ManagedBody Copied(params ManagedStatement[] more) => ConstrainedReceivers.Run(Body(MethodRef.Open(method), [Set(copy, new ArgumentValue(1, witnessed, 32)), .. more, new ManagedCall(0, new(new(f.Callers["CallRead"], [], []), new AddressValue(copy), [copy], false), null), Return()]), types);
        bool Generic(ManagedBody body) => body.Blocks[0].Statements is [ManagedAssignment { Target.Type: GenericParameterRef }, .., ManagedCall { Invocation: { Receiver: AddressValue { Target: LocalValue { Type: GenericParameterRef } }, Arguments: [LocalValue { Type: GenericParameterRef }] } }, ManagedReturn];
        check.True(Generic(Copied()) && !Generic(Copied(Set(copy, new ConstantValue(1, types.Int32, 32)))), "见证类型的局部只接过 T 的值时按 T 声明；还接过别的整数时不变");
    }

    /// <summary>代入值类型：T 的值放在引用位置要装箱，T 上的虚调用是在它所在位置的受约束调用。</summary>
    private static void Boxes(Assertions check, TypeRef u)
    {
        var (value, kept) = (new ArgumentValue(1, u, 64), new LocalValue(new Variable(Storage.Temp(4), 1), types.Object, 64));
        var takes = new MethodDef { Index = 0, Owner = f.Callers["CallRead"].Owner, Name = "Takes", Token = 0, Attributes = MethodAttributes.Public | MethodAttributes.Static, ImplAttributes = 0, Slot = -1, ReturnType = types.Object, Parameters = [new("x", types.Object, 0, null, false), new("y", types.Int32, 0, null, false)] };
        ManagedStatement[] At(TypeRef t) => ManagedTypeMap.Instantiate(Body(new(method, [], [u]), [Set(kept, value), new ManagedCall(0, new(new(takes, [], []), null, [value, new ConstantValue(1, types.Int32, 32)], false), null),
            new ManagedCall(0, new(new(f.Callers["CallRead"], [], []), value, [], true), null), Return()]), new(method, [], [t]), types).Blocks[0].Statements.ToArray();
        check.True(At(types.Int32) is [ManagedAssignment { Value: BoxValue }, ManagedCall { Invocation.Arguments: [BoxValue, ConstantValue] }, ManagedCall { Invocation: { Receiver: AddressValue { Target: ArgumentValue }, Constraint: DefinitionRef } }, ManagedReturn], "代入值类型：引用位置装箱，虚调用受约束");
        // 边上的复制与条件值的两臂，写出时同样装箱。
        ManagedValue Joined(TypeRef t, bool copied) => ManagedTypeMap.Instantiate(Body(new(method, [], [u]), copied ? [Go(0x20, new ManagedCopy(kept, value))] : [Set(kept, new ChoiceValue(Compared(Cond.Eq, new ConstantValue(0, types.Int32, 32), new ConstantValue(0, types.Int32, 32)), value, new ConstantValue(0, types.Object, 64), types.Object, 64)), Return()], [Return()]), new(method, [], [t]), types)
            .Blocks[0].Statements[0] is var first && first is ManagedJump { Edge.Copies: [var copy] } ? copy.Value : ((ChoiceValue)((ManagedAssignment)first).Value).True;
        check.True(Joined(types.Int32, true) is BoxValue && Joined(types.Int32, false) is BoxValue && Joined(types.String, true) is ArgumentValue && Joined(types.String, false) is ArgumentValue, "代入值类型：复制到引用的局部、条件值的一臂放进引用位置都装箱");
        check.True(At(types.String) is [ManagedAssignment { Value: ArgumentValue }, ManagedCall { Invocation.Arguments: [ArgumentValue, ConstantValue] }, ManagedCall { Invocation: { Receiver: ArgumentValue, Constraint: null } }, ManagedReturn], "反例：代入引用类型时不变");
    }
}
