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
    }
}
