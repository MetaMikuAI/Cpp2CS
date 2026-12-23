using System.Reflection;
using Cpp2CS.Facts;
using Cpp2CS.Ir;
using Cpp2CS.Machine.Flow;
using Cpp2CS.Recovery.Calls;
using Cpp2CS.Recovery.Memory;
using Cpp2CS.Recovery.Typing;

namespace Cpp2CS.Tests;

/// <summary>几个方法共用一份机器码时怎么选，以及什么样的直接调用不能写成对那个方法的调用。</summary>
internal static class CallChoiceChecks
{
    private const MethodAttributes Shared = MethodAttributes.Public | MethodAttributes.Static;
    private const MethodAttributes Constructor = MethodAttributes.Public | MethodAttributes.SpecialName | MethodAttributes.RTSpecialName;
    private const ulong Create = 0x5000, Read = 0x5100;

    private static readonly Storage[] Registers = [Storage.Gpr(0), Storage.Gpr(1), Storage.Gpr(2)];
    private static Call Invoke(ulong at, ulong entry, Variable? result, params Expr[] arguments) => new(at, CallKind.Direct, Expr.C(entry, 64))
    {
        Sources = [.. Registers.Take(arguments.Length + 1)], Arguments = [.. arguments, Expr.C(0, 64)], Results = result is null ? [] : [result.Storage], Defines = result is null ? [] : [result],
    };

    public static void Run(Assertions check)
    {
        OneLocalOneType(check);
        OverlappingFields(check);
        InternalCallInitialization(check);
    }

    /// <summary>几次调用收同一个局部的地址，候选又分不出先后：选它们都有的那种类型。</summary>
    private static void OneLocalOneType(Assertions check)
    {
        var f = new FoldedCallChecks.Fixture();
        uint token = 0x06000100;
        MethodRef[] Wrapper(string name)
        {
            var type = f.AddType("Tests.dll", name, TypeAttributes.Public | TypeAttributes.SequentialLayout, valueType: true);
            type.Size = 8;
            type.Fields = [new FieldDef { Index = 0, Owner = type, Name = "Handle", Type = f.Int64, Attributes = FieldAttributes.Public, Offset = 0 }];
            return [new(f.AddMethod(type, ".ctor", Constructor, f.Void, token++, f.Param("handle", f.Int64)), [], []), new(f.AddMethod(type, "Length", MethodAttributes.Public, f.Int32, token++), [], [])];
        }
        var (first, second, third) = (Wrapper("First"), Wrapper("Second"), Wrapper("Third"));
        var caller = f.AddMethod(f.AddType("Tests.dll", "Host", TypeAttributes.Public), "Caller", Shared, f.Int32, 0x06000001, f.Param("handle", f.Int64));
        string?[] Chosen(MethodRef[] constructors, MethodRef[] readers)
        {
            var (place, result) = (new FrameAddress(-0x20), new Variable(Storage.Gpr(0), 3));
            var (create, read) = (Invoke(4, Create, null, place, new Use(new Variable(Storage.Gpr(0), 0), 64)), Invoke(8, Read, result, place));
            FoldedCallChecks.AnalyzeFoldedMethodRefs(f, Create, constructors, caller, [new Block(0) { End = 0x20, Statements = [create, read, new Return(0x10) { Value = new Use(result, 32) }] }], create,
                out _, out var oracle, out _, new MemoryLayout([new Cell(0, LocalSpace.Frame, -0x20, 8, "调用实参")]), new() { [Read] = readers });
            var bound = oracle.ResolveFoldedTieBreaks([create, read]).ToArray();
            return [.. new[] { create, read }.Select(c => (bound.Single(p => ReferenceEquals(p.Call, c)).Binding.Method?.DeclaringType as DefinitionRef)?.Definition.Name)];
        }
        check.True(Chosen([first[0], second[0], third[0]], [second[1], third[1]]) is ["Second", "Second"], "构造和读取的候选都有的类型里取次序最前的，两次调用说的是同一个局部");
        check.True(Chosen([first[0], second[0]], [third[1]]) is ["First", _], "反例：没有共同的类型时仍按各自的次序选");
    }

    /// <summary>结果写进几个字段共用的那些字节：写的是哪一个字段说不准，不拿它排除候选。</summary>
    private static void OverlappingFields(Assertions check)
    {
        var f = new FoldedCallChecks.Fixture();
        TypeDef Element(string name, bool overlaid)
        {
            var type = f.AddType("Tests.dll", name, TypeAttributes.Public | (overlaid ? TypeAttributes.ExplicitLayout : TypeAttributes.SequentialLayout), valueType: true);
            type.Size = 8;
            type.Fields = overlaid
                ? [Part(type, 0, "Text", f.Object, 0), Part(type, 1, "Number", f.Int64, 0)]
                : [Part(type, 0, "Text", f.Object, 0)];
            return type;
        }
        static FieldDef Part(TypeDef owner, int index, string name, TypeRef type, int offset) => new() { Index = index, Owner = owner, Name = name, Type = type, Attributes = FieldAttributes.Public, Offset = offset };
        var host = f.AddType("Tests.dll", "Host", TypeAttributes.Public);
        var (number, other) = (f.AddMethod(host, "Number", Shared, f.Int64, 0x06000201, f.Param("x", f.Int64)), f.AddMethod(host, "Small", Shared, f.Int32, 0x06000202, f.Param("x", f.Int64)));
        bool Bound(bool overlaid)
        {
            var element = new DefinitionRef(Element(overlaid ? "Union" : "Single", overlaid), []);
            var caller = f.AddMethod(host, overlaid ? "IntoUnion" : "IntoSingle", Shared, f.Void, overlaid ? 0x06000211u : 0x06000212u, f.Param("x", f.Int64), f.Param("items", new ArrayRef(element, 1) { IsVector = true }));
            var result = new Variable(Storage.Gpr(0), 3);
            var call = Invoke(4, Create, result, new Use(new Variable(Storage.Gpr(0), 0), 64));
            FoldedCallChecks.AnalyzeFoldedMethodRefs(f, Create, [new(number, [], []), new(other, [], [])], caller,
                [new Block(0) { End = 0x20, Statements = [call, new Store(8, new Binary(BinOp.Add, new Use(new Variable(Storage.Gpr(1), 0), 64), Expr.C(0x20, 64), 64), new Use(result, 64)), new Return(0x10)] }], call, out var binding, out _, out _);
            return binding.Method?.Method == number;
        }
        check.True(Bound(true), "结果写进共用字节的元素：返回整数的候选照样成立");
        check.True(!Bound(false), "反例：元素只装着一个引用，返回整数的候选不成立");
    }

    /// <summary>直接调用内部调用的实现体：所在类型有静态构造、又没有触发过时，写成对它的调用会多触发一次。</summary>
    private static void InternalCallInitialization(Assertions check)
    {
        bool Bound(bool constructed, bool triggered)
        {
            var f = new FoldedCallChecks.Fixture();
            var owner = f.AddType("Tests.dll", "Owner", TypeAttributes.Public);
            var implemented = f.AddMethod(owner, "Native", Shared, f.Int64, 0x06000301, MethodImplAttributes.InternalCall, f.Param("x", f.Int64));
            if (constructed) f.AddMethod(owner, ".cctor", MethodAttributes.Private | MethodAttributes.Static | MethodAttributes.SpecialName | MethodAttributes.RTSpecialName, f.Void, 0x06000302);
            var caller = f.AddMethod(f.AddType("Tests.dll", "Host", TypeAttributes.Public), "Caller", Shared, f.Int64, 0x06000303, f.Param("x", f.Int64));
            var result = new Variable(Storage.Gpr(0), 3);
            var call = Invoke(8, Create, result, new Use(new Variable(Storage.Gpr(0), 0), 64));
            var initialize = new Call(4, CallKind.Direct, Expr.C(0, 64)) { Op = new(OpKind.RunClassConstructor, new DefinitionRef(owner, [])), Arguments = [new Symbol(SymbolKind.Class, new DefinitionRef(owner, []))] };
            FoldedCallChecks.AnalyzeFoldedMethodRefs(f, Create, [new(implemented, [], [])], caller,
                [new Block(0) { End = 0x20, Statements = [.. triggered ? new Stmt[] { initialize } : [], call, new Return(0x10) { Value = new Use(result, 64) }] }], call, out var binding, out _, out _, native: true);
            return binding.Method?.Method == implemented;
        }
        check.True(Bound(false, false), "所在类型没有静态构造：直接写成对它的调用");
        check.True(Bound(true, true), "所在类型的静态构造在这之前触发过");
        check.True(!Bound(true, false), "反例：静态构造没有触发过，写成调用会多触发一次");
    }
}
