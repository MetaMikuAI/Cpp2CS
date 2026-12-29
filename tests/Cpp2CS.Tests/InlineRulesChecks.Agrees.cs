using System.Reflection;
using Cpp2CS.Ir;
using Cpp2CS.Managed;
using Cpp2CS.Model;
using Cpp2CS.Recovery;
using Cpp2CS.Recovery.Inlining;

namespace Cpp2CS.Tests;

internal static partial class InlineRulesChecks
{
    /// <summary>同一个方法的两份方法体整体比较：两边各从头执行，事件与返回值在每条路径上都相同才算相符。</summary>
    private static void Agrees(Assertions check)
    {
        var e = CreateEnv();
        var owner = e.AddType(e.App, "App", "Pair", TypeAttributes.Public | TypeAttributes.Class);
        var (field, other) = (e.AddField(owner, "first", FieldAttributes.Public, e.Int32), e.AddField(owner, "second", FieldAttributes.Public, e.Int32));
        var log = e.AddMethod(owner, "Log", MethodAttributes.Public | MethodAttributes.Static, e.Void, ("x", e.Int32));
        ManagedValue Number(ulong bits) => new ConstantValue(bits, e.Int32, 32);
        foreach (var isStatic in new[] { true, false })
        {
            var method = Env.Ref(e.AddMethod(owner, isStatic ? "Pick" : "Choose", MethodAttributes.Public | (isStatic ? MethodAttributes.Static : 0), e.Int32, ("x", e.Int32), ("pair", Env.Ref(owner))));
            var pair = isStatic ? new ArgumentValue(1, Env.Ref(owner), 64) : new ArgumentValue(-1, Env.Ref(owner), 64);
            ManagedValue Read(FieldDef f) => new FieldValue(pair, Env.Ref(f), e.Int32, 32);
            ManagedStatement Log(ManagedValue value) => new ManagedCall(4, new(Env.Ref(log), null, [value], false), null);
            // if (x == 0) { Log(1); return pair.first; } return pair.second;
            ManagedBody Pick(bool swapped = false, ulong logged = 1, bool early = false, FieldDef? read = null)
            {
                var kept = Env.Local(1, e.Int32);
                ManagedBlock zero = new(0x10, [.. early ? [new ManagedAssignment(1, kept, Read(field))] : Array.Empty<ManagedStatement>(), Log(Number(logged)), new ManagedReturn(5, early ? kept : Read(read ?? field))]), rest = new(0x20, [new ManagedReturn(6, Read(other))]);
                var test = new ComparisonValue(swapped ? Cond.Ne : Cond.Eq, new ArgumentValue(0, e.Int32, 32), Number(0), e.Bool);
                return new(method, [new(0, [new ManagedBranch(0, test, new(swapped ? 0x20UL : 0x10, []), new(swapped ? 0x10UL : 0x20, []))]), zero, rest]);
            }
            var proof = new InlineProof(e.Types, method, _ => null, new InlineEvidence(e.Types, method, _ => null));
            var kind = isStatic ? "静态方法" : "实例方法";
            check.True(proof.Agrees(Pick(), Pick(swapped: true)), $"{kind}：分支写反了方向，行为相同");
            check.True(!proof.Agrees(Pick(), Pick(logged: 2)), $"反例：{kind}的一路上实参不同");
            check.True(!proof.Agrees(Pick(), Pick(read: other)), $"反例：{kind}返回别的字段");
            check.True(!proof.Agrees(Pick(), Pick(early: true)), $"反例：{kind}在调用之前就读了字段");
            ManagedBody Loop() => new(method, [new(0, [new ManagedJump(0, new(0x10, []))]), new(0x10, [Log(Number(1)), new ManagedBranch(5, new ComparisonValue(Cond.Eq, Read(field), Number(0), e.Bool), new(0x10, []), new(0x20, []))]), new(0x20, [new ManagedReturn(6, Number(0))])]);
            check.True(!proof.Agrees(Loop(), Loop()), $"{kind}有环时不比，不算相符");
        }
        Instantiated(check);
        Boxed(check);
    }

    /// <summary>两份都是同一个封闭实例的方法体：新建的数组、调用的泛型方法的类型实参不同就是不同的行为，不能因为都是引用类型、共用机器码就算相同。</summary>
    private static void Instantiated(Assertions check)
    {
        var e = CreateEnv();
        var owner = e.AddType(e.App, "App", "Factory", TypeAttributes.Public | TypeAttributes.Class);
        var bag = e.AddType(e.App, "App", "Bag", TypeAttributes.Public | TypeAttributes.Class);
        bag.GenericParameters = [new() { Name = "T", Position = 0, Attributes = 0 }];
        var (text, item) = (Env.Ref(e.AllTypes.Single(t => t.FullName == "System.String")), Env.Ref(e.Obj));
        var make = e.AddMethod(owner, "Make", MethodAttributes.Public | MethodAttributes.Static, item);
        make.GenericParameters = [new() { Name = "M", Position = 0, Attributes = 0 }];
        var build = Env.Ref(e.AddMethod(owner, "Build", MethodAttributes.Public | MethodAttributes.Static, item));
        var proof = new InlineProof(e.Types, build, _ => null, new InlineEvidence(e.Types, build, _ => null));
        var kept = Env.Local(1, item);
        ManagedBody Returns(ManagedValue value) => new(build, [new(0, [new ManagedAssignment(0, kept, value), new ManagedReturn(4, kept)])]);
        ManagedBody Array(TypeRef element) => Returns(new NewArrayValue(new ArrayRef(element, 1), new ConstantValue(4, e.Int32, 32)));
        ManagedBody Made(TypeRef argument) => Returns(new StaticCallValue(new(make, [], [argument]), item, 64, Inlined: false));
        check.True(proof.Agrees(Array(e.Int32), Array(e.Int32)) && proof.Agrees(Made(text), Made(text)), "同样的数组、同样的类型实参相符");
        check.True(!proof.Agrees(Array(e.Int32), Array(item)), "反例：一份新建 int[]，另一份新建 object[]");
        check.True(!proof.Agrees(Array(new DefinitionRef(bag, [e.Int32])), Array(new DefinitionRef(bag, [item]))), "反例：数组元素的类型实参不同");
        check.True(!proof.Agrees(Made(text), Made(item)), "反例：调用同一个泛型方法，类型实参不同");
    }

    /// <summary>T 的值经边上的复制放进 object 局部，写出时装箱；值类型的实例装箱之后不为空，和拿零值判断的不同。</summary>
    private static void Boxed(Assertions check)
    {
        var e = CreateEnv();
        var owner = e.AddType(e.App, "App", "Tester", TypeAttributes.Public | TypeAttributes.Class);
        var (wide, item) = ((TypeRef)e.Types.Int64, Env.Ref(e.Obj));
        var log = e.AddMethod(owner, "Log", MethodAttributes.Public | MethodAttributes.Static, e.Void, ("x", e.Int32));
        var method = e.AddMethod(owner, "Test", MethodAttributes.Public | MethodAttributes.Static, e.Void, ("found", e.Bool), ("value", item));
        method.GenericParameters = [new() { Name = "T", Position = 0, Attributes = 0 }];
        var open = MethodRef.Open(method);
        method.Parameters = [method.Parameters[0], new("value", open.MethodArguments[0], ParameterAttributes.None, null, false)];
        var closed = new MethodRef(method, [], [wide]);
        // h = found ? value : 空；if (h == 空) Log(1)。held 是局部的类型，value 是实参的类型。
        ManagedBody Test(MethodRef owned, TypeRef held, TypeRef value)
        {
            var h = new LocalValue(new Variable(Storage.Temp(1), 1), held, 64);
            ManagedValue nothing = new ConstantValue(0, held, 64);
            return new(owned, [new(0, [new ManagedBranch(0, new ArgumentValue(0, e.Bool, 8), new(0x10, [new(h, new ArgumentValue(1, value, 64))]), new(0x10, [new(h, nothing)]))]),
                new(0x10, [new ManagedBranch(0x10, new ComparisonValue(Cond.Eq, h, nothing, e.Bool), new(0x20, []), new(0x30, []))]),
                new(0x20, [new ManagedCall(0x20, new(Env.Ref(log), null, [new ConstantValue(1, e.Int32, 32)], false), null), new ManagedReturn(0x24, null)]), new(0x30, [new ManagedReturn(0x30, null)])]);
        }
        var proof = new InlineProof(e.Types, closed, _ => null, new InlineEvidence(e.Types, closed, _ => null));
        check.True(proof.Agrees(Test(closed, wide, wide), Test(closed, wide, wide)), "同样按值判零相符");
        check.True(!proof.Agrees(Test(closed, wide, wide), ManagedTypeMap.Instantiate(Test(open, item, open.MethodArguments[0]), closed, e.Types)), "反例：定义里装箱后判空，实例里按值判零");
    }
}
