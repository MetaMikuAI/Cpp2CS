using System.Reflection;
using Cpp2CS.Contracts;
using Cpp2CS.Ir;
using Cpp2CS.Machine.Flow;
using Cpp2CS.Model;
using Cpp2CS.Recovery;
using Cpp2CS.Recovery.Calls;

namespace Cpp2CS.Tests;

/// <summary>同址登记的方法里，调用方的程序集沿引用到不了的不是被调方：代码提到别的程序集里的定义，元数据里就有对它的引用。</summary>
internal static class AssemblyReachChecks
{
    public static void Run(Assertions check)
    {
        const ulong folded = 0x5000, single = 0x5100;
        const MethodAttributes shared = MethodAttributes.Public | MethodAttributes.Static;
        var f = new FoldedCallChecks.Fixture();
        uint token = 0x06000100;
        MethodDef Method(TypeDef owner, string name, TypeRef? returned = null) => f.AddMethod(owner, name, shared, returned ?? f.Void, token++, f.Param("value", f.Int32));
        TypeDef Type(string assembly, string name) => f.AddType(assembly, name, TypeAttributes.Public);
        var (low, middle, high) = (Type("Low.dll", "LowType"), Type("Middle.dll", "MiddleType"), Type("High.dll", "HighType"));
        var (lowCaller, highCaller) = (Method(low, "Caller"), Method(high, "Caller"));
        var generic = f.AddType("Low.dll", "Holder`1", TypeAttributes.Public);
        generic.GenericParameters = [new GenericParameterDef { Name = "T", Position = 0, Attributes = 0 }];
        var genericCaller = Method(generic, "Caller");
        var (inLow, inMiddle, inHigh, wide) = (Method(low, "Callee"), Method(middle, "Callee"), Method(high, "Callee"), Method(high, "Wide", f.Int64));
        AssemblyDef Named(string name) => f.Model.Assemblies.Single(a => a.Name == name);
        var facts = f.BuildFacts(new()
        {
            [folded] = [new(inLow, [], []), new(inMiddle, [], []), new(inHigh, [], []), new(wide, [], [])],
            [single] = [new(inHigh, [], [])],
        });
        MethodRef[] Candidates(MethodRef caller, ulong target, out CallShape shape)
        {
            var call = new Call(0x20, CallKind.Direct, Expr.C(target, 64)) { Sources = [facts.Abi.Convention.IntegerArguments[0]], Arguments = [Expr.C(0, 64)] };
            shape = new MethodEnvironment(caller, facts.Abi.Machine(caller, out _)!, new CallShapes(facts, facts.Abi, (_, _) => false)).Shape(call);
            return [.. shape.Candidates];
        }
        MethodRef Open(MethodDef method, params TypeRef[] arguments) => new(method, arguments, []);

        check.True(Candidates(Open(lowCaller), folded, out _).Length == 4, "引用信息不全时不据此排除候选");
        Named("mscorlib.dll").References = [];
        Named("Low.dll").References = [Named("mscorlib.dll")];
        Named("Middle.dll").References = [Named("Low.dll")];
        Named("High.dll").References = [Named("Middle.dll")];

        check.True(Candidates(Open(lowCaller), folded, out var only) is [var kept] && kept.Method == inLow && only is { IsFolded: true, Signature: not null },
            "下层程序集的方法不调用上层的同址方法；剩下一个也仍是折叠的候选，照样要核对");
        check.True(Candidates(Open(highCaller), folded, out _).Length == 4, "反例：上层的方法沿引用到得了的都留下，包括隔一层的");
        check.True(Candidates(Open(lowCaller), single, out var none).Length == 0 && none is { Signature: null, TargetProblem: not null }, "只登记了引用不到的方法时没有候选，留洞并写明原因");
        check.True(!Named("Middle.dll").CanReach(Named("High.dll")), "下层引用不到上层");
        Named("Low.dll").References = null;
        Named("Middle.dll").References = [Named("Low.dll")];
        check.True(Named("Middle.dll").CanReach(Named("High.dll")) && Candidates(Open(lowCaller), folded, out _).Length == 4, "反例：沿途有一个程序集没有引用信息时，不断定引用不到");
        Named("Low.dll").References = [Named("mscorlib.dll")];
        Named("Middle.dll").References = [Named("Low.dll")];
        // 恢复泛型定义时调用方的实参是开放的类型参数，真正的类型在入口的布局见证里。
        MethodRef Bound(TypeRef witness) => MethodRef.Open(genericCaller) is var open ? open with { TypeArguments = [((GenericParameterRef)open.TypeArguments[0]) with { Binding = new(NativeBindingKind.Aggregate, witness) }] } : open;
        foreach (var (form, instance) in new (string, Func<TypeRef, MethodRef>)[] { ("闭合的实例", t => Open(genericCaller, t)), ("开放的定义", Bound) })
        {
            check.True(Candidates(instance(new DefinitionRef(high, [])), folded, out _).Length == 4
                && Candidates(instance(new ArrayRef(new DefinitionRef(middle, []), 1)), folded, out _).Select(c => c.Method).SequenceEqual([inLow, inMiddle])
                && Candidates(instance(f.Int32), folded, out _) is [_], $"泛型实例的代码可以调用类型实参自己的方法，从实参的程序集出发也算：{form}");
            check.True(Candidates(instance(new DefinitionRef(high, [])), single, out var own) is [var sole] && sole.Method == inHigh && own.Signature is not null
                && Candidates(instance(new DefinitionRef(middle, [])), single, out _).Length == 0, $"只登记了实参自己的方法时照常认出，实参的程序集也引用不到时仍排除：{form}");
        }
        check.True(Candidates(MethodRef.Open(genericCaller), folded, out _).Length == 4 && Candidates(Open(genericCaller), folded, out _).Length == 4, "类型实参不知道是什么时不据此排除候选");
        // 排除之后只剩一个定义：不是泛型的没有别的实例，MethodInfo 传空也说得清；泛型的仍要由 MethodInfo 或接收者指名。
        var typed = f.AddMethod(low, "Typed", shared, f.Void, token++, f.Param("value", f.Int32));
        typed.GenericParameters = [new GenericParameterDef { Name = "T", Position = 0, Attributes = 0 }];
        CallBinding Remaining(MethodRef remaining, params MethodRef[] others)
        {
            var arguments = facts.Abi.Convention.IntegerArguments;
            var call = new Call(0x20, CallKind.Direct, Expr.C(folded, 64)) { Sources = [arguments[0], arguments[1]], Arguments = [Expr.C(7, 64), Expr.C(0, 64)] };
            FoldedCallChecks.AnalyzeFoldedMethodRefs(f, folded, [remaining, .. others.DefaultIfEmpty(new(inHigh, [], []))], lowCaller, [new Block(0) { End = 0x40, Statements = [call, new Return(0x24)] }], call, out var binding, out _, out _);
            return binding;
        }
        check.True(Remaining(new(inLow, [], [])) is { Method: { } plain } passed && plain.Method == inLow && passed.Rejections[CallShapes.OutOfReach] == 1, "排除后剩下的方法不是泛型时，不要求 MethodInfo 指名实例");
        check.True(Remaining(new(typed, [], [f.Int32])).Method is null, "反例：剩下的是泛型方法的一个实例，MethodInfo 来历不明时仍不认定");
        check.True(Remaining(new(inHigh, [], []), new MethodRef(wide, [], [])) is { Method: null } nothing && nothing.Reason.Contains("引用不到") && nothing.Rejections[CallShapes.OutOfReach] == 2, "候选全被排除时说明原因，并计入否决");

        // 入口登记的是共享实例，排除之后只剩它：调用的是另一个引用类型的实例时，仍按共享入口核对，不要求与登记的实例逐字相同。
        var clear = f.AddMethod(generic, "Clear", MethodAttributes.Public, f.Void, token++);
        var keep = f.AddMethod(low, "Keep", shared, f.Void, token++, f.Param("value", f.Object));
        keep.GenericParameters = [new GenericParameterDef { Name = "T", Position = 0, Attributes = 0 }];
        var holderInit = f.AddMethod(generic, ".ctor", MethodAttributes.Public | MethodAttributes.SpecialName | MethodAttributes.RTSpecialName, f.Void, token++);
        MethodRef? Shared(MethodRef registered, MethodRef? named, TypeRef? receiver)
        {
            var arguments = facts.Abi.Convention.IntegerArguments;
            var self = new Variable(arguments[0], 1);
            var allocate = new Call(0x10, CallKind.Direct, Expr.C(0, 64)) { Op = new RuntimeOp(OpKind.NewObject, receiver), Results = [arguments[0]], Defines = [self] };
            var construct = new Call(0x18, CallKind.Direct, Expr.C(single, 64)) { Sources = [arguments[0], arguments[1]], Arguments = [new Use(self, 64), Expr.C(0, 64)] };
            var call = new Call(0x20, CallKind.Direct, Expr.C(folded, 64)) { Sources = [arguments[0], arguments[1]], Arguments = [receiver is null ? Expr.C(0, 64) : new Use(self, 64), named is null ? new Load(new FrameAddress(-0x200), 64) : new Symbol(SymbolKind.Method, named)] };
            FoldedCallChecks.AnalyzeFoldedMethodRefs(f, folded, [registered, new(inHigh, [], [])], lowCaller, [new Block(0) { End = 0x40, Statements = [.. receiver is null ? [] : new Stmt[] { allocate, construct }, call, new Return(0x24)] }], call,
                out var binding, out _, out _, others: new() { [single] = [new(holderInit, [f.Object], [])] });
            return binding.Method;
        }
        var text = new DefinitionRef(low, []);
        check.True(Shared(new(clear, [f.Object], []), null, new DefinitionRef(generic, [text])) is { TypeArguments: [var held] } && held == text, "接收者是另一个引用类型的实例，由接收者定下实例");
        check.True(Shared(new(keep, [], [f.Object]), new(keep, [], [text]), null) is { MethodArguments: [var given] } && given == text, "MethodInfo 指名另一个引用类型的实例");

        // 被调方的类型实参由调用方给出，不说明它在哪个程序集里。
        var constructed = f.BuildFacts(new() { [folded] = [new(genericCaller, [new DefinitionRef(high, [])], [])] });
        check.True(constructed.Model.CanCall(ProgramModel.Origins(Open(lowCaller)), genericCaller), "反例：下层的泛型方法以上层的类型为实参登记时，定义仍在下层，不排除");
    }
}
