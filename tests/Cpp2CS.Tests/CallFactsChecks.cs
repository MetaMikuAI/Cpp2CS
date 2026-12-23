using System.Reflection;
using Cpp2CS.Output;
using Cpp2CS.Ir;
using Cpp2CS.Pipeline;
using Cpp2CS.Recovery;
using Cpp2CS.Recovery.Inlining;

namespace Cpp2CS.Tests;

/// <summary>可重写方法判定：虚方法可覆盖，封闭类型与 final 方法不可覆盖，非虚方法不可覆盖。</summary>
internal static class CallFactsChecks
{
    public static void Run(Assertions check)
    {
        var owner = new TypeDef { Index = 0, Assembly = "Tests.dll", Namespace = "Tests", Name = "Owner", Token = 0,
            Attributes = TypeAttributes.Public, IsValueType = false, IsEnum = false };
        var sealedOwner = new TypeDef { Index = 1, Assembly = "Tests.dll", Namespace = "Tests", Name = "Sealed", Token = 0,
            Attributes = TypeAttributes.Public | TypeAttributes.Sealed, IsValueType = false, IsEnum = false };
        var virtualMethod = new MethodDef { Index = 0, Owner = owner, Name = "Virtual", Token = 0,
            Attributes = MethodAttributes.Public | MethodAttributes.Virtual, ImplAttributes = 0, Slot = 0 };
        var finalMethod = new MethodDef { Index = 1, Owner = owner, Name = "Final", Token = 0,
            Attributes = MethodAttributes.Public | MethodAttributes.Virtual | MethodAttributes.Final, ImplAttributes = 0, Slot = 1 };
        var sealedVirtual = new MethodDef { Index = 2, Owner = sealedOwner, Name = "Virtual", Token = 0,
            Attributes = MethodAttributes.Public | MethodAttributes.Virtual, ImplAttributes = 0, Slot = 0 };
        var plain = new MethodDef { Index = 3, Owner = owner, Name = "Plain", Token = 0,
            Attributes = MethodAttributes.Public, ImplAttributes = 0, Slot = -1 };
        check.True(virtualMethod.IsOverridable, "开放类型上的非 final 虚方法可重写");
        check.True(!finalMethod.IsOverridable, "final 虚方法不可重写");
        check.True(!sealedVirtual.IsOverridable, "封闭类型上的虚方法不可重写");
        check.True(!plain.IsOverridable, "非虚方法不可重写");

        sealedOwner.BaseType = new DefinitionRef(owner, []);
        sealedOwner.VTable = [new(sealedVirtual, [], [])];
        var caller = new MethodRef(sealedVirtual, [], []);
        var receiver = new ArgumentValue(0, new DefinitionRef(sealedOwner, []), 64);
        var direct = new ManagedInvocation(new(virtualMethod, [], []), receiver, [], false);
        check.True(BodyValidation.ChangesDirectDispatch(direct, caller), "非当前实例的基类直调不可改调已重写的槽");
        check.True(!BodyValidation.ChangesDirectDispatch(direct with { Virtual = true }, caller), "原本虚分派的调用保留重写实现");
        check.True(!BodyValidation.ChangesDirectDispatch(direct with { Receiver = receiver with { Index = -1 } }, caller),
            "当前实例的基类直调使用 call");
        var root = new TypeDef { Index = 2, Assembly = "Tests.dll", Namespace = "Tests", Name = "Root", Token = 0,
            Attributes = TypeAttributes.Public, IsValueType = false, IsEnum = false };
        var original = new MethodDef { Index = 4, Owner = root, Name = "Virtual", Token = 0,
            Attributes = MethodAttributes.Public | MethodAttributes.Virtual, ImplAttributes = 0, Slot = 0 };
        root.VTable = [new(original, [], [])];
        owner.BaseType = new DefinitionRef(root, []);
        var boxed = direct with { Receiver = new ArgumentValue(0, owner.BaseType, 64) };
        check.True(!BodyValidation.ChangesDirectDispatch(boxed, caller), "接收者静态类型为目标祖类时同号槽不代表重写");
        check.True(BodyValidation.ChangesDirectDispatch(direct with { Method = new(original, [], []) }, caller),
            "隔代继承仍须核对基类槽");
        sealedOwner.VTable = [direct.Method];
        check.True(!BodyValidation.ChangesDirectDispatch(direct, caller), "继承原实现的槽不改变目标");

        Forwarding(check, root, sealedOwner, direct, receiver);
        DispatchEmission(check);
        Publication(check);
    }

    private static void Publication(Assertions check)
    {
        var fixture = RuleCheckModel.Build(false);
        var emitter = new BodyEmitter(fixture.Skeleton, fixture.Types);
        var target = MethodRef.Open(fixture.Callers["Convert"]);
        ManagedBody Constant(ulong entry, ulong bits) => new(target,
            [new(entry, [new ManagedReturn(entry, new ConstantValue(bits, target.Method.ReturnType, 64))])]);
        var proof = Constant(0, 1);
        var same = Constant(4, 1);
        var local = new LocalValue(new Variable(Storage.Temp(0), 1), target.Method.ReturnType, 64);
        var different = new ManagedBody(target, [new(0, [
            new ManagedAssignment(0, local, new ConstantValue(1, target.Method.ReturnType, 64)),
            new ManagedReturn(4, local)])]);
        var argument = new ConstantValue(0, target.Method.Parameters[0].Type, 64);
        var call = new ManagedCall(0, new(target, null, [argument], false), null) { Inlined = true, ProofBody = proof };
        var caller = new ManagedBody(MethodRef.Open(fixture.Callers["CallRead"]), [new(0, [call, new ManagedReturn(4, null)])]);
        check.True(emitter.Check([caller, same, different], EmissionPolicy.Recovered).Count == 0, "内联核对使用待写出的完整体");
        var definitions = new Dictionary<MethodDef, ManagedBody>();
        bool Rejected() => emitter.RejectedTemplates(caller, definitions, b => b).SingleOrDefault() == proof;
        check.True(Rejected(), "缺少发布定义时拒绝内联");
        definitions[target.Method] = same;
        check.True(!Rejected(), "不同入口写出同体时允许内联");
        definitions[target.Method] = different;
        check.True(Rejected(), "同入口的不同语句不能因返回值相同而折回");
        GenericPublication(check);
        ConstrainedPublication(check);
        TemplateReplacement(check);
        NestedReplacement(check);
        TemplateSubstitution(check);
    }

    /// <summary>发布核对对每个模板的处理次序：原模板与发布体不同时换用发布体，仍不成立、不能作模板或缺少发布体时撤回。</summary>
    private static void TemplateReplacement(Assertions check)
    {
        var f = RuleCheckModel.Build(false);
        var target = MethodRef.Open(f.Callers["Convert"]);
        var caller = MethodRef.Open(f.Callers["CallRead"]);
        var zero = new ConstantValue(0, target.Method.Parameters[0].Type, 64);
        var nothing = new ConstantValue(0, caller.Method.Parameters[0].Type, 64);
        ManagedBody Returns(ulong bits) => new(target, [new(0, [new ManagedReturn(0, new ConstantValue(bits, target.Method.ReturnType, 64))])]);
        ManagedBody Calls(ManagedBody? template) => new(caller, [new(0, [
            new ManagedCall(0, new(target, null, [zero], false), null) { Inlined = template is not null, ProofBody = template }, new ManagedReturn(4, null)])]);

        // 每次重证记录所给的模板；fold 决定重证后是否仍折回。
        (List<ReplacedTemplate> Given, ManagedBody Final) Run(Func<int, ManagedBody?> definition, Func<ReplacedTemplate, bool> fold, bool breaks = false)
        {
            var emitter = new BodyEmitter(f.Skeleton, f.Types);
            var given = new List<ReplacedTemplate>();
            // 发布体已是源码形态，不再整理。
            var publication = new InlinePublication(f.Types, b => given.Any(g => ReferenceEquals(g.Published, b)) ? Returns(99) : b, (result, templates) =>
            {
                var template = templates.Values.Single();
                given.Add(template);
                if (breaks && template.Published is not null) return result with { Body = null };
                return result with { Body = Calls(fold(template) ? template.Published ?? template.Proof : null) };
            });
            var current = new MethodRecoveryResult(caller, 0, Calls(Returns(1)), []);
            for (var round = 0; round < 8; round++)
            {
                var results = definition(round) is { } body ? new[] { current, new MethodRecoveryResult(target, 0, body, []) } : [current];
                if (emitter.Check(results.Select(r => r.Body!), EmissionPolicy.Recovered).Count != 0) throw new InvalidOperationException("用例的方法体不能写出");
                var recovered = new Dictionary<MethodDef, MethodRecoveryResult>();
                if (!publication.Retry(results, emitter, [], recovered)) return (given, current.Body!);
                current = recovered[caller.Method];
            }
            throw new InvalidOperationException("发布核对没有终止");
        }
        bool Folded(ManagedBody body) => body.Blocks[0].Statements[0] is ManagedCall { ProofBody: not null };

        var equal = Returns(1);
        check.True(Run(_ => equal, _ => true) is { Given.Count: 0 } same && Folded(same.Final), "模板与发布体相同时不重证");
        var published = Returns(2);
        var replaced = Run(_ => published, _ => true);
        check.True(replaced.Given is [{ Published: { } used }] && used.Blocks[0].Statements[0] is ManagedReturn { Value: ConstantValue { Bits: 2 } } && Folded(replaced.Final),
            "模板与发布体不同时以发布体为模板重证，成立后保留折回");
        check.True(Run(_ => published, _ => false) is { Given: [{ Published: not null }] } failed && !Folded(failed.Final),
            "以发布体证不成立时不折回，也不再重证");
        var later = Returns(3);
        check.True(Run(round => round == 0 ? published : later, t => t.Published is not null) is { Given: [{ Published: not null }, { Published: null }] } stale && !Folded(stale.Final),
            "换用之后发布体又变化，按新的发布体核对不过时撤回");
        check.True(Run(_ => null, t => t.Published is not null) is { Given: [{ Published: null }] } missing && !Folded(missing.Final), "没有发布体时直接撤回");
        var stuck = false;
        try { Run(_ => null, _ => true); }
        catch (InvalidOperationException e) { stuck = e.Message.Contains("已撤回的模板", StringComparison.Ordinal); }
        check.True(stuck, "撤回后仍使用同一模板是内部错误，不能无限重证");

        // 发布体里还有折回的调用：内层执行的是另一个发布的定义，没有在这组实参上核对过。
        ManagedBody Nested(bool folded) => new(target, [new(0, [
            new ManagedCall(0, new(caller, null, [nothing], false), null) { Inlined = folded, ProofBody = folded ? Calls(null) : null },
            new ManagedReturn(4, new ConstantValue(2, target.Method.ReturnType, 64))])]);
        var (folding, calling) = (Nested(true), Nested(false));
        check.True(Run(_ => folding, t => t.Published is not null) is { Given: [{ Published: null }] } nested && !Folded(nested.Final), "发布体里还有折回的调用时不作模板，直接撤回");
        check.True(Run(_ => calling, t => t.Published is not null) is { Given: [{ Published: not null }] } real && Folded(real.Final), "发布体里是原生代码本来的调用时可以作模板");
        // 换用之后恢复中断：退到撤回，仍有方法体。
        var interrupted = Run(_ => published, _ => false, breaks: true);
        check.True(interrupted.Given is [{ Published: not null }, { Published: null }] && !Folded(interrupted.Final), "换用发布体后恢复中断时退到撤回，保留方法体");
    }

    /// <summary>
    /// 发布的定义里还有折回的调用：里面那个方法也换用它发布的定义（泛型的按同一组实参代入）时可以作模板；那个方法没有发布，或正是调用方自己时不行。
    /// </summary>
    private static void NestedReplacement(Assertions check)
    {
        foreach (var (name, inner, recursive, generic) in new[] { ("里面的方法也发布了", true, false, false), ("里面的方法没有发布", false, false, false), ("里面调用的是调用方自己", true, true, false),
            ("都是泛型方法", true, false, true), ("都是泛型方法，里面的没有发布", false, false, true) })
        {
            var f = RuleCheckModel.Build(false);
            if (generic) foreach (var method in new[] { "Convert", "Store" }) f.Callers[method].GenericParameters = [new() { Name = "U", Position = 0, Attributes = 0 }];
            // 定义写在类型形参上，折回的调用与模板都带实参。
            MethodRef Closed(string method) => new(f.Callers[method], [], generic ? [f.Types.Int32] : []);
            var (caller, middle, leaf) = (MethodRef.Open(f.Callers["CallRead"]), Closed("Convert"), Closed("Store"));
            var (middleDefinition, leafDefinition) = (MethodRef.Open(middle.Method), MethodRef.Open(leaf.Method));
            var called = generic ? new MethodRef(leaf.Method, [], middleDefinition.MethodArguments) : leaf;
            var skeleton = new Skeleton(f.Model, f.Types);
            ManagedValue[] Zeros(MethodRef method) => method.Method.Parameters.Select(p => (ManagedValue)new ConstantValue(0, p.Type, p.Name == "index" ? 32 : 64)).ToArray();
            ManagedCall Folds(MethodRef method, ManagedBody template) => new(0, new(method, null, Zeros(method), false), null) { Inlined = true, ProofBody = template };
            ManagedBody Leaf(int extra, MethodRef? owner = null) => new(owner ?? leaf, [new(0, [.. Enumerable.Range(0, extra).Select(i => new ManagedAssignment(1, new LocalValue(new Variable(Storage.Temp(i), 1), f.Types.Int32, 32), new ConstantValue(1, f.Types.Int32, 32))), new ManagedReturn(4, null)])]);
            ManagedBody Middle(ulong bits, MethodRef? inside, ManagedBody? template) => new(inside is null ? middle : middleDefinition, [new(0, [.. inside is { } target ? new[] { Folds(target, template!) } : [], new ManagedReturn(4, new ConstantValue(bits, middle.Method.ReturnType, 64))])]);
            ManagedBody Caller(ManagedBody template) => new(caller, [new(0, [Folds(middle, template), new ManagedReturn(4, null)])]);

            var emitter = new BodyEmitter(skeleton, f.Types);
            var published = Middle(2, recursive ? caller : called, recursive ? new(caller, [new(0, [new ManagedReturn(0, null)])]) : Leaf(1, called));
            var results = new List<MethodRecoveryResult> { new(caller, 0, Caller(Middle(1, null, null)), []), new(middleDefinition, 0, published, []) };
            if (inner) results.Add(new(leafDefinition, 0, Leaf(1, leafDefinition), []));
            Dictionary<MethodRef, ReplacedTemplate>? given = null;
            var publication = new InlinePublication(f.Types, b => b, (result, templates) =>
            {
                if (result.Method == caller) given = new(templates);
                return result;
            });
            if (emitter.Check(results.Select(r => r.Body!), EmissionPolicy.Recovered) is { Count: > 0 } problems) throw new InvalidOperationException("用例的方法体不能写出：" + string.Join("；", problems.Values));
            publication.Retry([.. results], emitter, [], []);
            var usable = inner && !recursive;
            check.Equal(usable, given?[middle].Published is not null, $"发布的定义里折回了别的方法，{name}");
            // 两个模板同时对不上：换用外层的发布体时已经换好了里面那个，不能当成用它证过又不成立而撤回。
            if (usable)
            {
                Dictionary<MethodRef, ReplacedTemplate>? both = null;
                var pair = new InlinePublication(f.Types, b => b, (result, templates) =>
                {
                    if (result.Method == caller) both = new(templates);
                    return result;
                });
                results[0] = results[0] with { Body = new(caller, [new(0, [Folds(middle, Middle(1, null, null)), Folds(leaf, Leaf(0)), new ManagedReturn(4, null)])]) };
                var fresh = new BodyEmitter(skeleton, f.Types);
                if (fresh.Check(results.Select(r => r.Body!), EmissionPolicy.Recovered).Count > 0) throw new InvalidOperationException("用例的方法体不能写出");
                pair.Retry([.. results], fresh, [], []);
                check.True(both![middle].Published is not null && both[leaf].Published is not null, "里外两个模板同一轮换用发布体，都还没有证过");
            }
            if (usable) check.True(given!.TryGetValue(leaf, out var nested) && nested.Published is { Blocks: [{ Statements.Count: 2 }] }, "展开里面的调用时用它发布的定义");
        }
    }

    /// <summary>对类型形参的类型测试与转换写出时带拆箱：代入值类型后方法体看不到这一步，不作模板；代入引用类型时没有差别。</summary>
    private static void TemplateSubstitution(Assertions check)
    {
        var f = RuleCheckModel.Build(false);
        var method = f.Callers["Store"];
        method.GenericParameters = [new() { Name = "U", Position = 0, Attributes = 0 }];
        var open = MethodRef.Open(method);
        var u = open.MethodArguments[0];
        method.Parameters = [new("value", f.Types.Object, 0, null, false)];
        var argument = new ArgumentValue(0, f.Types.Object, 64);
        ManagedBody Returns(ManagedValue value) => new(open, [new(0, [new ManagedReturn(0, value)])]);
        bool Usable(ManagedBody definition, TypeRef type) => InlinePublication.Template(definition, new(method, [], [type]), f.Types) is not null;
        foreach (var (name, value) in new (string, ManagedValue)[] { ("类型测试", new IsInstValue(argument, u)), ("转换", new CheckedCastValue(argument, u)) })
        {
            check.True(!Usable(Returns(value), f.Types.Int32), $"对类型形参的{name}代入值类型后不作模板");
            check.True(Usable(Returns(value), f.Types.String), $"对类型形参的{name}代入引用类型后可以作模板");
        }
        check.True(Usable(Returns(new IsInstValue(argument, f.Types.Int32, f.Types.Object)), f.Types.Int32), "结果是装箱对象的类型测试没有额外拆箱，可以作模板");
        check.True(Usable(Returns(argument), f.Types.Int32), "没有类型测试与转换时可以作模板");
        var written = new ManagedBody(open, [new(0, [new ManagedStore(0, new ArrayElementValue(new CheckedCastValue(argument, u),
            new ConstantValue(0, f.Types.Int32, 32), f.Types.Int32, 32), new ConstantValue(1, f.Types.Int32, 32)), new ManagedReturn(4, null)])]);
        check.True(!Usable(written, f.Types.Int32), "写入位置里的转换同样检查");
    }

    /// <summary>定义体里经类型形参约束的调用，与值类型实例的模板里对它自己实现的直接调用是同一次调用；其余写法不同就是不同的调用。</summary>
    private static void ConstrainedPublication(Assertions check)
    {
        var f = RuleCheckModel.Build(false, dispatch: true);
        var types = f.Types;
        var method = f.Callers["Store"];
        method.GenericParameters = [new() { Name = "U", Position = 0, Attributes = 0 }];
        var open = MethodRef.Open(method);
        var u = open.MethodArguments[0];
        method.Parameters = [new("value", new ByRefRef(u), 0, null, false)];
        var declared = ((DefinitionRef)types.Object).Definition.VTable[0]!;
        var number = ((DefinitionRef)types.Int32).Definition;
        // 实现写成显式实现：虚表里是另一个名字的方法，与声明同名的那个只是普通方法。
        var namesake = number.VTable[0]!;
        var implemented = new MethodRef(new MethodDef { Index = f.Model.Methods.Count, Owner = number, Name = "Root.Virtual", Token = 0,
            Attributes = MethodAttributes.Public | MethodAttributes.Virtual, ImplAttributes = 0, Slot = 0, ReturnType = declared.Method.ReturnType }, [], []);
        number.Methods = [.. number.Methods, implemented.Method];
        number.VTable = [implemented];
        ((List<MethodDef>)f.Model.Methods).Add(implemented.Method);
        // 没有自己重写、槽里是基类实现的值类型。
        ((DefinitionRef)f.HolderStruct).Definition.VTable = [declared];
        var skeleton = new Skeleton(f.Model, types);
        ManagedBody Calls(MethodRef owner, MethodRef target, bool constrained)
        {
            var type = owner.MethodArguments[0];
            var receiver = new ArgumentValue(0, new ByRefRef(type), 64);
            return new(owner, [new(0, [new ManagedCall(0, new(target, receiver, [], constrained) { Constraint = constrained ? type : null }, null), new ManagedReturn(4, null)])]);
        }
        MethodRef Closed(TypeRef type) => new(method, [], [type]);
        bool Accepted(TypeRef type, ManagedBody template, ManagedBody definition)
        {
            var emitter = new BodyEmitter(skeleton, types);
            var local = new LocalValue(new Variable(Storage.Temp(0), 1), type, types.ValueWidth(type));
            var caller = new ManagedBody(MethodRef.Open(f.Callers["CallRead"]), [new(0, [new ManagedAssignment(0, local, type.Equals(types.Int32) ? new ConstantValue(0, type, 32) : new ComposedValue(type, [])),
                new ManagedCall(1, new(Closed(type), null, [new AddressValue(local)], false), null) { Inlined = true, ProofBody = template }, new ManagedReturn(4, null)])]);
            if (emitter.Check([caller, definition], EmissionPolicy.Recovered).Values.FirstOrDefault() is { } problem) throw new InvalidOperationException("用例的方法体不能写出 " + problem.Message);
            return !emitter.RejectedTemplates(caller, new Dictionary<MethodDef, ManagedBody> { [method] = definition }, b => b, InlinePublication.Direct).Any();
        }
        var published = Calls(open, declared, constrained: true);
        var integer = Closed(types.Int32);
        check.True(Accepted(types.Int32, Calls(integer, implemented, constrained: false), published), "值类型自己实现时，受约束调用与直接调用是同一次调用");
        check.True(!Accepted(types.Int32, Calls(integer, namesake, constrained: false), published), "反例：直接调用的是同名而不是实现的方法");
        check.True(!Accepted(f.HolderStruct, Calls(Closed(f.HolderStruct), new(f.Read, [], []), constrained: false), published), "反例：值类型没有自己的实现，受约束调用要装箱");
        foreach (var (kept, name) in new[] { (published, "类型形参"), (Calls(Closed(types.String), declared, constrained: true), "引用类型"), (Calls(Closed(f.HolderStruct), declared, constrained: true), "没有自己实现的值类型") })
            check.True(ReferenceEquals(InlinePublication.Direct(kept), kept), $"反例：约束是{name}时保持原样");
        // 泛型方法的实参一并带上：不同的实参是不同的调用。
        foreach (var target in new[] { declared.Method, implemented.Method }) target.GenericParameters = [new() { Name = "V", Position = 0, Attributes = 0 }];
        skeleton = new Skeleton(f.Model, types);
        var generic = Calls(open, new(declared.Method, [], [types.Int64]), constrained: true);
        check.True(Accepted(types.Int32, Calls(integer, new(implemented.Method, [], [types.Int64]), constrained: false), generic)
            && !Accepted(types.Int32, Calls(integer, new(implemented.Method, [], [types.Boolean]), constrained: false), generic), "反例：泛型方法的实参不同");
    }

    private static void GenericPublication(Assertions check)
    {
        var f = RuleCheckModel.Build(false);
        var method = f.Callers["Store"];
        method.GenericParameters = [new() { Name = "U", Position = 0, Attributes = 0 }];
        var open = MethodRef.Open(method);
        var u = open.MethodArguments[0];
        method.Parameters = [new("array", new ArrayRef(u, 1), 0, null, false), new("value", u, 0, null, false)];
        var skeleton = new Skeleton(f.Model, f.Types);
        var emitter = new BodyEmitter(skeleton, f.Types);
        var closed = new MethodRef(method, [], [f.Types.Boolean]);
        ConstantValue Index(ulong index) => new(index, f.Types.Int32, 32);
        ManagedBody Stores(MethodRef owner, ulong first, ulong second)
        {
            var type = owner.MethodArguments[0];
            var array = new ArgumentValue(0, new ArrayRef(type, 1), 64);
            var value = new ArgumentValue(1, type, f.Types.ValueWidth(type));
            ManagedStore Store(ulong at, ulong index) =>
                new(at, new ArrayElementValue(array, Index(index), type, value.Width), value);
            return new(owner, [new(0, [Store(0, first), Store(4, second), new ManagedReturn(8, null)])]);
        }
        var template = Stores(closed, 0, 1);
        var published = Stores(open, 0, 1);
        var reordered = Stores(open, 1, 0);
        var args = new ManagedValue[] { new NewArrayValue(new ArrayRef(f.Types.Boolean, 1), Index(2)),
            new ConstantValue(1, f.Types.Boolean, 8) };
        var call = new ManagedCall(0, new(closed, null, args, false), null) { Inlined = true, ProofBody = template };
        var caller = new ManagedBody(MethodRef.Open(f.Callers["CallRead"]), [new(0, [call, new ManagedReturn(4, null)])]);
        var problems = emitter.Check([caller, published, reordered], EmissionPolicy.Recovered);
        check.True(problems.Count == 0, "开放定义与调用点都能写出 " + string.Join("、", problems.Values.Select(p => p.Message)));
        check.True(!emitter.BuildInstance(published).Instructions.Select(i => i.OpCode)
            .SequenceEqual(emitter.BuildInstance(template).Instructions.Select(i => i.OpCode)), "开放与封闭数组写入确实使用不同编码");
        var definitions = new Dictionary<MethodDef, ManagedBody> { [method] = published };
        check.True(!emitter.RejectedTemplates(caller, definitions, b => b).Any(), "相同语句仅写出编码不同仍可折回");
        definitions[method] = reordered;
        check.True(emitter.RejectedTemplates(caller, definitions, b => b).SingleOrDefault() == template, "数组写入先后不同拒绝折回");

        method.Owner.GenericParameters = [new() { Name = "T", Position = 0, Attributes = 0 }];
        var both = MethodRef.Open(method);
        var t = both.TypeArguments[0];
        var typeAndMethod = new MethodRef(method, [f.Types.Int32], [new ArrayRef(t, 1)]);
        var parameters = new ManagedBody(both, [new(0, [
            new ManagedReturn(0, new ArgumentValue(0, new ArrayRef(u, 1), 64))])]);
        var instance = ManagedTypeMap.Instantiate(parameters, typeAndMethod, f.Types);
        check.True(instance.Method == typeAndMethod && instance.Blocks[0].Statements[0] is ManagedReturn
            { Value.Type: ArrayRef { Element: ArrayRef { Element: var actual } } } && actual.Equals(t),
            "类和方法形参分开代入，实参中的调用方形参不再代入");
    }

    private static void DispatchEmission(Assertions check)
    {
        var fixture = RuleCheckModel.Build(false, dispatch: true);
        var types = fixture.Types;
        var caller = MethodRef.Open(fixture.Callers["CallRead"]);
        var parent = ((DefinitionRef)fixture.HolderClass).Definition;
        var child = caller.Method.Owner;
        var root = ((DefinitionRef)types.Object).Definition;
        var emitter = new BodyEmitter(fixture.Skeleton, types);
        ManagedValue Widen(TypeDef actual) => new CheckedCastValue(
            new NewObjectValue(MethodRef.Open(actual.Methods.Single(m => m.Name == ".ctor")), []), types.Object);
        ManagedBody Direct(ManagedValue receiver, TypeDef owner) => new(caller,
            [new(0, [new ManagedCall(0, new(owner.VTable[0]!, receiver, [], false), null), new ManagedReturn(4, null)])]);
        bool Preserves(ManagedBody body, TypeDef actual)
        {
            if (emitter.Check([body]).TryGetValue(body, out var problem))
                return problem.Kind == EmissionProblemKind.Unsupported && problem.Message.Contains("基类直调");
            var call = emitter.BuildInstance(body).Instructions.Single(i => i.OpCode.Code is Mono.Cecil.Cil.Code.Callvirt or Mono.Cecil.Cil.Code.Call);
            var target = ((ManagedCall)body.Blocks[0].Statements[0]).Invocation.Method;
            return call.Operand is Mono.Cecil.MethodReference invoked && invoked.FullName == fixture.Skeleton.Method(target.Method).FullName
                && (call.OpCode.Code == Mono.Cecil.Cil.Code.Call || actual.VTable[target.Method.Slot] == target);
        }
        var exact = Direct(Widen(parent), parent);
        check.True(emitter.Check([exact]).Count == 0 && Preserves(exact, parent), "向上转换后仍命中原槽实现时可写出");
        check.True(Preserves(Direct(Widen(child), parent), child), "祖类引用持有重写该槽的子类时不得把基类直调改派");
        var boxed = new BoxValue(new ConstantValue(1, types.Int32, 32), types.Int32, types.Object);
        check.True(Preserves(Direct(boxed, root), ((DefinitionRef)types.Int32).Definition), "装箱后的对象引用不能掩盖值类型对目标槽的重写");
        var local = new LocalValue(new Variable(Storage.Temp(0), 1), types.Object, 64);
        ManagedBody ThroughLocal(ManagedValue source) => new(caller,
            [new(0, [new ManagedAssignment(0, local, source), .. Direct(local, parent).Blocks[0].Statements])]);
        check.True(Preserves(ThroughLocal(Widen(child)), child), "局部复制不能丢失子类的重写");
        check.True(emitter.Check([ThroughLocal(Widen(parent))]).Count == 0, "局部复制保留已知的目标实现");

        // 开放类型上的非 final 虚方法若接收者来源不是精确实例且类型未封闭，直接调用不得悄悄升级为 callvirt。
        var openParam = new ArgumentValue(0, fixture.HolderClass, 64);
        var unsealedCall = Direct(openParam, parent);
        check.True(emitter.Check([unsealedCall]).TryGetValue(unsealedCall, out var unsealedProblem)
            && unsealedProblem.Kind == EmissionProblemKind.Unsupported && unsealedProblem.Message.Contains("基类直调"),
            "未封闭参数接收者上的直接虚调用不得悄悄升级为 callvirt");
        var rootOpenCall = Direct(new ArgumentValue(0, types.Object, 64), root);
        check.True(emitter.Check([rootOpenCall]).TryGetValue(rootOpenCall, out var rootOpenProblem)
            && rootOpenProblem.Kind == EmissionProblemKind.Unsupported && rootOpenProblem.Message.Contains("基类直调"),
            "开放根类型参数上的直接虚调用不得悄悄升级为 callvirt");
        var nullOnlyCall = Direct(new ConstantValue(0, fixture.HolderClass, 64), parent);
        check.True(emitter.Check([nullOnlyCall]).TryGetValue(nullOnlyCall, out var nullOnlyProblem)
            && nullOnlyProblem.Kind == EmissionProblemKind.Unsupported && nullOnlyProblem.Message.Contains("基类直调"),
            "仅空常量接收者上的直接虚调用不得升级为 callvirt");
        var sealedType = new TypeDef
        {
            Index = fixture.Model.Types.Count, Assembly = parent.Assembly, Namespace = parent.Namespace, Name = "SealedPeer",
            Token = 0x020000fe, Attributes = TypeAttributes.Public | TypeAttributes.Sealed, IsValueType = false, IsEnum = false,
            BaseType = fixture.HolderClass, VTable = parent.VTable,
        };
        var sealedArgCall = Direct(new ArgumentValue(0, new DefinitionRef(sealedType, []), 64), parent);
        check.True(emitter.Check([sealedArgCall]).Count == 0, "封闭类接收者且虚表槽命中目标时允许升级为 callvirt");
    }

    private static void Forwarding(Assertions check, TypeDef consumer, TypeDef owner, ManagedInvocation direct, ArgumentValue receiver)
    {
        var types = RuleCheckModel.Build(false).Types;
        var nullCtor = new MethodRef(types.Corlib("System.NullReferenceException").Definition.Methods.Single(m => m.Name == ".ctor" && m.Parameters.Count == 0), [], []);
        var guard = new ManagedCheck(0, new ComparisonValue(Cond.Eq, receiver, new ConstantValue(0, receiver.Type, 64), types.Boolean), nullCtor);
        var caller = new MethodRef(new MethodDef { Index = 5, Owner = consumer, Name = "Use", Token = 0,
            Attributes = MethodAttributes.Public | MethodAttributes.Static, ImplAttributes = 0, Slot = -1 }, [], []);
        MethodDef Wrapper(int index, MethodAttributes access = MethodAttributes.Public) => new()
        {
            Index = index, Owner = owner, Name = $"Forward{index}", Token = 0, Attributes = access, ImplAttributes = 0, Slot = -1,
            ReturnType = direct.Method.Method.ReturnType, Parameters = direct.Method.Method.Parameters,
        };
        var local = new LocalValue(new Variable(Storage.Temp(0), 1), receiver.Type, 64);
        var self = receiver with { Index = -1 };
        var first = receiver with { Index = 0 };
        var second = receiver with { Index = 1 };
        TemplateResult Recover(ManagedInvocation forwarded, ManagedValue? returned, bool duplicate = false, bool extra = false,
            bool guarded = true, bool accessible = true, bool pending = false)
        {
            var method = Wrapper(6, accessible ? MethodAttributes.Public : MethodAttributes.Private);
            owner.Methods = duplicate ? [method, Wrapper(7)] : [method];
            caller.Method.ReturnType = method.ReturnType;
            caller.Method.Parameters = [new("receiver", receiver.Type, 0, null, false), .. method.Parameters];
            var input = method.Parameters.Select((p, i) => new ArgumentValue(i + 1, p.Type, 64)).ToArray();
            var result = ManagedTypes.IsVoid(method.ReturnType) ? null : local;
            var call = new ManagedCall(4, direct with { Arguments = input }, result)
                { Pending = pending ? new PendingAccess(4, "待证调用", false) : null };
            var body = new ManagedBody(caller, [new ManagedBlock(0, [.. guarded ? new[] { guard } : [], call, new ManagedReturn(8, result)])]);
            MethodRecoveryResult? Summary(MethodRef requested)
            {
                if (!owner.Methods.Contains(requested.Method)) return null;
                var template = new ManagedCall(4, forwarded, result);
                var copy = local with { Variable = new Variable(Storage.Temp(1), 1) };
                return new(requested, 0, new ManagedBody(requested,
                [
                    new(0, [new ManagedJump(0, new(4, []))]),
                    new(4, [.. extra ? new[] { template } : [], template,
                        .. returned is null ? Array.Empty<ManagedStatement>() : [new ManagedAssignment(8, copy, returned)],
                        new ManagedReturn(12, returned is null ? null : copy)]),
                ]), []);
            }
            return new InlineProof(types, caller, Summary, new(types, caller, Summary)).Run(body, new Dictionary<Variable, PendingConstruction>(), 2);
        }
        static ManagedCall Remaining(TemplateResult result) => result.Body.Blocks.SelectMany(b => b.Statements).OfType<ManagedCall>().Single();
        var simple = direct with { Receiver = self };
        check.True(Remaining(Recover(simple, null)) is { Inlined: true, Invocation.Method.Method.IsVirtual: false },
            "跨透明跳转的无参基类直调可证成转发");
        check.True(!Remaining(Recover(simple, null, guarded: false)).Inlined, "不得引入额外的空引用异常");
        check.True(!Remaining(Recover(simple, null, accessible: false)).Inlined, "不可访问的实例方法不能转发");
        check.True(!Remaining(Recover(simple, null, extra: true)).Inlined, "额外调用不可消去");
        var ambiguous = Recover(simple, null, duplicate: true, pending: true);
        check.True(!Remaining(ambiguous).Inlined && ambiguous.Rules.Any(r => r.Status == RewriteStatus.Conflict),
            "两个等效转发候选保留歧义，待证访问不能提前选定");
        direct.Method.Method.ReturnType = receiver.Type;
        direct.Method.Method.Parameters = [new("first", receiver.Type, 0, null, false), new("second", receiver.Type, 0, null, false)];
        var args = simple with { Arguments = [first, second] };
        check.True(Remaining(Recover(args, local)).Inlined, "按序转发且通过局部复制返回结果");
        check.True(!Remaining(Recover(args with { Receiver = first }, local)).Inlined, "转发不可更换接收者");
        check.True(!Remaining(Recover(args with { Virtual = true }, local)).Inlined, "虚调用不能证明基类直调");
        check.True(!Remaining(Recover(args with { Arguments = [second, first] }, local)).Inlined, "转发不可交换同类型参数");
        check.True(!Remaining(Recover(args, first)).Inlined, "转发不可更换返回值");
    }
}
