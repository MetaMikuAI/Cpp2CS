using System.Reflection;
using Cpp2CS.Output;
using Cpp2CS.Ir;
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
        var different = Constant(0, 2);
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
        check.True(Rejected(), "入口相同而常量不同时拒绝内联");

        using var module = Mono.Cecil.ModuleDefinition.CreateModule("Tests", Mono.Cecil.ModuleKind.Dll);
        var owner = new Mono.Cecil.TypeDefinition("Tests", "Container", Mono.Cecil.TypeAttributes.Public);
        module.Types.Add(owner);
        owner.GenericParameters.Add(new("T", owner));
        var method = new Mono.Cecil.MethodDefinition("Read", Mono.Cecil.MethodAttributes.Static, module.TypeSystem.Void);
        owner.Methods.Add(method);
        method.GenericParameters.Add(new("U", method));
        var instance = new Mono.Cecil.GenericInstanceType(owner);
        instance.GenericArguments.Add(module.TypeSystem.Int32);
        var reference = new Mono.Cecil.GenericInstanceMethod(new Mono.Cecil.MethodReference("Read", module.TypeSystem.Void, instance));
        reference.GenericArguments.Add(module.TypeSystem.String);
        Mono.Cecil.Cil.MethodBody Locals(Mono.Cecil.TypeReference first, Mono.Cecil.TypeReference second)
        {
            var body = new Mono.Cecil.Cil.MethodBody(method);
            body.Variables.Add(new(first));
            body.Variables.Add(new(new Mono.Cecil.ArrayType(second)));
            body.Instructions.Add(Mono.Cecil.Cil.Instruction.Create(Mono.Cecil.Cil.OpCodes.Ret));
            return body;
        }
        var open = Locals(owner.GenericParameters[0], method.GenericParameters[0]);
        var closed = CilBodyFingerprint.Describe(method, open, reference);
        check.True(closed.SequenceEqual(CilBodyFingerprint.Describe(method, Locals(module.TypeSystem.Int32, module.TypeSystem.String))),
            "声明类型和方法的同位置形参分别代入，数组元素也代入");
        check.True(!closed.SequenceEqual(CilBodyFingerprint.Describe(method, Locals(module.TypeSystem.String, module.TypeSystem.Int32))),
            "形参种类不同不能混用实参");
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
