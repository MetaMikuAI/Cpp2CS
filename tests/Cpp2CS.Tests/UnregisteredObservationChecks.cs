using System.Reflection;
using System.Text.Json;
using Cpp2CS.Facts;
using Cpp2CS.Ir;
using Cpp2CS.Kernel.Callees;

namespace Cpp2CS.Tests;

/// <summary>未注册调用点在存在多条复制路径时的见证聚合。</summary>
internal static class UnregisteredObservationChecks
{
    public static void Run(Assertions check)
    {
        var owner = new TypeDef
        {
            Index = 0, Assembly = "Tests.dll", Namespace = "Tests", Name = "Holder", Token = 0x02000001,
            Attributes = TypeAttributes.Public, IsValueType = false, IsEnum = false,
        };
        MethodRef MakeMethod(int index, string name) => new(new MethodDef
        {
            Index = index, Owner = owner, Name = name, Token = (uint)(0x06000001 + index),
            Attributes = MethodAttributes.Public | MethodAttributes.Static, ImplAttributes = 0, Slot = -1,
        }, [], []);

        var m1 = MakeMethod(0, "First");
        var m2 = MakeMethod(1, "Second");
        var x1 = Storage.Gpr(1);
        var x2 = Storage.Gpr(2);
        var v1 = new Variable(x1, 1);
        var v2 = new Variable(x1, 2);
        var vPhi = new Variable(x1, 3);
        var vParam = new Variable(x1, 0);
        var definitions = new Dictionary<Variable, Expr>
        {
            [v1] = new Symbol(SymbolKind.Method, m1),
            [v2] = new Symbol(SymbolKind.Method, m2),
        };
        var phis = new Dictionary<Variable, Phi>
        {
            [vPhi] = new Phi(0x100, vPhi, [v1, vParam]),
        };
        Storage? RegOf(MethodRef m) => x1;

        Call MakeCall(Storage[] sources, Expr[] args) =>
            new(0x100, CallKind.Direct, Expr.C(0x200, 64)) { Sources = sources, Arguments = args };

        (Dictionary<Storage, MethodRef[]> Symbols, List<MethodRef> Positive) Observe(params Call[] calls)
        {
            var symbols = new Dictionary<Storage, MethodRef[]>();
            var positive = new List<MethodRef>();
            UnregisteredInference.ObserveSite(calls, definitions, phis, RegOf, symbols, positive);
            return (symbols, positive);
        }

        // 单份副本：与原行为一致，给出正见证和符号集。
        var single = Observe(MakeCall([x1], [new Use(v1, 64)]));
        check.True(single.Positive.SequenceEqual([m1]), "单份副本给出正见证");
        check.True(single.Symbols.TryGetValue(x1, out var ss) && ss.SequenceEqual([m1]), "单份副本记录符号");

        // 两份副本展开为同一个方法：给出一次正见证。
        var same = Observe(MakeCall([x1], [new Use(v1, 64)]), MakeCall([x1], [new Symbol(SymbolKind.Method, m1)]));
        check.True(same.Positive.SequenceEqual([m1]), "两份副本同方法给出正见证");
        check.True(same.Symbols.TryGetValue(x1, out var sm) && sm.SequenceEqual([m1]), "两份副本同方法符号去重");

        // 两份副本展开为不同方法：不给正见证，两者都进并集。
        var diff = Observe(MakeCall([x1], [new Use(v1, 64)]), MakeCall([x1], [new Use(v2, 64)]));
        check.Equal(0, diff.Positive.Count, "两份副本不同方法不给正见证");
        check.True(diff.Symbols.TryGetValue(x1, out var dm) && dm.ToHashSet().SetEquals([m1, m2]), "两份副本不同方法符号取并集");

        // 一份展开成方法、另一份展不开（常量或经 φ 合流）：不给正见证，已知方法仍进并集。
        var unexpanded = Observe(MakeCall([x1], [new Use(v1, 64)]), MakeCall([x1], [Expr.C(0, 64)]));
        check.Equal(0, unexpanded.Positive.Count, "含不可展开副本时不给正见证");
        check.True(unexpanded.Symbols.TryGetValue(x1, out var um) && um.SequenceEqual([m1]), "含不可展开副本时保留并集符号");

        var phiCopy = Observe(MakeCall([x1], [new Use(v1, 64)]), MakeCall([x1], [new Use(vPhi, 64)]));
        check.Equal(0, phiCopy.Positive.Count, "一份经 φ 展不开时不给正见证");
        check.True(phiCopy.Symbols.TryGetValue(x1, out var pm) && pm.SequenceEqual([m1]), "φ 副本仍保留符号");

        // 副本之间 Sources 不同（缺寄存器按展不开算），两种顺序都不给正见证，仍保留并集。
        var missingSecond = Observe(MakeCall([x1], [new Use(v1, 64)]), MakeCall([x2], [Expr.C(1, 64)]));
        check.Equal(0, missingSecond.Positive.Count, "第二份副本缺少寄存器时不给正见证");
        check.True(missingSecond.Symbols.TryGetValue(x1, out var ms) && ms.SequenceEqual([m1]), "第二份缺少寄存器仍保留第一份符号");

        var missingFirst = Observe(MakeCall([x2], [Expr.C(1, 64)]), MakeCall([x1], [new Use(v1, 64)]));
        check.Equal(0, missingFirst.Positive.Count, "第一份副本缺少寄存器时不给正见证");
        check.True(missingFirst.Symbols.TryGetValue(x1, out var mf) && mf.SequenceEqual([m1]), "第一份缺少寄存器仍保留第二份符号");

        CacheRoundTrip(check);
    }

    private static void CacheRoundTrip(Assertions check)
    {
        var gParam = new GenericParameterDef
        {
            Name = "TResponse", Position = 0, Attributes = GenericParameterAttributes.ReferenceTypeConstraint,
        };
        var valueTask = new TypeDef
        {
            Index = 0, Assembly = "Tests.dll", Namespace = "System.Threading.Tasks", Name = "ValueTask`1", Token = 0x02000001,
            Attributes = TypeAttributes.Public, IsValueType = true, IsEnum = false,
            GenericParameters = [new GenericParameterDef { Name = "T", Position = 0, Attributes = GenericParameterAttributes.None }],
        };
        var caller = new TypeDef
        {
            Index = 1, Assembly = "Tests.dll", Namespace = "Tests", Name = "Caller`1", Token = 0x02000002,
            Attributes = TypeAttributes.Public, IsValueType = false, IsEnum = false,
            GenericParameters = [gParam],
        };
        var int32 = new TypeDef
        {
            Index = 2, Assembly = "mscorlib.dll", Namespace = "System", Name = "Int32", Token = 0x02000003,
            Attributes = TypeAttributes.Public, IsValueType = true, IsEnum = false,
        };
        var getIsCompleted = new MethodDef
        {
            Index = 0, Owner = valueTask, Name = "get_IsCompleted", Token = 0x06000001,
            Attributes = MethodAttributes.Public, ImplAttributes = 0, Slot = -1,
        };
        var model = new ProgramModel
        {
            Image = null!,
            MetadataVersion = 31,
            Assemblies = [],
            Types = [valueTask, caller, int32],
            Methods = [getIsCompleted],
            Fields = [],
            RuntimeTypes = [],
            MethodSpecs = [],
            FieldRefs = [],
            StringLiterals = [],
            Code = new Dictionary<ulong, IReadOnlyList<CodeOwner>>(),
        };
        var tResponse = new GenericParameterRef("TResponse", false, 0)
        {
            Parameter = gParam,
            Binding = new NativeBinding(NativeBindingKind.Reference),
        };
        var owners = new Dictionary<GenericParameterDef, (int Owner, int Position, bool IsMethod)>(ReferenceEqualityComparer.Instance)
        {
            [gParam] = (1, 0, false),
        };
        var openMethod = new MethodRef(getIsCompleted, [tResponse], [new ArrayRef(new DefinitionRef(int32, []), 1) { IsVector = false }]);
        var encoded = UnregisteredMethods.EncodeMethod(openMethod, owners);
        var json = JsonSerializer.Serialize(new UnregisteredMethods.CachedWitness(0x100, 0x104, 0, encoded));
        var decodedWitness = JsonSerializer.Deserialize<UnregisteredMethods.CachedWitness>(json)!;
        var decoded = UnregisteredMethods.DecodeMethod(decodedWitness.Spec!, model);
        check.True(decoded.Equals(openMethod), "缓存编解码保留开放泛型方法身份");
        check.True(decoded.TypeArguments[0] is GenericParameterRef dg && ReferenceEquals(dg.Parameter, gParam)
            && dg.Binding?.Kind == NativeBindingKind.Reference, "缓存编解码保留泛型参数约束与布局绑定");
        check.True(decoded.MethodArguments[0] is ArrayRef { Rank: 1, IsVector: false }, "缓存编解码保留非向量数组标记");

        // 旧格式 JSON 没有 Spec 字段时仍能正常反序列化。
        var legacy = JsonSerializer.Deserialize<UnregisteredMethods.CachedWitness>("{\"Caller\":16,\"Site\":20,\"Method\":7}")!;
        check.True(legacy.Spec is null && legacy.Method == 7, "旧格式缓存见证保持兼容");
    }
}
