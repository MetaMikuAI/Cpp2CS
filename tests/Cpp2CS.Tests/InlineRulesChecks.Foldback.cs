using System.Reflection;
using Cpp2CS.Facts;
using Cpp2CS.Image;
using Cpp2CS.Ir;
using Cpp2CS.Model;
using Cpp2CS.Recovery;
using Cpp2CS.Recovery.Inlining;

namespace Cpp2CS.Tests;

/// <summary>内联折回：候选的来源、返回新对象的工厂、存储别名与合成实参的正反例。</summary>
internal static partial class InlineRulesChecks
{
    private static void Foldback(Assertions check)
    {
        Witness_GenericInstanceFolds(check);
        Witness_OnlyWhenOthersFail(check);
        Witness_SlotsOfTheFunction(check);
        Witness_InstancesApart(check);
        Evidence_OnlyOutermost(check);
    }

    private static TemplateResult Fold(Env e, MethodDef caller, ManagedBody body, params (MethodRef Method, ManagedBody Body)[] templates)
    {
        MethodRecoveryResult? Summary(MethodRef m) => templates.FirstOrDefault(t => t.Method.Equals(m)) is { Body: { } found } ? new(m, 0x100, found, []) : null;
        var evidence = new InlineEvidence(e.Types, Env.Ref(caller), Summary, witnessed: templates.Select(t => t.Method).ToArray());
        return new InlineProof(e.Types, body.Method, Summary, evidence).Run(body, new Dictionary<Variable, PendingConstruction>(), 20);
    }

    private static ManagedBody Body(MethodRef method, params ManagedStatement[] statements) => new(method, [new ManagedBlock(0, statements)]);

    private static ManagedCall? CallTo(TemplateResult result, MethodDef target) => result.Holes.Count > 0 ? null
        : result.Body.Blocks.SelectMany(b => b.Statements).OfType<ManagedCall>().FirstOrDefault(c => c.Invocation.Method.Method == target);

    private static PendingAccess Denied(ulong at) => new(at, "内存 调用 Secret 对调用方不可访问", false);

    /// <summary>Pool.Secret(object) 不可访问；Pool.Take&lt;T&gt;(object) 与可选的 Pool.Use(object) 都只调用它。调用方内联了其中一个。</summary>
    private static (Env Env, MethodDef Take, MethodDef Use, MethodDef Caller, Func<MethodRef, MethodRecoveryResult?> Summary, List<MethodRef> Asked, ManagedBody Body) PoolFixture(MethodAttributes access = MethodAttributes.Public, bool usable = true)
    {
        var e = CreateEnv();
        var pool = e.AddType(e.Core, "Core", "Pool", TypeAttributes.Public | TypeAttributes.Class);
        var value = Env.Ref(e.Obj);
        var secret = e.AddMethod(pool, "Secret", MethodAttributes.Private | MethodAttributes.Static, e.Void, ("x", value));
        var use = e.AddMethod(pool, "Use", (usable ? MethodAttributes.Public : MethodAttributes.Private) | MethodAttributes.Static, e.Void, ("x", value));
        var take = e.AddMethod(pool, "Take", access | MethodAttributes.Static, e.Void, ("x", value));
        take.GenericParameters = [new GenericParameterDef { Name = "T", Position = 0, Attributes = 0 }];
        var callerType = e.AddType(e.App, "App", "Caller", TypeAttributes.Public | TypeAttributes.Class);
        var caller = e.AddMethod(callerType, "Run", MethodAttributes.Public | MethodAttributes.Static, e.Void, ("x", value));
        ManagedBody Wrapper(MethodRef method) => new(method, [new ManagedBlock(0,
            [new ManagedCall(1, new ManagedInvocation(Env.Ref(secret), null, [new ArgumentValue(0, value, 64)], false), null), new ManagedReturn(2, null)])]);
        var asked = new List<MethodRef>();
        MethodRecoveryResult? Summary(MethodRef m)
        {
            asked.Add(m);
            return m.Method == take || m.Method == use ? new(m, 0x100, Wrapper(m), []) : null;
        }
        var body = new ManagedBody(Env.Ref(caller), [new ManagedBlock(0,
            [new ManagedCall(0x11, new ManagedInvocation(Env.Ref(secret), null, [new ArgumentValue(0, value, 64)], false), null) { Pending = Denied(0x11) }, new ManagedReturn(0x12, null)])]);
        return (e, take, use, caller, Summary, asked, body);
    }

    private static void Witness_GenericInstanceFolds(Assertions check)
    {
        foreach (var (name, witnessed, access, unwritable, expected) in new[]
        {
            ("元数据槽见证了泛型实例时，折回成这个实例的调用", true, MethodAttributes.Public, false, true),
            ("没有见证时不猜泛型实参", false, MethodAttributes.Public, false, false),
            ("见证的方法对调用方不可访问时不折回", true, MethodAttributes.Private, false, false),
            ("下降已经留洞的方法不试只由槽见证的候选", true, MethodAttributes.Public, true, false),
        })
        {
            var f = PoolFixture(access, usable: false);
            var instance = new MethodRef(f.Take, [], [f.Env.Int32]);
            var evidence = new InlineEvidence(f.Env.Types, Env.Ref(f.Caller), f.Summary, witnessed: witnessed ? [instance] : null);
            var result = new InlineProof(f.Env.Types, Env.Ref(f.Caller), f.Summary, evidence).Run(f.Body, new Dictionary<Variable, PendingConstruction>(), 10, unwritable);
            check.Equal(expected, result.Body.Blocks.SelectMany(b => b.Statements).OfType<ManagedCall>().Any(c => c.Invocation.Method.Equals(instance)), $"内联见证：{name}");
        }
    }

    private static void Witness_OnlyWhenOthersFail(Assertions check)
    {
        var f = PoolFixture();
        var instance = new MethodRef(f.Take, [], [f.Env.Int32]);
        var evidence = new InlineEvidence(f.Env.Types, Env.Ref(f.Caller), f.Summary, witnessed: [instance]);
        var result = new InlineProof(f.Env.Types, Env.Ref(f.Caller), f.Summary, evidence).Run(f.Body, new Dictionary<Variable, PendingConstruction>(), 10);
        check.True(FoldedTo(result, f.Use), "内联见证：其他来源的候选已经证成时，结果不变");
        check.True(!f.Asked.Any(m => m.Equals(instance)), "内联见证：其他来源的候选已经证成时，不恢复只由槽见证的方法");
    }

    /// <summary>两个见证只差引用类型的实参、共享同一份机器码：各处折成自己的那个实例；没有对应的见证时不借用别的实例。</summary>
    private static void Witness_InstancesApart(Assertions check)
    {
        var e = CreateEnv();
        var pool = e.AddType(e.Core, "Core", "Pool", TypeAttributes.Public | TypeAttributes.Class);
        var store = e.AddType(e.Core, "Core", "Store`1", TypeAttributes.Public | TypeAttributes.Class);
        var parameter = new GenericParameterDef { Name = "T", Position = 0, Attributes = GenericParameterAttributes.ReferenceTypeConstraint };
        store.GenericParameters = [parameter];
        var value = Env.Ref(e.Obj);
        var current = e.AddField(store, "current", FieldAttributes.Private | FieldAttributes.Static, value);
        MethodDef Generic(TypeDef owner, string name, MethodAttributes access)
        {
            var method = e.AddMethod(owner, name, access | MethodAttributes.Static, e.Void, ("x", value));
            method.GenericParameters = [parameter];
            return method;
        }
        var core = Generic(pool, "AddCore", MethodAttributes.Private);
        var add = Generic(pool, "Add", MethodAttributes.Public);
        var set = Generic(pool, "Set", MethodAttributes.Public);
        TypeRef first = e.Types.String, second = Env.Ref(e.AddType(e.Core, "Core", "Item", TypeAttributes.Public | TypeAttributes.Class)), open = new GenericParameterRef("T", true, 0) { Parameter = parameter };
        var x = new ArgumentValue(0, value, 64);
        MethodRef Of(MethodDef method, TypeRef argument) => new(method, [], [argument]);
        ManagedCall Core(ulong at, TypeRef argument, bool pending) => new(at, new ManagedInvocation(Of(core, argument), null, [x], false), null) { Pending = pending ? Denied(at) : null };
        ManagedStore Put(ulong at, TypeRef argument, bool pending) => new(at, new StaticFieldValue(new FieldRef(current, new DefinitionRef(store, [argument])), value, 64) { Pending = pending ? Denied(at) : null }, x);
        // 待证的调用本身不分实例，区别只在它的实参：新数组的元素类型，或委托指向的方法。
        var give = e.AddMethod(pool, "Give", MethodAttributes.Private | MethodAttributes.Static, e.Void, ("x", value));
        var action = Env.Ref(e.AddType(e.Core, "System", "Action", TypeAttributes.Public | TypeAttributes.Sealed));
        Func<ulong, TypeRef, bool, ManagedStatement> Gives(Func<TypeRef, ManagedValue> given) => (at, u, pending) =>
            new ManagedCall(at, new ManagedInvocation(Env.Ref(give), null, [given(u)], false), null) { Pending = pending ? Denied(at) : null };
        foreach (var (kind, wrapper, anchor) in new (string, MethodDef, Func<ulong, TypeRef, bool, ManagedStatement>)[]
        {
            ("调用", add, Core), ("静态字段", set, Put), ("数组", Generic(pool, "GiveArray", MethodAttributes.Public), Gives(u => new NewArrayValue(new ArrayRef(u, 1), new ConstantValue(1, e.Int32, 32)))),
            ("委托", Generic(pool, "GiveDelegate", MethodAttributes.Public), Gives(u => new DelegateValue(action, new ConstantValue(0, value, 64), Of(add, u), DelegateBinding.Static))),
        })
        {
            TypeRef[] Folded(TypeRef[] witnesses, params TypeRef[] used)
            {
                var caller = e.AddMethod(e.AddType(e.App, "App", "Caller", TypeAttributes.Public | TypeAttributes.Class), "Run", MethodAttributes.Public | MethodAttributes.Static, e.Void, ("x", value));
                var result = Fold(e, caller, Body(Env.Ref(caller), [.. used.Select((u, i) => anchor(0x10 + (ulong)i, u, true)), new ManagedReturn(0x20, null)]),
                    [.. witnesses.Select(w => (Of(wrapper, w), Body(Of(wrapper, w), anchor(1, w, false), new ManagedReturn(2, null))))]);
                return [.. result.Body.Blocks.SelectMany(b => b.Statements).OfType<ManagedCall>().Where(c => c.Invocation.Method.Method == wrapper).Select(c => c.Invocation.Method.MethodArguments[0])];
            }
            check.True(Folded([first, second], first, second) is [var one, var two] && one.Equals(first) && two.Equals(second), $"内联见证：只差引用实参的两个实例，{kind}各折成自己的那个");
            check.True(Folded([second, first], first, second) is [var three, var four] && three.Equals(first) && four.Equals(second), $"内联见证：与见证的先后无关（{kind}）");
            check.Equal(0, Folded([first], second).Length, $"内联见证：没有对应实例的见证时，{kind}不借用别的实例");
            check.Equal(0, Folded([first], open).Length, $"内联见证：类型形参上的{kind}不折成某个封闭实例");
        }
    }

    private sealed class SlotScan(ICodeMap map, params CodeRef[] references) : ICodeScan
    {
        public ICodeMap Map => map;
        public IReadOnlyList<CodeRef> All => references;
        public IReadOnlyList<(ulong Site, ulong Target)> EscapingConditionals => [];
        public ReadOnlySpan<CodeRef> Of(int function) => function switch { 0 => references, 1 => [], _ => throw new ArgumentOutOfRangeException(nameof(function)) };
        public FunctionShape ShapeOf(int function) => new(0, 0, 1, 0);
    }

    private sealed class SlotMap : ICodeMap
    {
        public ImageDocument Image => null!;
        public IReadOnlyList<CodeFunction> Functions { get; } = [new(0x100, 0x140, CodeRegion.Managed, BoundaryEvidence.EhFrame), new(0x200, 0x240, CodeRegion.Managed, BoundaryEvidence.EhFrame)];
        public IReadOnlyList<(ImageSection Section, ReadOnlyMemory<byte> Bytes)> CodeSections => [];
        public IReadOnlyDictionary<ulong, ErratumPatch> Patches => new Dictionary<ulong, ErratumPatch>();
        public IReadOnlyList<CodeGap> Gaps => [];
        public IReadOnlyList<string> FdeSkipped => [];
        public IReadOnlyDictionary<ulong, string> ReferencedWithoutFde => new Dictionary<ulong, string>();
        public int IndexOf(ulong address) => EntryIndex(address);
        public CodeFunction? At(ulong address) => EntryIndex(address) is >= 0 and var i ? Functions[i] : null;
        public bool IsEntry(ulong address) => EntryIndex(address) >= 0;
        public int EntryIndex(ulong address) => address switch { 0x100 => 0, 0x200 => 1, _ => -1 };
        public uint? Word(ulong pc) => null;
        public CodeRegion RegionOf(ulong address) => CodeRegion.Managed;
    }

    /// <summary>0x100 处的函数引用元数据槽 slot，槽里是 value。</summary>
    private static ProgramFacts SlotFacts(Env env, ulong slot, object value)
    {
        var (map, model) = (new SlotMap(), env.Types.Model);
        return new ProgramFacts(new BaseFacts
        {
            Model = new ProgramModel
            {
                Image = ExternCallChecks.TestImage("", slot, writableType: 1), MetadataVersion = 29, Assemblies = model.Assemblies, Types = model.Types, Methods = model.Methods, Fields = model.Fields,
                RuntimeTypes = [], MethodSpecs = [], FieldRefs = [], StringLiterals = [], Code = new Dictionary<ulong, IReadOnlyList<CodeOwner>>(),
            },
            Code = map, Scan = new SlotScan(map, new CodeRef(0x104, slot, RefKind.Address, 8)),
            Usages = new UsageSlots
            {
                Slots = new Dictionary<ulong, UsageSlot> { [slot] = new(slot, new Usage(UsageKind.MethodRef, 1, value), 1, 1) },
                UnreferencedDecodable = new Dictionary<ulong, Usage>(), SlotAddressBeforeCall = new Dictionary<ulong, int>(),
            },
        });
    }

    /// <summary>见证取自函数引用的元数据槽：只取封闭的泛型实例，只取这个函数的引用。</summary>
    private static void Witness_SlotsOfTheFunction(Assertions check)
    {
        const ulong slot = 0x8000;
        var f = PoolFixture();
        var closed = new MethodRef(f.Take, [], [f.Env.Int32]);
        MethodRef[] Found(object value, ulong entry) => MemberReferrers.Witnesses(SlotFacts(f.Env, slot, value), entry);
        check.True(Found(closed, 0x100) is [var only] && only.Equals(closed), "内联见证：函数引用过的槽里的泛型实例是见证");
        check.Equal(0, Found(closed, 0x200).Length, "内联见证：别的函数引用的槽不是见证");
        check.Equal(0, Found(closed, 0x180).Length, "内联见证：不是函数入口时没有见证");
        check.Equal(0, Found(Env.Ref(f.Use), 0x100).Length, "内联见证：非泛型方法不靠槽见证");
        check.Equal(0, Found(MethodRef.Open(f.Take), 0x100).Length, "内联见证：没有封闭的实例不是见证");
        var holder = f.Env.AddType(f.Env.Core, "Core", "Holder`1", TypeAttributes.Public | TypeAttributes.Class);
        holder.GenericParameters = [new GenericParameterDef { Name = "T", Position = 0, Attributes = 0 }];
        var initializer = f.Env.AddMethod(holder, ".cctor", MethodAttributes.Private | MethodAttributes.Static | MethodAttributes.RTSpecialName, f.Env.Void);
        check.Equal(0, Found(new MethodRef(initializer, [f.Env.Int32], []), 0x100).Length, "内联见证：类构造函数不是见证");
    }

    /// <summary>反向引用与槽见证只用于最外层的方法。</summary>
    private static void Evidence_OnlyOutermost(Assertions check)
    {
        var f = PoolFixture();
        var closed = new MethodRef(f.Take, [], [f.Env.Int32]);
        var facts = SlotFacts(f.Env, 0x8000, closed);
        InlineEvidence For(bool outermost, params MethodRef[] referenced) => InlineEvidence.For(facts, f.Env.Types, Env.Ref(f.Caller), 0x100, f.Summary, referenced, outermost);
        check.True(For(true) is { Referrers: not null, Witnessed: [var witness] } && witness.Equals(closed), "内联依据：最外层的方法用反向引用与槽见证");
        check.True(For(false) is { Referrers: null, Witnessed.Count: 0 }, "内联依据：恢复模板时不用反向引用与槽见证");
        check.Equal(0, For(true, closed).Witnessed.Count, "内联依据：语句里已经引用的方法不再作槽见证");
    }
}
