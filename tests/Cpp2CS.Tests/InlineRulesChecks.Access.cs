using System.Reflection;
using Cpp2CS.Facts;
using Cpp2CS.Machine.Flow;
using Cpp2CS.Ir;
using Cpp2CS.Model;
using Cpp2CS.Recovery;
using Cpp2CS.Recovery.Calls;
using Cpp2CS.Recovery.Inlining;
using Cpp2CS.Recovery.Lowering;
using Cpp2CS.Recovery.Values;

namespace Cpp2CS.Tests;

/// <summary>
/// 访问权限类的折回：调用方按原生代码写出来会碰到不可访问的成员，要认出它内联的是哪个可访问的方法。
/// 每条写法配一个“差一点就不该命中”的反例。
/// </summary>
internal static partial class InlineRulesChecks
{
    /// <summary>Core 里的类型是被内联的一方，App.Host 是调用方。</summary>
    private sealed class Lab
    {
        public readonly Env E = CreateEnv();
        public readonly TypeDef Host, Pool;
        public readonly MethodDef Look, Use;
        public readonly DefinitionRef Object;

        public Lab()
        {
            Object = Env.Ref(E.Obj);
            Host = E.AddType(E.App, "App", "Host", TypeAttributes.Public | TypeAttributes.Class);
            Pool = E.AddType(E.Core, "Core", "Pool", TypeAttributes.Public | TypeAttributes.Class);
            Look = Method(Pool, "Look", E.Void);
            Use = Method(Pool, "Use", E.Void, ("x", Object));
        }

        public TypeDef Class(string name, TypeRef? parent = null, TypeAttributes access = TypeAttributes.Public) => E.AddType(E.Core, "Core", name, access | TypeAttributes.Class, parent);
        /// <summary>字段都是 int 或引用的结构体，按声明次序各占 8 字节。</summary>
        public (TypeDef Type, FieldDef[] Fields) Struct(string name, params (string Name, TypeRef Type)[] fields) => Struct(name, FieldAttributes.Private, fields);
        public (TypeDef Type, FieldDef[] Fields) Open(string name, params (string Name, TypeRef Type)[] fields) => Struct(name, FieldAttributes.Public, fields);
        private (TypeDef Type, FieldDef[] Fields) Struct(string name, FieldAttributes access, (string Name, TypeRef Type)[] fields)
        {
            var type = E.AddType(E.Core, "Core", name, TypeAttributes.Public | TypeAttributes.Sealed | TypeAttributes.BeforeFieldInit, isValue: true);
            var defined = fields.Select(f => E.AddField(type, f.Name, access, f.Type)).ToArray();
            E.Layouts.Struct(type, Env.Ref(type), [.. defined.Select((f, i) => (f, f.Type, f.Type.Equals(E.Int32) ? 4 : 8, i * 8))]);
            return (type, defined);
        }
        public MethodDef Method(TypeDef owner, string name, TypeRef result, params (string, TypeRef)[] parameters) => E.AddMethod(owner, name, MethodAttributes.Public | MethodAttributes.Static, result, parameters);
        public MethodDef Hidden(TypeDef owner, string name, TypeRef result, params (string, TypeRef)[] parameters) => E.AddMethod(owner, name, MethodAttributes.Private | MethodAttributes.Static, result, parameters);
        public MethodDef Instance(TypeDef owner, string name, TypeRef result, params (string, TypeRef)[] parameters) => E.AddMethod(owner, name, MethodAttributes.Public, result, parameters);
        public MethodDef Caller(TypeRef result, params (string, TypeRef)[] parameters) => Method(Host, "Run" + Host.Methods.Count, result, parameters);

        public ManagedValue Int(long value) => new ConstantValue((uint)value, E.Int32, 32);
        public ManagedValue Null(TypeRef type) => new ConstantValue(0, type, 64);
        public int Width(TypeRef type) => type is DefinitionRef { Definition.IsValueType: true } d && !d.Equals(E.Int32) && !d.Equals(E.Bool) && !d.Equals(E.Types.Single) ? 0 : E.Types.ValueWidth(type);
        public ArgumentValue Arg(int index, TypeRef type) => new(index, type, Width(type));
        public LocalValue Local(int id, TypeRef type) => new(new Variable(Storage.Temp(id), 1), type, Width(type));
        public FieldValue Field(ManagedValue owner, FieldDef field, ulong pending = 0, bool write = false) =>
            new(owner, Env.Ref(field), field.Type, Width(field.Type)) { Pending = pending == 0 ? null : new PendingAccess(pending, "内存 字段对调用方不可访问", write) };
        public ManagedAssignment Let(ulong at, LocalValue target, ManagedValue value) => new(at, target, value);
        public ManagedCall Call(ulong at, MethodDef method, LocalValue? result, ManagedValue? receiver, params ManagedValue[] arguments) =>
            new(at, new ManagedInvocation(Env.Ref(method), receiver, arguments, false), result);
        public ManagedCall Secret(ulong at, MethodDef method, LocalValue? result, ManagedValue? receiver, params ManagedValue[] arguments) => Call(at, method, result, receiver, arguments) with { Pending = Denied(at) };
        public ManagedCheck NotNull(ulong at, ManagedValue value) => new(at, new ComparisonValue(Cond.Eq, value, Null(value.Type), E.Bool), Env.Ref(E.NreCtor));
        public ManagedValue Equal(ManagedValue left, ManagedValue right, Cond condition = Cond.Eq) => new ComparisonValue(condition, left, right, E.Bool);
        public static ManagedEdge To(ulong target, params (LocalValue Target, ManagedValue Value)[] copies) => new(target, copies.Select(c => new ManagedCopy(c.Target, c.Value)).ToArray());

        public TemplateResult Fold(MethodDef caller, ManagedBody body, params (MethodDef Method, ManagedBody Body)[] templates) => Fold(caller, body, templates.Select(t => (Env.Ref(t.Method), t.Body)).ToArray());
        /// <summary>反向引用索引：哪些方法调用了它。</summary>
        public readonly Dictionary<MethodDef, MethodRef[]> Referrers = [];

        public TemplateResult Fold(MethodDef caller, ManagedBody body, params (MethodRef Method, ManagedBody Body)[] templates)
        {
            MethodRecoveryResult? Summary(MethodRef m) => templates.FirstOrDefault(t => t.Method.Equals(m)) is { Body: { } found } ? new(m, 0x100, found, []) : null;
            var evidence = new InlineEvidence(E.Types, Env.Ref(caller), Summary, referenced: [.. templates.Select(t => t.Method)],
                referrers: Referrers.Count == 0 ? null : MemberReferrers.FromMaps(new EmptyCodeMap(), methods: Referrers));
            return new InlineProof(E.Types, Env.Ref(caller), Summary, evidence).Run(body, new Dictionary<Variable, PendingConstruction>(), 40);
        }
        public ManagedBody Blocks(MethodDef method, params (ulong At, ManagedStatement[] Statements)[] blocks) => new(Env.Ref(method), blocks.Select(b => new ManagedBlock(b.At, b.Statements)).ToArray());
        public ManagedBody One(MethodDef method, params ManagedStatement[] statements) => Body(Env.Ref(method), statements);
        public static ManagedCall? Found(TemplateResult result, MethodDef method) => CallTo(result, method);
        public static string Text(TemplateResult result) => string.Join(" ; ", result.Body.Blocks.SelectMany(b => b.Statements).Select(s => s.ToString()));
    }

    private static void Access(Assertions check)
    {
        Access_AnotherInstanceOfTheReceiver(check);
        Access_GetterDeclaresBaseType(check);
        Access_ReferenceEndsWithTheCall(check);
        Access_ValueFromFactory(check);
        Access_ObjectFromFactory(check);
        Access_TemplateChecksAfterReturn(check);
        Access_NullCheckBelongsToCall(check);
        Access_ReturnedTruthDecides(check);
        Access_TypeConstructedAtStartup(check);
        Access_FoldedConstantArgument(check);
        Access_ReceiverWithoutStorage(check);
        Access_ConstructorWithoutStorage(check);
        Access_WholeStructArgument(check);
        Access_StructUsedByFields(check);
        Access_StructArgumentIsStable(check);
        Access_ConstructorOnlyReads(check);
        Access_UnreadLeafComesAlong(check);
        Access_NegatedFlag(check);
        Access_BoxedBaseCall(check);
        Access_Terms(check);
        Access_NestedMergeKeepsInterface(check);
        Access_ReceiverIsLeadingField(check);
        Access_InternalCallNames(check);
        Access_FieldBehindHiddenHelper(check);
        Access_HelperInlinedOnlyInCaller(check);
        Access_SlowPathStaysCalled(check);
        Access_FlagPassedBefore(check);
        Access_ReorderedSum(check);
        Access_ObjectAndNumberPlaces(check);
        Access_KnownCast(check);
        Access_WrittenBeforeBinding(check);
        Access_StorageAfterBinding(check);
        Access_InitializedBetweenEvents(check);
        Access_SameFacts(check);
        Access_LoopCondition(check);
        Access_SmallerPieceFoldedFirst(check);
        Access_FactsFromFoldedCall(check);
        Access_FactsAboutReplacedHolder(check);
        Access_CallThatNeverReturns(check);
        Access_RangeTest(check);
        Access_FoldedFlagArgument(check);
        Access_ReceiverNeverMentioned(check);
        Access_StructInsideArgument(check);
        Access_FactsFromChecks(check);
        Access_ReferenceToExistingLocal(check);
        Access_ReferenceOnlyRead(check);
        Access_ComparedStorage(check);
        Access_ConstructorBehindHiddenOne(check);
        Access_ConstructorIntoStaticField(check);
        Access_ViewOfArray(check);
        Access_ArrayDataOfNull(check);
        Access_LeftCallKeepsReason(check);
        Access_AddressOfHiddenField(check);
        Access_StructFieldWrittenByLeaves(check);
        Access_PinnedString(check);
        Access_TemplateInlinedTheCall(check);
    }

    /// <summary>fixed (char* p = text) 取的是引用不到的首字符的地址：写成公开方法取的引用；接字符串的重载转给接指针的，折回成前者。</summary>
    private static void Access_PinnedString(Assertions check)
    {
        var f = new Lab();
        var text = (DefinitionRef)f.E.Types.String;
        var character = Env.Ref(f.E.Core.Types.First(t => t.Name == "Char"));
        var place = new ByRefRef(character);
        var first = f.E.AddField(text.Definition, "_firstChar", FieldAttributes.Private, character);
        var span = f.E.AddType(f.E.Core, "System", "ReadOnlySpan`1", TypeAttributes.Public | TypeAttributes.Sealed | TypeAttributes.BeforeFieldInit, isValue: true);
        span.GenericParameters = [new GenericParameterDef { Name = "T", Position = 0, Attributes = GenericParameterAttributes.None }];
        var view = new DefinitionRef(span, [character]);
        var (pointer, length) = (f.E.AddField(span, "_pointer", FieldAttributes.Private, place), f.E.AddField(span, "_length", FieldAttributes.Private, f.E.Int32));
        f.E.Layouts.Struct(span, view, (pointer, place, 8, 0), (length, f.E.Int32, 4, 8));
        var asSpan = f.Method(f.E.Core.Types.First(t => t.Name == "MemoryExtensions"), "AsSpan", view, ("text", text), ("start", f.E.Int32), ("length", f.E.Int32));
        var reference = f.Method(f.E.Core.Types.First(t => t.Name == "MemoryMarshal"), "GetReference",
            new ByRefRef(new GenericParameterRef("T", true, 0)), ("span", new DefinitionRef(span, [new GenericParameterRef("T", true, 0)])));
        reference.GenericParameters = [new GenericParameterDef { Name = "T", Position = 0, Attributes = GenericParameterAttributes.None }];
        var copy = f.Method(f.Pool, "Copy", f.E.Void, ("place", place), ("count", f.E.Int32));
        var whole = f.Method(f.Pool, "CopyText", f.E.Void, ("text", text));
        FieldRef Of(FieldDef field) => new(field, view);
        ManagedValue First(ManagedValue owner, ulong pending) => new AddressValue(f.Field(owner, first, pending));
        var (s, opened, at) = (f.Arg(0, text), f.Local(1, view), f.Local(2, place));
        (MethodRef, ManagedBody)[] templates =
        [
            (Env.Ref(asSpan), f.One(asSpan, new ManagedReturn(1, new ComposedValue(view, [([Of(pointer)], First(f.Arg(0, text), 0)), ([Of(length)], f.Arg(2, f.E.Int32))])))),
            (new MethodRef(reference, [], [character]), Body(new MethodRef(reference, [], [character]), new ManagedReturn(1, new FieldValue(new ArgumentValue(0, view, 0), Of(pointer), place, 64)))),
            (Env.Ref(whole), f.One(whole, new ManagedCall(1, new ManagedInvocation(Env.Ref(asSpan), null, [s, f.Int(0), new StringLengthValue(s, f.E.Int32)], false), opened) { Inlined = true },
                new ManagedCall(2, new ManagedInvocation(new MethodRef(reference, [], [character]), null, [opened], false), at) { Inlined = true },
                f.Call(3, copy, null, null, at, new StringLengthValue(s, f.E.Int32)), new ManagedReturn(4, null))),
        ];
        var caller = f.Caller(f.E.Void, ("s", text));
        ManagedBody Copying(ManagedValue place, ManagedValue count) => f.One(caller, f.NotNull(0xf, s), f.Call(0x10, copy, null, null, place, count), new ManagedReturn(0x11, null));
        f.Referrers[copy] = [Env.Ref(whole)];
        MethodDef[] Calls(TemplateResult result) => [.. result.Body.Blocks.SelectMany(b => b.Statements).OfType<ManagedCall>().Select(c => c.Invocation.Method.Method)];
        var written = f.Fold(caller, Copying(First(s, 0x10), f.Int(3)), templates);
        check.True(written.Holes.Count == 0 && Calls(written).SequenceEqual([asSpan, reference, copy]), "访问权限：引用不到首字符时，经公开方法取它的引用");
        check.True(Lab.Found(f.Fold(caller, Copying(First(s, 0x10), new StringLengthValue(s, f.E.Int32)), templates), whole)?.Invocation.Arguments is [ArgumentValue { Index: 0 }], "访问权限：地址和长度都交给接指针的重载，折回接字符串的那个");
        var size = f.E.AddField(text.Definition, "_stringLength", FieldAttributes.Private, f.E.Int32);
        check.True(f.Fold(caller, Copying(new AddressValue(f.Field(s, size, 0x10)), f.Int(3)), templates).Holes.Count > 0, "反例：取的是长度字段的地址，不是首字符的");
        // 原生代码对空引用只算出一个地址；公开方法会抛出，所以要之前判过空，或接着没有别的效果就解引用它。
        bool Referenced(params ManagedStatement[] rest) => f.Fold(caller, f.One(caller, [f.Let(0xf, at, First(s, 0xf)), .. rest, new ManagedReturn(0x20, null)]), templates).Holes.Count == 0;
        var counted = f.Local(3, f.E.Int32);
        var (measure, use) = (f.Let(0x10, counted, new StringLengthValue(s, f.E.Int32)), f.Call(0x11, copy, null, null, at, f.Int(3)));
        check.True(Referenced(measure, use), "访问权限：先取首字符的引用，接着读长度，空引用照样抛出");
        check.True(Referenced(f.Call(0x11, copy, null, null, at, new StringLengthValue(s, f.E.Int32))), "访问权限：同一次调用的实参里读长度");
        check.True(!Referenced(use), "反例：没有判过空，也没有解引用");
        check.True(!Referenced(use, measure), "反例：解引用之前先有一次调用，空引用时调用照样发生");
        check.True(!Referenced(f.Let(0x10, f.Local(4, place), First(s, 0x10)), use), "反例：再取一次地址不是解引用");
        // 两个重载都是受保护的实例方法：访问检查看的是那次调用的接收者，不是字符串。
        var writer = f.Class("Writer");
        var raw = f.E.AddMethod(writer, "Raw", MethodAttributes.Family, f.E.Void, ("place", place), ("count", f.E.Int32));
        var rawText = f.E.AddMethod(writer, "Raw", MethodAttributes.Family, f.E.Void, ("text", text));
        var derived = f.E.AddType(f.E.App, "App", "Derived", TypeAttributes.Public | TypeAttributes.Class, Env.Ref(writer));
        var line = f.E.AddMethod(derived, "Line", MethodAttributes.Public, f.E.Void, ("s", text));
        ManagedValue Self(TypeDef type) => new ArgumentValue(-1, Env.Ref(type), 64);
        f.Referrers[raw] = [Env.Ref(rawText)];
        var forwarded = f.One(rawText, new ManagedCall(1, new ManagedInvocation(Env.Ref(asSpan), null, [s, f.Int(0), new StringLengthValue(s, f.E.Int32)], false), opened) { Inlined = true },
            new ManagedCall(2, new ManagedInvocation(new MethodRef(reference, [], [character]), null, [opened], false), at) { Inlined = true },
            f.Call(3, raw, null, Self(writer), at, new StringLengthValue(s, f.E.Int32)), new ManagedReturn(4, null));
        check.True(Lab.Found(f.Fold(line, f.One(line, f.NotNull(0xf, s), f.Call(0x10, raw, null, Self(derived), First(s, 0x10), new StringLengthValue(s, f.E.Int32)), new ManagedReturn(0x11, null)),
            [.. templates, (Env.Ref(rawText), forwarded)]), rawText) is not null, "访问权限：受保护的重载按那次调用的接收者判断能不能访问");
        var guarded = new ChoiceValue(f.Equal(s, f.Null(text), Cond.Ne), First(s, 0x10), new ConstantValue(0, place, 64), place, 64);
        check.True(f.Fold(caller, Copying(guarded, f.Int(3)), templates).Holes.Count > 0, "反例：只在引用非空时才取的地址，不能提到语句之前");
    }

    /// <summary>公开的 Turn 单独编译时把私有的 Middle 内联了，只剩更里面的 Inner；内联进调用方时 Middle 却留作调用：调用方这次调用要展开来比。</summary>
    private static void Access_TemplateInlinedTheCall(Assertions check)
    {
        var f = new Lab();
        var inner = f.Hidden(f.Pool, "Inner", f.E.Void, ("x", f.E.Int32), ("y", f.E.Int32));
        var middle = f.Hidden(f.Pool, "Middle", f.E.Void, ("x", f.E.Int32));
        var turn = f.Method(f.Pool, "Turn", f.E.Void, ("x", f.E.Int32));
        var x = f.Arg(0, f.E.Int32);
        var caller = f.Caller(f.E.Void, ("x", f.E.Int32));
        bool Folded(MethodDef called, int second) => Lab.Found(f.Fold(caller, f.One(caller, f.Secret(0x10, middle, null, null, x), new ManagedReturn(0x11, null)),
            (middle, f.One(middle, f.Call(1, inner, null, null, x, f.Int(3)), new ManagedReturn(2, null))),
            (turn, f.One(turn, f.Call(1, called, null, null, x, f.Int(second)), new ManagedReturn(2, null)))), turn)?.Invocation.Arguments is [ArgumentValue { Index: 0 }];
        check.True(Folded(inner, 3), "访问权限：模板把待证的调用内联了，调用方却留着它，展开调用方的来比");
        check.True(!Folded(inner, 4), "反例：展开之后实参不同，不折回");
        check.True(!Folded(f.Hidden(f.Pool, "Other", f.E.Void, ("x", f.E.Int32), ("y", f.E.Int32)), 3), "反例：模板调用的不是它里面的那个方法");
    }

    /// <summary>自动属性 Hit { set; } 内联之后按叶子写进值类型的私有字段：折回 set；折不回时同一程序集的照原样写，别的程序集的留洞。</summary>
    private static void Access_StructFieldWrittenByLeaves(Assertions check)
    {
        foreach (var inside in new[] { true, false })
        {
            var f = new Lab();
            var (hit, parts) = f.Open("Hit", ("x", f.E.Int32), ("y", f.E.Int32));
            var data = f.Class("Data");
            var held = f.E.AddField(data, "hit", FieldAttributes.Private, Env.Ref(hit));
            var setter = f.Instance(data, "set_Hit", f.E.Void, ("value", Env.Ref(hit)));
            var template = f.One(setter, new ManagedStore(1, f.Field(new ArgumentValue(-1, Env.Ref(data), 64), held), f.Arg(0, Env.Ref(hit))), new ManagedReturn(2, null));
            var caller = f.Method(inside ? f.Pool : f.Host, "Move", f.E.Void, ("d", Env.Ref(data)), ("h", Env.Ref(hit)));
            ManagedStore Leaf(ulong at, int i) => new(at, f.Field(new AddressValue(f.Field(f.Arg(0, Env.Ref(data)), held, at, true)), parts[i]), f.Field(f.Arg(1, Env.Ref(hit)), parts[i]));
            var (whole, part) = (Folded(true), Folded(false));
            check.True(Lab.Found(whole, setter) is not null && whole.Holes.Count == 0 && !whole.Rules.Any(r => r.Rule == InlineProof.UnfoldedRule), "访问权限：逐个字段写满的结构体，折回属性的 set");
            // 反例：只写了一个字段，不是给整个属性赋值。
            check.True(Lab.Found(part, setter) is null && (inside ? part.Holes.Count == 0 && part.Rules.Any(r => r.Rule == InlineProof.UnfoldedRule) : part.Holes.Count > 0),
                inside ? "反例：折不回时同一程序集的照原样写出，并留下原因" : "反例：折不回时别的程序集的留洞");

            TemplateResult Folded(bool both) => f.Fold(caller, f.One(caller, [f.NotNull(0xf, f.Arg(0, Env.Ref(data))), Leaf(0x10, 0), .. both ? [Leaf(0x14, 1)] : Array.Empty<ManagedStatement>(), new ManagedReturn(0x18, null)]), (setter, template));
        }
    }

    /// <summary>SetStruct(ref image.m_type, value) 是属性的 set 内联剩下的：取的是字段的地址，不能因为有 get 就当作读它的内容。</summary>
    private static void Access_AddressOfHiddenField(Assertions check)
    {
        var f = new Lab();
        var image = f.Class("Image");
        var type = Env.Ref(image);
        var held = f.E.AddField(image, "m_type", FieldAttributes.Private, f.E.Int32);
        var change = f.Method(f.Pool, "SetStruct", f.E.Void, ("place", new ByRefRef(f.E.Int32)), ("value", f.E.Int32));
        var getter = f.Instance(image, "get_type", f.E.Int32);
        var setter = f.Instance(image, "set_type", f.E.Void, ("value", f.E.Int32));
        var self = new ArgumentValue(-1, type, 64);
        (MethodDef, ManagedBody)[] templates = [(getter, f.One(getter, new ManagedReturn(1, f.Field(self, held)))),
            (setter, f.One(setter, f.Call(1, change, null, null, new AddressValue(f.Field(self, held)), f.Arg(0, f.E.Int32)), new ManagedReturn(2, null)))];
        var caller = f.Caller(f.E.Void, ("i", type));
        var o = f.Arg(0, type);
        var stored = f.Fold(caller, f.One(caller, f.NotNull(0xf, o), f.Call(0x10, change, null, null, new AddressValue(f.Field(o, held, 0x10)), f.Int(3)), new ManagedReturn(0x11, null)), templates);
        check.True(Lab.Found(stored, setter)?.Invocation.Arguments is [ConstantValue { Bits: 3 }], "访问权限：取私有字段的地址，折回成取它地址的属性 set");
        var read = f.Fold(caller, f.One(caller, f.Call(0x10, f.Use, null, null, new BoxValue(f.Field(o, held, 0x10), f.E.Int32, f.Object)), new ManagedReturn(0x11, null)), templates);
        check.True(read.Body.Blocks.SelectMany(b => b.Statements).SelectMany(ManagedValues.Of).SelectMany(ManagedValues.Walk).Any(v => v is FieldValue { Accessor.Method.Method: var used } && used == getter), "反例：只读内容时仍用属性的 get");
    }

    /// <summary>没折回的调用和构造照原样写出，但要留下是谁、为什么。</summary>
    private static void Access_LeftCallKeepsReason(Assertions check)
    {
        var f = new Lab();
        var secret = f.Hidden(f.Pool, "Radians", f.E.Void, ("x", f.E.Int32));
        var made = f.Class("Hidden", access: TypeAttributes.NotPublic);
        var constructor = f.E.AddMethod(made, ".ctor", MethodAttributes.Assembly | MethodAttributes.RTSpecialName, f.E.Void);
        var turn = f.Method(f.Pool, "Turn", f.E.Void, ("x", f.E.Int32));
        var caller = f.Caller(f.E.Void, ("x", f.E.Int32));
        string?[] Left(int argument) => [.. f.Fold(caller, f.One(caller, f.Secret(0x10, secret, null, null, f.Int(argument)), new ManagedReturn(0x11, null)),
            (turn, f.One(turn, f.Call(1, secret, null, null, f.Int(3)), new ManagedReturn(2, null)))).Rules.Where(r => r is { Rule: InlineProof.UnfoldedRule, Code: "call" }).Select(r => r.Detail)];
        check.True(Left(4) is [{ } reason] && reason.Contains("；内联证明：Pool.Turn"), "访问权限：没折回的调用留下最接近的候选与原因");
        check.Equal(0, Left(3).Length, "反例：折回了的调用不留原因");
        var created = new NewObjectValue(Env.Ref(constructor), []) { Pending = Denied(0x10) };
        var kept = f.Fold(caller, f.One(caller, f.Let(0x10, f.Local(1, Env.Ref(made)), created), f.Call(0x11, f.Use, null, null, f.Local(1, Env.Ref(made))), new ManagedReturn(0x12, null)), Array.Empty<(MethodDef, ManagedBody)>());
        check.True(kept.Rules.Any(r => r is { Rule: InlineProof.UnfoldedRule, Code: "call", Site: 0x10 }) && kept.Holes.Count == 0, "访问权限：没折回的构造照原样写出，并留下原因");
    }

    /// <summary>引用类型实参共享代码：在 Slot&lt;string&gt; 上折回时不能选 Slot&lt;Item&gt; 的方法。</summary>
    private static void Access_AnotherInstanceOfTheReceiver(Assertions check)
    {
        var f = new Lab();
        var slot = f.Class("Slot`1");
        slot.GenericParameters = [new GenericParameterDef { Name = "T", Position = 0, Attributes = GenericParameterAttributes.ReferenceTypeConstraint }];
        var secret = f.Hidden(slot, "Core", f.E.Void, ("x", f.Object));
        var put = f.Instance(slot, "Put", f.E.Void);
        DefinitionRef Of(TypeRef argument) => new(slot, [argument]);
        MethodRef Put(TypeRef argument) => new(put, [argument], []);
        TypeRef text = f.E.Types.String, item = Env.Ref(f.Class("Item"));
        var caller = f.Caller(f.E.Void, ("s", Of(text)));
        ManagedCall Core(ulong at, ManagedValue x, TypeRef argument, bool pending) => new(at, new ManagedInvocation(new MethodRef(secret, [argument], []), null, [x], false), null) { Pending = pending ? Denied(at) : null };
        (MethodRef, ManagedBody) Template(TypeRef argument) => (Put(argument), Body(Put(argument), Core(1, new ArgumentValue(-1, Of(argument), 64), argument, false), new ManagedReturn(2, null)));
        MethodRef? Folded(params TypeRef[] instances) => CallTo(f.Fold(caller, f.One(caller, f.NotNull(0xf, f.Arg(0, Of(text))), Core(0x10, f.Arg(0, Of(text)), text, true), new ManagedReturn(0x11, null)), instances.Select(Template).ToArray()), put)?.Invocation.Method;
        check.True(Folded(item, text) is { } chosen && chosen.Equals(Put(text)), "访问权限：接收者是哪个泛型实例，就折回成哪个实例的方法");
        check.True(Folded(item) is null, "访问权限：只有另一个实例的方法时不折回");
    }

    /// <summary>公开属性声明返回基类，字段是不公开的派生类：读出的值按基类承接，不转换回不可访问的类型。</summary>
    private static void Access_GetterDeclaresBaseType(Assertions check)
    {
        var f = new Lab();
        var parent = f.Class("Comparer");
        var hidden = f.Class("OrdinalComparer", Env.Ref(parent), TypeAttributes.NotPublic);
        var held = f.E.AddField(parent, "ordinal", FieldAttributes.Private | FieldAttributes.Static, Env.Ref(hidden));
        var getter = f.Method(parent, "get_Ordinal", Env.Ref(parent));
        var wide = f.Method(f.Pool, "Take", f.E.Void, ("c", Env.Ref(parent)));
        var narrow = f.Method(f.Pool, "TakeOrdinal", f.E.Void, ("c", Env.Ref(hidden)));
        ManagedValue Read(bool pending) => new StaticFieldValue(Env.Ref(held), Env.Ref(hidden), 64) { Pending = pending ? new PendingAccess(0x10, "内存 静态字段对调用方不可访问", false) : null };
        ManagedAssignment? Folded(MethodDef used)
        {
            var caller = f.Caller(f.E.Void);
            var local = f.Local(1, Env.Ref(hidden));
            var result = f.Fold(caller, f.One(caller, f.Let(0x10, local, Read(true)), f.Call(0x11, used, null, null, local), new ManagedReturn(0x12, null)), (getter, f.One(getter, new ManagedReturn(1, Read(false)))));
            return result.Body.Blocks.SelectMany(b => b.Statements).OfType<ManagedAssignment>().SingleOrDefault(a => a.Value is StaticFieldValue { Accessor: not null });
        }
        check.True(Folded(wide) is { } based && based.Target.Type.Equals(Env.Ref(parent)) && based.Value.Type.Equals(Env.Ref(parent)) && based.Value is StaticFieldValue { Accessor: { } accessor } && accessor.ValueType.Equals(Env.Ref(parent)),
            "访问权限：使用处接受基类时，局部与读出的值都按属性声明的类型");
        check.True(Folded(narrow) is { } kept && kept.Target.Type.Equals(Env.Ref(hidden)), "访问权限：使用处要求派生类时保持原样");
    }

    /// <summary>ref 实参只在调用期间有效：返回之后别的调用改不到这个局部。被调方能留下引用时除外。</summary>
    private static void Access_ReferenceEndsWithTheCall(Assertions check)
    {
        foreach (var (name, result, passed, second, expected) in new (string, Func<Lab, TypeRef>, Func<TypeRef, TypeRef>, Func<Lab, TypeRef>, bool)[]
        {
            ("被调方返回之后不再持有它", f => f.E.Void, t => new ByRefRef(t), f => f.E.Int32, true),
            ("被调方返回一个引用，可能就是它", f => new ByRefRef(f.E.Int32), t => new ByRefRef(t), f => f.E.Int32, false),
            ("传的是指针，被调方可以留下", f => f.E.Void, t => new PointerRef(t), f => f.E.Int32, false),
            ("被调方可以把它写进另一个实参", f => f.E.Void, t => new ByRefRef(t), f => new ByRefRef(Env.Ref(f.Open("Slice", ("start", new ByRefRef(f.E.Int32))).Type)), false),
        })
        {
            var f = new Lab();
            var (info, fields) = f.Open("Info", ("status", f.Object), ("percent", f.E.Int32));
            var type = Env.Ref(info);
            var value = second(f);
            var fill = f.Hidden(info, "Fill", result(f), ("s", passed(type)), ("v", value));
            var create = f.Method(info, "Create", type, ("v", value));
            var show = f.Method(f.Pool, "Show", f.E.Void, ("s", type));
            var caller = f.Caller(f.E.Void, ("v", value));
            var (made, own) = (f.Local(1, type), f.Local(5, type));
            LocalValue? Dropped(int id) => ManagedTypes.IsVoid(result(f)) ? null : f.Local(id, result(f));
            var folded = f.Fold(caller, f.One(caller, f.Let(0xf, made, new ComposedValue(type, [])), f.Secret(0x10, fill, Dropped(9), null, new AddressValue(made), f.Arg(0, value)), f.Call(0x11, f.Look, null, null), f.Call(0x12, show, null, null, made), new ManagedReturn(0x13, null)),
                (create, f.One(create, f.Let(0, own, new ComposedValue(type, [])), f.Call(1, fill, Dropped(6), null, new AddressValue(own), f.Arg(0, value)), new ManagedReturn(2, own))));
            check.Equal(expected, Lab.Found(folded, create) is not null, $"访问权限：经 ref 写成的局部隔着别的调用才用，{name}");
        }
    }

    /// <summary>结构体的构造函数不公开时，同一个值来自公开的工厂方法。</summary>
    private static void Access_ValueFromFactory(Assertions check)
    {
        var f = new Lab();
        var (icon, fields) = f.Struct("Icon", ("id", f.E.Int32), ("size", f.E.Int32));
        var type = Env.Ref(icon);
        var constructor = f.E.AddMethod(icon, ".ctor", MethodAttributes.Private | MethodAttributes.RTSpecialName, f.E.Void, ("id", f.E.Int32), ("size", f.E.Int32));
        ManagedValue Self() => new ArgumentValue(-1, new ByRefRef(type), 64);
        var written = f.One(constructor, new ManagedStore(1, f.Field(Self(), fields[0]), f.Arg(0, f.E.Int32)), new ManagedStore(2, f.Field(Self(), fields[1]), f.Arg(1, f.E.Int32)), new ManagedReturn(3, null));
        var caller = f.Caller(type, ("a", f.E.Int32), ("b", f.E.Int32));
        MethodRef? Proved(MethodAttributes access, bool swapped = false)
        {
            var create = f.E.AddMethod(icon, "Create", access | MethodAttributes.Static, type, ("size", f.E.Int32), ("id", f.E.Int32));
            var wrapper = f.One(create, new ManagedReturn(1, new NewObjectValue(Env.Ref(constructor), [f.Arg(1, f.E.Int32), swapped ? f.Int(7) : f.Arg(0, f.E.Int32)]) { Transparent = true }));
            MethodRecoveryResult? Summary(MethodRef m) => m.Method == constructor ? new(m, 0x100, written, []) : m.Method == create ? new(m, 0x100, wrapper, []) : null;
            Recovery.Inlining.Program? Template(MethodRef m) => Summary(m)?.Body is { } body ? Recovery.Inlining.Program.Compile(body, f.E.Types) : null;
            var summaries = new TemplateSummaries(f.E.Types, new InlineEvidence(f.E.Types, Env.Ref(caller), Summary));
            var proved = summaries.Prove(type, [([Env.Ref(fields[0])], f.Arg(0, f.E.Int32)), ([Env.Ref(fields[1])], f.Arg(1, f.E.Int32))], Template);
            return proved is { Factory: true } made && !(made.Arguments is [ArgumentValue { Index: 1 }, ArgumentValue { Index: 0 }]) ? null : proved?.Constructor;
        }
        check.True(Proved(MethodAttributes.Public) is { Method.Name: "Create" }, "访问权限：构造函数不公开时写成工厂方法的调用，实参按工厂方法的次序");
        icon.Methods = [constructor];
        check.True(Proved(MethodAttributes.Private) is { Method.Name: ".ctor" }, "访问权限：工厂方法也不公开时不用它");
        icon.Methods = [constructor];
        check.True(Proved(MethodAttributes.Public, swapped: true) is { Method.Name: ".ctor" }, "访问权限：工厂方法写的值不同时不用它");
    }

    /// <summary>引用类型的构造函数不公开时，调用方里的 newobj 是内联进来的工厂方法。</summary>
    private static void Access_ObjectFromFactory(Assertions check)
    {
        var f = new Lab();
        var style = f.Class("Style");
        var type = Env.Ref(style);
        var constructor = f.E.AddMethod(style, ".ctor", MethodAttributes.Private | MethodAttributes.RTSpecialName, f.E.Void, ("id", f.E.Int32));
        var get = f.Method(style, "Get", type, ("id", f.E.Int32));
        var caller = f.Caller(type, ("id", f.E.Int32));
        bool Folded(ManagedValue passed)
        {
            var made = f.Local(1, type);
            return Lab.Found(f.Fold(caller, f.One(caller, f.Let(0x10, made, new NewObjectValue(Env.Ref(constructor), [f.Arg(0, f.E.Int32)]) { Pending = Denied(0x10) }), new ManagedReturn(0x11, made)),
                (get, f.One(get, f.Let(1, f.Local(5, type), new NewObjectValue(Env.Ref(constructor), [passed])), new ManagedReturn(2, f.Local(5, type))))), get) is not null;
        }
        check.True(Folded(f.Arg(0, f.E.Int32)), "访问权限：不公开的构造写成工厂方法的调用");
        check.True(!Folded(f.Null(f.E.Int32)), "访问权限：工厂方法传给构造函数的实参不同时不折回");
    }

    /// <summary>if (cert.IsEmpty)：数组的判空是模板自己的检查，形参到返回时才绑定，出口要越过它。</summary>
    private static void Access_TemplateChecksAfterReturn(Assertions check)
    {
        foreach (var reused in new[] { false, true })
        {
            var f = new Lab();
            var cert = f.Class("Cert");
            var type = Env.Ref(cert);
            var entries = f.E.AddField(cert, "entries", FieldAttributes.Private, new ArrayRef(f.Object, 1));
            var empty = f.Instance(cert, "get_IsEmpty", f.E.Bool);
            var caller = f.Caller(f.E.Int32, ("c", type));
            (LocalValue list, LocalValue count) = (f.Local(1, entries.Type), f.Local(2, f.E.Int32));
            var template = f.One(empty, f.Let(1, list, f.Field(new ArgumentValue(-1, type, 64), entries)), f.Let(2, count, new ArrayLengthValue(list, f.E.Int32, 32)), new ManagedReturn(3, f.Equal(count, f.Int(0))));
            var result = f.Fold(caller, f.Blocks(caller,
                (0x10, [new ManagedBranch(0x10, f.Equal(f.Arg(0, type), f.Null(type)), Lab.To(0x40), Lab.To(0x20))]),
                (0x20, [f.Let(0x20, list, f.Field(f.Arg(0, type), entries, 0x20)), new ManagedJump(0x21, Lab.To(0x28))]),
                (0x28, [f.Let(0x28, count, new ArrayLengthValue(list, f.E.Int32, 32)), new ManagedBranch(0x29, f.Equal(count, f.Int(0)), Lab.To(0x40), Lab.To(0x30))]),
                (0x30, [new ManagedReturn(0x30, reused ? count : f.Int(1))]),
                (0x40, [new ManagedReturn(0x40, f.Int(0))])), (empty, template));
            check.Equal(!reused, Lab.Found(result, empty) is not null, reused ? "访问权限：长度之后还要用，属性只给出真假，不折回" : "访问权限：调用方对数组的判空就是模板做过的那一次");
        }
    }

    /// <summary>if (events.HasAny) Use(true)，HasAny =&gt; first != null || second != null：调用之前的判空也是模板自己的，要一起收进去，不能剩在 callvirt 前面。</summary>
    private static void Access_NullCheckBelongsToCall(Assertions check)
    {
        var f = new Lab();
        var events = f.Class("Events");
        var type = Env.Ref(events);
        var fields = new[] { "first", "second" }.Select(n => f.E.AddField(events, n, FieldAttributes.Private, f.Object)).ToArray();
        var any = f.Instance(events, "get_HasAny", f.E.Bool);
        var self = new ArgumentValue(-1, type, 64);
        var (first, second, held, boxed) = (f.Local(1, f.Object), f.Local(2, f.Object), f.Local(3, type), f.Local(4, f.Object));
        var template = f.Blocks(any,
            (1, [f.Let(1, first, f.Field(self, fields[0])), new ManagedBranch(2, f.Equal(first, f.Null(f.Object)), Lab.To(4), Lab.To(8))]),
            (4, [f.Let(4, second, f.Field(self, fields[1])), new ManagedReturn(5, f.Equal(second, f.Null(f.Object), Cond.Ne))]),
            (8, [new ManagedReturn(8, new ConstantValue(1, f.E.Bool, 8))]));
        var caller = f.Caller(f.E.Void);
        var result = f.Fold(caller, f.Blocks(caller,
            (0x10, [f.Call(0x10, f.Method(f.Pool, "Find", type), held, null), new ManagedJump(0x11, Lab.To(0x12))]),
            (0x12, [f.Let(0x12, first, f.Field(held, fields[0], 0x12)), new ManagedBranch(0x13, f.Equal(first, f.Null(f.Object)), Lab.To(0x18), Lab.To(0x20))]),
            (0x18, [f.Let(0x18, second, f.Field(held, fields[1], 0x18)), new ManagedBranch(0x19, f.Equal(second, f.Null(f.Object)), Lab.To(0x30), Lab.To(0x20))]),
            (0x20, [f.Let(0x20, boxed, new BoxValue(new ConstantValue(1, f.E.Bool, 8), f.E.Bool, f.Object)), f.Call(0x21, f.Use, null, null, boxed), new ManagedJump(0x22, Lab.To(0x30))]),
            (0x30, [new ManagedReturn(0x30, null)])), (any, template));
        check.True(Lab.Found(result, any) is not null && !result.Body.Blocks.SelectMany(b => b.Statements).OfType<ManagedCheck>().Any(), "访问权限：接收者的判空归到折回的调用里");
    }

    /// <summary>IsDone =&gt; done || Result != null：两条返回路径去同一个地方，要走过对返回值的判断才对得上。</summary>
    private static void Access_ReturnedTruthDecides(Assertions check)
    {
        foreach (var agree in new[] { true, false })
        {
            var f = new Lab();
            var operation = f.Class("Operation");
            var type = Env.Ref(operation);
            var done = f.E.AddField(operation, "done", FieldAttributes.Private, f.E.Bool);
            var outcome = f.E.AddField(operation, "Result", FieldAttributes.Public, f.Object);
            var isDone = f.Instance(operation, "get_IsDone", f.E.Bool);
            var self = new ArgumentValue(-1, type, 64);
            var template = f.Blocks(isDone,
                (1, [f.Let(1, f.Local(1, f.E.Bool), f.Field(self, done)), new ManagedBranch(2, f.Local(1, f.E.Bool), Lab.To(8), Lab.To(4))]),
                (4, [f.Let(4, f.Local(2, f.Object), f.Field(self, outcome)), new ManagedReturn(5, f.Equal(f.Local(2, f.Object), f.Null(f.Object), Cond.Ne))]),
                (8, [new ManagedReturn(8, new ConstantValue(1, f.E.Bool, 8))]));
            var caller = f.Caller(f.E.Void, ("o", type));
            var (flag, first, second, merged) = (f.Local(1, f.E.Bool), f.Local(2, f.Object), f.Local(3, f.Object), f.Local(4, f.Object));
            var o = f.Arg(0, type);
            var result = f.Fold(caller, f.Blocks(caller,
                (0x10, [f.Let(0x10, flag, f.Field(o, done, 0x10)), new ManagedBranch(0x11, flag, Lab.To(0x20), Lab.To(0x30))]),
                // 反例：done 为真时去的是另一个地方。
                (0x20, [f.Let(0x20, first, f.Field(o, outcome)), agree ? new ManagedJump(0x21, Lab.To(0x40, (merged, first))) : new ManagedJump(0x21, Lab.To(0x50))]),
                (0x30, [f.Let(0x30, second, f.Field(o, outcome)), new ManagedBranch(0x31, f.Equal(second, f.Null(f.Object)), Lab.To(0x50), Lab.To(0x40, (merged, second)))]),
                (0x40, [f.Call(0x40, f.Use, null, null, merged), new ManagedReturn(0x41, null)]),
                (0x50, [f.Call(0x50, f.Look, null, null), new ManagedReturn(0x51, null)])), (isDone, template));
            check.Equal(agree, Lab.Found(result, isDone) is not null, agree ? "访问权限：短路的判断按返回值分到两个去向" : "访问权限：两条返回真的路径去向不同时不折回");
        }
    }

    /// <summary>启动时提前构造的类型没有初始化检查：折回它的实例方法不要求调用方有这次初始化。</summary>
    private static void Access_TypeConstructedAtStartup(Assertions check)
    {
        foreach (var eager in new[] { true, false })
        {
            var f = new Lab();
            var (turn, fields) = f.Open("Turn", ("x", f.E.Int32));
            var type = Env.Ref(turn);
            f.E.AddMethod(turn, ".cctor", MethodAttributes.Private | MethodAttributes.Static | MethodAttributes.RTSpecialName, f.E.Void);
            if (eager)
            {
                var attribute = f.E.AddType(f.E.Core, "Unity.IL2CPP.CompilerServices", "Il2CppEagerStaticClassConstructionAttribute", TypeAttributes.NotPublic | TypeAttributes.Class);
                turn.CustomAttributes = [new CustomAttributeDef(f.E.AddMethod(attribute, ".ctor", MethodAttributes.Public | MethodAttributes.RTSpecialName, f.E.Void), [], [], [])];
            }
            var secret = f.Hidden(f.Pool, "Angles", f.E.Void, ("x", f.E.Int32));
            var instance = f.Instance(turn, "Show", f.E.Void);
            var fixedOne = f.Method(turn, "Reset", f.E.Void);
            ManagedValue X(int owner) => f.Field(new ArgumentValue(owner, new ByRefRef(type), 64), fields[0]);
            var caller = f.Caller(f.E.Void, ("t", new ByRefRef(type)));
            check.Equal(eager, Lab.Found(f.Fold(caller, f.One(caller, f.Secret(0x10, secret, null, null, X(0)), new ManagedReturn(0x11, null)),
                (instance, f.One(instance, f.Call(1, secret, null, null, X(-1)), new ManagedReturn(2, null)))), instance) is not null, $"访问权限：值类型的实例方法，类型{(eager ? "在启动时构造" : "要先初始化")}");
            check.Equal(eager, Lab.Found(f.Fold(caller, f.One(caller, f.Secret(0x10, secret, null, null, f.Int(3)), new ManagedReturn(0x11, null)),
                (fixedOne, f.One(fixedOne, f.Call(1, secret, null, null, f.Int(3)), new ManagedReturn(2, null)))), fixedOne) is not null, $"访问权限：静态方法，类型{(eager ? "在启动时构造" : "要先初始化")}");
            check.Equal(!eager, ClassInitialization.TriggersOnStaticField(turn), "访问权限：启动时构造的类型，读静态字段不触发初始化");
        }
    }

    /// <summary>常量实参代入之后折叠掉了：由得数解出实参；没有哪个数算得出这个得数时不折回。</summary>
    private static void Access_FoldedConstantArgument(Assertions check)
    {
        var f = new Lab();
        var single = f.E.Types.Single;
        var secret = f.Hidden(f.Pool, "Radians", f.E.Void, ("x", single));
        var turn = f.Method(f.Pool, "Turn", f.E.Void, ("degrees", single));
        ManagedValue Number(float value) => new ConstantValue(BitConverter.SingleToUInt32Bits(value), single, 32);
        const float factor = 0.0174532924f;
        float? Solved(BinOp op, float k, float target)
        {
            var caller = f.Caller(f.E.Void);
            var result = f.Fold(caller, f.One(caller, f.Secret(0x10, secret, null, null, Number(target)), new ManagedReturn(0x11, null)),
                (turn, f.One(turn, f.Call(1, secret, null, null, new BinaryValue(op, f.Arg(0, single), Number(k), single, 32)), new ManagedReturn(2, null))));
            return Lab.Found(result, turn)?.Invocation.Arguments is [ConstantValue { Bits: var bits }] ? BitConverter.UInt32BitsToSingle((uint)bits) : null;
        }
        check.True(Solved(BinOp.FMul, factor, 90f * factor) is 90f, "访问权限：由乘积解出角度，取写法最短的数");
        check.True(Solved(BinOp.FMul, factor, 0f) is 0f, "访问权限：由零解出零");
        check.True(Solved(BinOp.FAdd, 1.5f, -0.25f) is -1.75f, "访问权限：由和解出加数");
        check.True(Solved(BinOp.FMul, 3f, BitConverter.UInt32BitsToSingle(0x3f800001)) is { } third && third * 3f == BitConverter.UInt32BitsToSingle(0x3f800001) || Solved(BinOp.FMul, 3f, BitConverter.UInt32BitsToSingle(0x3f800001)) is null, "访问权限：解出的数代回去必须一位不差");
        check.True(Solved(BinOp.FMul, 0f, 1f) is null, "访问权限：没有哪个数乘零得一，不折回");
    }

    /// <summary>(a * b).Length()：值类型的接收者整个在寄存器里，没有地址可绑，先存进新局部。</summary>
    private static void Access_ReceiverWithoutStorage(Assertions check)
    {
        foreach (var whole in new[] { true, false })
        {
            var f = new Lab();
            var (pair, fields) = f.Open("Pair", ("x", f.E.Int32), ("y", f.E.Int32));
            var type = Env.Ref(pair);
            var secret = f.Hidden(pair, "Core", f.E.Void, ("x", f.E.Int32), ("y", f.E.Int32));
            var show = f.Instance(pair, "Show", f.E.Void);
            ManagedValue Part(int i) => f.Field(new ArgumentValue(-1, new ByRefRef(type), 64), fields[i]);
            var caller = f.Caller(f.E.Void, ("a", f.E.Int32), ("b", f.E.Int32));
            ManagedValue Sum(int i) => new BinaryValue(BinOp.Add, f.Arg(i, f.E.Int32), f.Int(5), f.E.Int32, 32);
            var result = f.Fold(caller, f.One(caller, f.Secret(0x10, secret, null, null, Sum(0), Sum(whole ? 1 : 0)), new ManagedReturn(0x11, null)),
                (show, f.One(show, f.Call(1, secret, null, null, Part(0), Part(whole ? 1 : 0)), new ManagedReturn(2, null))));
            var made = result.Body.Blocks.SelectMany(b => b.Statements).OfType<ManagedAssignment>().SingleOrDefault(a => a.Value is ComposedValue);
            check.Equal(whole, Lab.Found(result, show)?.Invocation.Receiver is AddressValue { Target: LocalValue held } && held.Variable.Equals(made?.Target.Variable),
                whole ? "访问权限：没有存储的接收者先写进新局部" : "访问权限：接收者有一个字段看不出是什么时不折回");
        }
    }

    /// <summary>带检查的结构体构造内联之后只剩检查与拼出来的值：没有接收者的位置，写成 new S(...)。</summary>
    private static void Access_ConstructorWithoutStorage(Assertions check)
    {
        foreach (var same in new[] { true, false })
        {
            var f = new Lab();
            var (rule, fields) = f.Struct("Rule", ("month", f.E.Int32), ("day", f.E.Int32));
            var type = Env.Ref(rule);
            var validate = f.Hidden(rule, "Validate", f.E.Void, ("month", f.E.Int32));
            var constructor = f.E.AddMethod(rule, ".ctor", MethodAttributes.Public | MethodAttributes.RTSpecialName, f.E.Void, ("month", f.E.Int32), ("day", f.E.Int32));
            ManagedValue Part(int i) => f.Field(new ArgumentValue(-1, new ByRefRef(type), 64), fields[i]);
            var template = f.One(constructor, f.Call(1, validate, null, null, f.Arg(0, f.E.Int32)), new ManagedStore(2, Part(0), f.Arg(0, f.E.Int32)), new ManagedStore(3, Part(1), f.Arg(1, f.E.Int32)), new ManagedReturn(4, null));
            var caller = f.Caller(type, ("m", f.E.Int32), ("d", f.E.Int32));
            // 反例：检查的是另一个值。
            var composed = new ComposedValue(type, [([Env.Ref(fields[0])], f.Arg(0, f.E.Int32)), ([Env.Ref(fields[1])], f.Arg(1, f.E.Int32))]) { Pending = new PendingAccess(0x11, "内存 字段不可直接写入", true) };
            var result = f.Fold(caller, f.One(caller, f.Secret(0x10, validate, null, null, f.Arg(same ? 0 : 1, f.E.Int32)), new ManagedReturn(0x11, composed)), (constructor, template));
            var made = result.Body.Blocks.SelectMany(b => b.Statements).OfType<ManagedAssignment>().Select(a => a.Value).OfType<NewObjectValue>().SingleOrDefault();
            check.Equal(same, made is { Transparent: true, Arguments: [ArgumentValue { Index: 0 }, ArgumentValue { Index: 1 }] } && result.Holes.Count == 0,
                same ? "访问权限：检查与拼出来的值合成一次构造" : "访问权限：检查的不是写进去的那个值时不折回");
        }
    }

    /// <summary>按值传的结构体只用到一个字段：其余字段取自调用方拿着的同一个整体值。</summary>
    private static void Access_WholeStructArgument(Assertions check)
    {
        foreach (var (held, twins) in new[] { (true, 0), (false, 0), (false, 1), (false, 2) })
        {
            var f = new Lab();
            var (point, fields) = f.Open("Point", ("x", f.E.Int32), ("y", f.E.Int32));
            var type = Env.Ref(point);
            var card = f.Class("Card");
            var rect = f.E.AddField(card, "rect", FieldAttributes.Private, f.Object);
            var place = f.Method(f.Pool, "Place", f.E.Void, ("r", f.Object), ("x", f.E.Int32));
            var move = f.Instance(card, "Move", f.E.Void, ("p", type));
            var self = new ArgumentValue(-1, Env.Ref(card), 64);
            var caller = f.Caller(f.E.Void, ("c", Env.Ref(card)), ("p", held ? type : f.E.Int32));
            ManagedValue x = held ? f.Field(f.Arg(1, type), fields[0]) : f.Arg(1, f.E.Int32);
            // 调用方另外拼过的结构体值，模板用到的字段都对得上。
            ManagedStatement[] other = [.. Enumerable.Range(2, twins).Select(i => f.Let(0x10, f.Local(i, type), new ComposedValue(type, [([Env.Ref(fields[0])], x), ([Env.Ref(fields[1])], f.Int(i))])))];
            ManagedStatement[] later = [.. Enumerable.Range(2, twins).Select(i => f.Call(0x12, place, null, null, f.Null(f.Object), f.Field(f.Local(i, type), fields[1])))];
            var result = f.Fold(caller, f.One(caller, [f.Let(0xf, f.Local(1, f.Object), f.Field(f.Arg(0, Env.Ref(card)), rect, 0xf)), .. other, f.Call(0x11, place, null, null, f.Local(1, f.Object), x), .. later, new ManagedReturn(0x13, null)]),
                (move, f.One(move, f.Let(1, f.Local(5, f.Object), f.Field(self, rect)), f.Call(2, place, null, null, f.Local(5, f.Object), f.Field(f.Arg(0, type), fields[0])), new ManagedReturn(3, null))));
            if (twins > 0) check.Equal(twins == 1, Lab.Found(result, move)?.Invocation.Arguments is [LocalValue or ComposedValue], twins == 1 ? "访问权限：结构体实参取调用方拼好的值" : "访问权限：两个结构体值都对得上，分不出传的是哪一个");
            else check.Equal(held, Lab.Found(result, move)?.Invocation.Arguments is [ArgumentValue { Index: 1 }], held ? "访问权限：结构体实参取调用方的整个值" : "访问权限：调用方只有一个字段的值时不折回");
        }
    }

    /// <summary>属性把三个分量的值转成两个分量返回：调用方只用到这两个时才折回。</summary>
    private static void Access_StructUsedByFields(Assertions check)
    {
        foreach (var third in new[] { false, true })
        {
            var f = new Lab();
            var (space, from) = f.Open("Space", ("x", f.E.Int32), ("y", f.E.Int32), ("z", f.E.Int32));
            var (plane, to) = f.Open("Plane", ("x", f.E.Int32), ("y", f.E.Int32));
            var (enemy, pivot) = (f.Class("Enemy"), (FieldDef?)null);
            pivot = f.E.AddField(enemy, "pivot", FieldAttributes.Private, f.Object);
            var position = f.Method(f.Pool, "Position", Env.Ref(space), ("p", f.Object));
            var take = f.Method(f.Pool, "Take", f.E.Void, ("a", f.E.Int32), ("b", f.E.Int32));
            var current = f.Instance(enemy, "get_Current", Env.Ref(plane));
            var self = new ArgumentValue(-1, Env.Ref(enemy), 64);
            var (p, v) = (f.Local(1, f.Object), f.Local(2, Env.Ref(space)));
            var template = f.One(current, f.Let(1, p, f.Field(self, pivot)), f.Call(2, position, v, null, p),
                new ManagedReturn(3, new ComposedValue(Env.Ref(plane), [([Env.Ref(to[0])], f.Field(v, from[0])), ([Env.Ref(to[1])], f.Field(v, from[1]))])));
            var caller = f.Caller(f.E.Void, ("e", Env.Ref(enemy)));
            var result = f.Fold(caller, f.One(caller, f.Let(0x10, p, f.Field(f.Arg(0, Env.Ref(enemy)), pivot, 0x10)), f.Call(0x11, position, v, null, p), f.Call(0x12, f.Look, null, null),
                f.Call(0x13, take, null, null, f.Field(v, from[0]), f.Field(v, from[third ? 2 : 1])), new ManagedReturn(0x14, null)), (current, template));
            check.Equal(!third, Lab.Found(result, current) is not null, third ? "访问权限：还要用返回值里没有的分量时不折回" : "访问权限：结构体局部只要求用到的分量");
        }
    }

    /// <summary>按值传递的结构体实参在方法里不变：前面判过它的字段非空，隔着别的调用仍然成立。取过地址、可能被改写时不成立。</summary>
    private static void Access_StructArgumentIsStable(Assertions check)
    {
        foreach (var changed in new[] { false, true })
        {
            var f = new Lab();
            var source = f.Class("Source");
            var state = f.E.AddField(source, "state", FieldAttributes.Private, f.E.Int32);
            var (token, fields) = f.Open("Token", ("source", Env.Ref(source)), ("tag", f.E.Int32));
            var type = Env.Ref(token);
            var canceled = f.Instance(source, "get_Canceled", f.E.Bool);
            var self = new ArgumentValue(-1, Env.Ref(source), 64);
            var alter = f.Method(f.Pool, "Alter", f.E.Void, ("t", new ByRefRef(type)));
            var caller = f.Caller(f.E.Int32, ("t", type));
            var (read, own) = (f.Local(1, f.E.Int32), f.Local(5, f.E.Int32));
            ManagedValue Source() => f.Field(f.Arg(0, type), fields[0]);
            var result = f.Fold(caller, f.Blocks(caller,
                (0x10, [new ManagedBranch(0x10, f.Equal(Source(), f.Null(Env.Ref(source))), Lab.To(0x40), Lab.To(0x20))]),
                (0x20, [changed ? f.Call(0x20, alter, null, null, new AddressValue(f.Arg(0, type))) : f.Call(0x20, f.Look, null, null), new ManagedJump(0x21, Lab.To(0x28))]),
                (0x28, [f.Let(0x28, read, f.Field(Source(), state, 0x28)), f.Call(0x29, f.Look, null, null), new ManagedBranch(0x2a, f.Equal(read, f.Int(2), Cond.Slt), Lab.To(0x40), Lab.To(0x30))]),
                (0x30, [new ManagedReturn(0x30, f.Int(1))]), (0x40, [new ManagedReturn(0x40, f.Int(0))])),
                (canceled, f.One(canceled, f.Let(1, own, f.Field(self, state)), f.Call(2, f.Look, null, null), new ManagedReturn(3, f.Equal(own, f.Int(2), Cond.Sge)))));
            var facts = new EntryFacts(Recovery.Inlining.Program.Compile(f.Blocks(caller,
                (0x10, [new ManagedBranch(0x10, f.Equal(Source(), f.Null(Env.Ref(source))), Lab.To(0x40), Lab.To(0x20))]),
                (0x20, [changed ? f.Call(0x20, alter, null, null, new AddressValue(f.Arg(0, type))) : f.Call(0x20, f.Look, null, null), new ManagedReturn(0x21, f.Int(1))]), (0x40, [new ManagedReturn(0x40, f.Int(0))])), f.E.Types)).At(0x20, 1);
            check.Equal(changed ? 0 : 1, facts.Literals.Count, changed ? "访问权限：结构体实参取过地址之后，判过的条件不再成立" : "访问权限：结构体实参判过的条件隔着调用仍成立");
            if (!changed) check.True(Lab.Found(result, canceled)?.Invocation.Receiver is FieldValue, "访问权限：经结构体实参的字段折回实例属性");
        }
        // 先整个抄一份，再改实参的一个字段：抄下来的还是原来的内容。
        foreach (var written in new[] { false, true })
        {
            var f = new Lab();
            var (token, fields) = f.Open("Token", ("source", f.Object), ("tag", f.E.Int32));
            var type = Env.Ref(token);
            var caller = f.Caller(f.E.Int32, ("t", type), ("n", type));
            var copy = f.Local(1, type);
            var facts = new EntryFacts(Recovery.Inlining.Program.Compile(f.One(caller, f.Let(0x10, copy, f.Arg(0, type)),
                new ManagedStore(0x11, f.Field(f.Arg(written ? 0 : 1, type), fields[1]), f.Int(5)), new ManagedReturn(0x12, f.Int(1))), f.E.Types)).At(0, 2);
            check.Equal(!written, facts.Vars.ContainsKey(copy.Variable), written ? "事实：结构体实参改过字段之后，与先前抄下的那一份不同" : "事实：改的是另一个实参");
        }
    }

    /// <summary>
    /// 判过 task.source 非空之后，new Awaiter(ref task) 借用了 task 的地址：构造函数只写新值时，判过的条件仍然成立；
    /// 它改写了 task，或还调用了别的方法时不成立。
    /// </summary>
    private static void Access_ConstructorOnlyReads(Assertions check)
    {
        foreach (var kind in new[] { "只读", "改写", "调用", "没有方法体" })
        {
            var f = new Lab();
            var source = f.Class("Source");
            var (task, parts) = f.Struct("Task", ("source", Env.Ref(source)), ("token", f.E.Int32));
            var (awaiter, held) = f.Struct("Awaiter", ("task", Env.Ref(task)));
            var type = Env.Ref(task);
            var constructor = f.E.AddMethod(awaiter, ".ctor", MethodAttributes.Public | MethodAttributes.SpecialName | MethodAttributes.RTSpecialName, f.E.Void, ("task", new ByRefRef(type)));
            var given = new IndirectValue(new ArgumentValue(0, new ByRefRef(type), 64), type, 0);
            ManagedStatement[] extra = kind switch
            {
                "改写" => [new ManagedStore(2, f.Field(given, parts[0]), f.Null(Env.Ref(source)))],
                "调用" => [f.Call(2, f.Look, null, null)],
                _ => [],
            };
            var template = f.One(constructor, [new ManagedStore(1, f.Field(new ArgumentValue(-1, new ByRefRef(Env.Ref(awaiter)), 64), held[0]), given), .. extra, new ManagedReturn(3, null)]);
            var caller = f.Caller(f.E.Int32, ("sink", new ByRefRef(Env.Ref(awaiter))));
            var local = f.Local(1, type);
            var make = f.Method(f.Pool, "Make", type);
            var body = f.Blocks(caller,
                (0x10, [f.Call(0x10, make, local, null), new ManagedBranch(0x11, f.Equal(f.Field(local, parts[0]), f.Null(Env.Ref(source))), Lab.To(0x40), Lab.To(0x20))]),
                (0x20, [new ManagedStore(0x20, new IndirectValue(new ArgumentValue(0, new ByRefRef(Env.Ref(awaiter)), 64), Env.Ref(awaiter), 0), new NewObjectValue(Env.Ref(constructor), [new AddressValue(local)]) { Transparent = true }),
                    new ManagedReturn(0x21, f.Int(1))]),
                (0x40, [new ManagedReturn(0x40, f.Int(0))]));
            var summaries = new TemplateSummaries(f.E.Types, new InlineEvidence(f.E.Types, Env.Ref(caller), _ => null));
            var compiled = Recovery.Inlining.Program.Compile(template, f.E.Types);
            var facts = new EntryFacts(Recovery.Inlining.Program.Compile(body, f.E.Types), onlyBuilds: m => kind != "没有方法体" && m.Method == constructor && summaries.OnlyBuilds(compiled));
            check.Equal(1, facts.At(0x20, 0).Literals.Count, $"借用给构造函数之前判过的条件（{kind}）");
            check.Equal(kind == "只读" ? 1 : 0, facts.At(0x20, 1).Literals.Count, $"借用给构造函数之后，判过的条件是否还成立（{kind}）");
        }
    }

    /// <summary>
    /// Awaiter.Go 只用 task 的 source 与 token，不读 result。调用方内联了它，手里是整个 task：result 解不出来，但 source 与 token 读自同一个 task，
    /// 传进去的就是它。两段来自不同的 task 时说不出是哪一个。
    /// </summary>
    private static void Access_UnreadLeafComesAlong(Assertions check)
    {
        foreach (var mixed in new[] { false, true })
        {
            var f = new Lab();
            var source = f.Class("Source");
            var (task, parts) = f.Open("Task", ("source", Env.Ref(source)), ("result", f.Object), ("token", f.E.Int32));
            var type = Env.Ref(task);
            var (awaiter, held) = f.Open("Awaiter", ("task", type));
            var hidden = f.Hidden(awaiter, "Send", f.E.Void, ("source", Env.Ref(source)), ("token", f.E.Int32));
            var go = f.Instance(awaiter, "Go", f.E.Void);
            var inside = f.Field(new ArgumentValue(-1, new ByRefRef(Env.Ref(awaiter)), 64), held[0]);
            var template = f.One(go, f.Call(1, hidden, null, null, f.Field(inside, parts[0]), f.Field(inside, parts[2])), new ManagedReturn(2, null));
            var caller = f.Caller(f.E.Void);
            var (one, two) = (f.Local(1, type), f.Local(2, type));
            var (make, look) = (f.Method(f.Pool, "Make", type), f.Method(f.Pool, "Peek", f.E.Void, ("task", new ByRefRef(type))));
            var result = f.Fold(caller, f.One(caller, f.Call(0x10, make, one, null), f.Call(0x11, look, null, null, new AddressValue(one)), f.Call(0x12, make, two, null), f.Call(0x13, look, null, null, new AddressValue(two)),
                f.Secret(0x14, hidden, null, null, f.Field(one, parts[0]), f.Field(mixed ? two : one, parts[2])), new ManagedReturn(0x15, null)), (go, template));
            check.Equal(!mixed, Lab.Found(result, go) is not null, mixed ? "反例：两个字段来自不同的结构体，不能补出没读的那个" : "模板不读的字段随同一个结构体带进去");
        }
    }

    /// <summary>flag = !value：写进去的是常量时，由取反解出实参。</summary>
    private static void Access_NegatedFlag(Assertions check)
    {
        var f = new Lab();
        var thread = f.Class("Worker");
        var type = Env.Ref(thread);
        var (outer, count) = (f.E.AddField(thread, "outer", FieldAttributes.Private, f.E.Bool), f.E.AddField(thread, "count", FieldAttributes.Private, f.E.Int32));
        var set = f.Instance(thread, "Set", f.E.Void, ("count", f.E.Int32), ("current", f.E.Bool));
        var self = new ArgumentValue(-1, type, 64);
        var template = f.One(set, new ManagedStore(1, f.Field(self, count), f.Arg(0, f.E.Int32)), new ManagedStore(2, f.Field(self, outer), new NegatedValue(f.Arg(1, f.E.Bool), f.E.Bool)), new ManagedReturn(3, null));
        foreach (var bits in new[] { 0UL, 1UL })
        {
            var caller = f.Caller(f.E.Void, ("w", type), ("n", f.E.Int32));
            var result = f.Fold(caller, f.One(caller, new ManagedStore(0x10, f.Field(f.Arg(0, type), count, 0x10, true), f.Arg(1, f.E.Int32)), new ManagedStore(0x11, f.Field(f.Arg(0, type), outer, 0x11, true), new ConstantValue(bits, f.E.Bool, 8)), new ManagedReturn(0x12, null)), (set, template));
            check.True(Lab.Found(result, set)?.Invocation.Arguments is [ArgumentValue { Index: 1 }, ConstantValue { Bits: var passed }] && passed == (bits ^ 1), $"访问权限：取反之后写进 {bits}，实参是 {bits ^ 1}");
        }
    }

    /// <summary>值类型里的 base.M()：装箱值直接作接收者；它还有别的用处、或是分派调用时不动。</summary>
    private static void Access_BoxedBaseCall(Assertions check)
    {
        var f = new Lab();
        var (pair, _) = f.Struct("Pair", ("x", f.E.Int32));
        var hash = f.E.AddSlotted(f.E.Val, "GetHashCode", MethodAttributes.Public | MethodAttributes.Virtual, 2, f.E.Int32);
        var caller = f.Instance(pair, "GetHashCode", f.E.Int32);
        var (boxed, result) = (f.Local(1, f.Object), f.Local(2, f.E.Int32));
        ManagedBody Written(bool dispatched, bool again) => BoxedReceivers.Run(f.One(caller, f.Let(1, boxed, new BoxValue(new IndirectValue(new ArgumentValue(-1, new ByRefRef(Env.Ref(pair)), 64), Env.Ref(pair), 0), Env.Ref(pair), f.Object)),
            f.Call(2, hash, result, boxed) with { Invocation = new ManagedInvocation(Env.Ref(hash), boxed, [], dispatched) }, again ? f.Call(3, f.Use, null, null, boxed) : f.Call(3, f.Look, null, null), new ManagedReturn(4, result)));
        bool Direct(ManagedBody body) => body.Blocks[0].Statements[0] is ManagedCall { Invocation.Receiver: BoxValue };
        check.True(Direct(Written(false, false)), "访问权限：base 调用的接收者就是刚装箱的值");
        check.True(!Direct(Written(true, false)), "访问权限：分派调用不改");
        check.True(!Direct(Written(false, true)), "访问权限：装箱结果还有别的用处时不改");
    }

    private static void Access_Terms(Assertions check)
    {
        var f = new Lab();
        var terms = new TermTable(f.E.Types);
        var reference = terms.Atom(AtomKind.Argument, 0, 64);
        var (_, fields) = f.Struct("Pair", ("x", f.E.Int32));
        check.True(ReferenceEquals(terms.Address(terms.ReferenceRoot(reference, FieldPath.Empty)), reference), "访问权限：引用所指整个位置的地址就是这个引用");
        check.True(!ReferenceEquals(terms.Address(terms.ReferenceRoot(reference, terms.Path([Env.Ref(fields[0])]))), reference), "访问权限：引用所指结构体的字段地址不是这个引用");
        ulong Bits(float value) => BitConverter.SingleToUInt32Bits(value);
        check.True(terms.Binary(BinOp.FMul, terms.Constant(Bits(3f), 32), terms.Constant(Bits(0.5f), 32), 32) is { IsConstant: true } product && product.Bits == Bits(1.5f), "访问权限：浮点常量按单精度折叠");
        check.True(terms.Binary(BinOp.FDiv, terms.Constant(Bits(0f), 32), terms.Constant(Bits(0f), 32), 32) is { IsConstant: false }, "访问权限：得数是 NaN 时不折叠");
    }

    private static MethodRecoveryResult Lowered(FoldedCallChecks.Fixture f, MethodDef caller, ProgramFacts facts, params Block[] blocks)
    {
        var method = new MethodRef(caller, [], []);
        var function = new MachineFunction { Entry = 0, Range = new(0, 0x100, CodeRegion.Managed, default), Blocks = [.. blocks] };
        function.Renumber();
        var signature = facts.Abi.Machine(method, out _)!;
        var environment = new MethodEnvironment(method, signature, new CallShapes(facts, facts.Abi, (_, _) => false)) { Layout = new([]) };
        return MethodDecompiler.Lower(new MethodAnalysis(method, 0, signature, function, new(), environment.Layout, ValueModel.Build(function, environment)) { Environment = environment }, f.Types, facts, _ => null, _ => null);
    }

    /// <summary>三个类只有公共接口，分两次汇合：第一次汇合的下界落到 object，合起来仍是这个接口。</summary>
    private static void Access_NestedMergeKeepsInterface(Assertions check)
    {
        foreach (var (name, missing) in new[] { ("三个来源都实现接口", -1), ("里层的一个来源没有实现", 1), ("外层的来源没有实现", 2) })
        {
            var f = new FoldedCallChecks.Fixture();
            var signer = new DefinitionRef(f.AddType("Tests.dll", "ISigner", TypeAttributes.Public | TypeAttributes.Interface | TypeAttributes.Abstract), []);
            var classes = Enumerable.Range(0, 3).Select(i =>
            {
                var type = f.AddType("Tests.dll", "Signer" + i, TypeAttributes.Public);
                if (i != missing) type.Interfaces = [signer];
                return new DefinitionRef(type, []);
            }).ToArray();
            var host = f.AddType("Tests.dll", "Host", TypeAttributes.Public);
            var take = f.AddMethod(host, "Take", MethodAttributes.Public | MethodAttributes.Static, f.Void, 0x06000400, f.Param("s", signer));
            var caller = f.AddMethod(host, "Run", MethodAttributes.Public | MethodAttributes.Static, f.Void, 0x06000401,
                [f.Param("one", f.Types.Boolean), f.Param("two", f.Types.Boolean), .. classes.Select((c, i) => f.Param("s" + i, c))]);
            const ulong entry = 0x4000;
            var facts = f.BuildFacts(new Dictionary<ulong, MethodRef[]> { [entry] = [new(take, [], [])] });
            Expr Argument(int index, int width) => new Use(new Variable(Storage.Gpr(index), 0), width);
            Variable Value(int version) => new(Storage.Gpr(8), version);
            Block Arm(ulong at, int version, int source, ulong next) => new(at) { End = at + 8, Statements = [new Define(at, Value(version), Argument(source, 64)), new Jump(at + 4, next)] };
            var head = new Block(0) { End = 0x8, Statements = [new Branch(4, new Compare(Cond.Ne, Argument(0, 8), Expr.C(0, 8)), 0x8, 0x30)] };
            var inner = new Block(0x8) { End = 0x10, Statements = [new Branch(0xc, new Compare(Cond.Ne, Argument(1, 8), Expr.C(0, 8)), 0x10, 0x18)] };
            var (first, second, third) = (Arm(0x10, 1, 2, 0x20), Arm(0x18, 2, 3, 0x20), Arm(0x30, 4, 4, 0x40));
            var nested = new Block(0x20) { End = 0x28, Statements = [new Phi(0x20, Value(3), [Value(1), Value(2)]), new Jump(0x24, 0x40)] };
            var outer = new Block(0x40) { End = 0x50, Statements = [new Phi(0x40, Value(5), [Value(3), Value(4)]), new Call(0x44, CallKind.Direct, Expr.C(entry, 64)) { Sources = [Storage.Gpr(0)], Arguments = [new Use(Value(5), 64)] }, new Return(0x48)] };
            foreach (var (from, to) in new[] { (head, inner), (head, third), (inner, first), (inner, second), (first, nested), (second, nested), (nested, outer), (third, outer) }) MachineFunction.AddEdge(from, to);
            var passed = Lowered(f, caller, facts, head, inner, first, second, nested, third, outer).Body?.Blocks.SelectMany(b => b.Statements).OfType<ManagedCall>().SingleOrDefault(c => c.Invocation.Method.Method == take)?.Invocation.Arguments[0];
            check.Equal(missing < 0, passed?.Type.Equals(signer) == true, $"访问权限：两层汇合的类型，{name}");
        }
    }

    /// <summary>传的是 Awaiter 的引用，被调方法属于它唯一的字段的类型：两者地址和大小都相同，接收者是那个字段的地址。那个字段不在开头时地址不是它的。</summary>
    private static void Access_ReceiverIsLeadingField(Assertions check)
    {
        foreach (var leading in new[] { true, false })
        {
            var f = new FoldedCallChecks.Fixture();
            TypeDef Struct(string name, int size, params (string Name, TypeRef Type, int Offset)[] members)
            {
                var type = f.AddType("Tests.dll", name, TypeAttributes.Public, valueType: true);
                type.Size = size;
                type.Fields = [.. members.Select((m, i) => new FieldDef { Index = 7000 + i, Owner = type, Name = m.Name, Attributes = FieldAttributes.Public, Type = m.Type, Offset = m.Offset })];
                return type;
            }
            var task = Struct("Task", 8, ("value", f.Int64, 0));
            var held = new DefinitionRef(task, []);
            var awaiter = new DefinitionRef(leading ? Struct("Awaiter", 8, ("task", held, 0)) : Struct("Awaiter", 16, ("state", f.Int64, 0), ("task", held, 8)), []);
            var done = f.AddMethod(task, "Done", MethodAttributes.Public, f.Void, 0x06000400);
            var caller = f.AddMethod(f.AddType("Tests.dll", "Host", TypeAttributes.Public), "Run", MethodAttributes.Public | MethodAttributes.Static, f.Void, 0x06000401, f.Param("a", new ByRefRef(awaiter)));
            const ulong entry = 0x4000;
            var facts = f.BuildFacts(new Dictionary<ulong, MethodRef[]> { [entry] = [new(done, [], [])] });
            var receiver = Lowered(f, caller, facts, new Block(0) { End = 0x10, Statements = [
                new Call(4, CallKind.Direct, Expr.C(entry, 64)) { Sources = [Storage.Gpr(0)], Arguments = [new Use(new Variable(Storage.Gpr(0), 0), 64)] }, new Return(8)] })
                .Body?.Blocks.SelectMany(b => b.Statements).OfType<ManagedCall>().SingleOrDefault(c => c.Invocation.Method.Method == done)?.Invocation.Receiver;
            check.Equal(leading, receiver is AddressValue { Target: FieldValue { Field.Field.Name: "task" } }, leading ? "访问权限：接收者是引用所指结构体开头的字段" : "访问权限：后面的字段地址不同，不取开头");
        }
    }

    /// <summary>几个内部调用登记了同一份实现：写调用方访问得到的那个。</summary>
    private static void Access_InternalCallNames(Assertions check)
    {
        foreach (var (name, access, expected) in new[] { ("有一个可访问", MethodAttributes.Public, true), ("都不可访问", MethodAttributes.Private, false) })
        {
            var f = new FoldedCallChecks.Fixture();
            var owner = f.AddType("Core.dll", "Numbers", TypeAttributes.Public);
            MethodDef Internal(string label, MethodAttributes attributes, uint token) => f.AddMethod(owner, label, attributes | MethodAttributes.Static, f.Int32, token, MethodImplAttributes.InternalCall, f.Param("x", f.Int32));
            MethodDef[] shared = [Internal("Hidden", MethodAttributes.Private, 0x06000400), Internal("Shown", access, 0x06000401)];
            var caller = f.AddMethod(f.AddType("Tests.dll", "Host", TypeAttributes.Public), "Run", MethodAttributes.Public | MethodAttributes.Static, f.Int32, 0x06000402, f.Param("x", f.Int32));
            const ulong entry = 0x4000;
            var facts = f.BuildFacts([], internalCalls: new InternalCallImplementations(new Dictionary<ulong, MethodDef[]> { [entry] = shared }, new HashSet<ulong> { entry }));
            var result = new Variable(Storage.Gpr(0), 1);
            var lowered = Lowered(f, caller, facts, new Block(0) { End = 0x10, Statements = [
                new Call(4, CallKind.Direct, Expr.C(entry, 64)) { Sources = [Storage.Gpr(0)], Arguments = [new Use(new Variable(Storage.Gpr(0), 0), 32)], Results = [Storage.Gpr(0)], Defines = [result] },
                new Return(8) { Pieces = [new(0, new Use(result, 32))] }] });
            var called = lowered.Body?.Blocks.SelectMany(b => b.Statements).OfType<ManagedCall>().Where(c => c.Pending is null).Select(c => c.Invocation.Method.Method).ToArray() ?? [];
            check.Equal(expected, called is [var only] && only == shared[1], $"访问权限：同一实现的几个内部调用，{name}");
        }
    }

    private static ManagedCall Inlined(ManagedCall call) => call with { Inlined = true };

    /// <summary>公开方法自己又内联了私有方法：它的方法体里那次调用已经折回，字段要到私有方法里才看得到。</summary>
    private static void Access_FieldBehindHiddenHelper(Assertions check)
    {
        foreach (var same in new[] { true, false })
        {
            var f = new Lab();
            var box = f.Class("Box");
            var type = Env.Ref(box);
            var secret = f.E.AddField(box, "secret", FieldAttributes.Private, f.E.Int32);
            var core = f.E.AddMethod(box, "GetCore", MethodAttributes.Private, f.E.Int32);
            var get = f.Instance(box, "Get", f.E.Int32);
            var self = new ArgumentValue(-1, type, 64);
            ManagedValue Twice(ManagedValue value) => new BinaryValue(BinOp.Add, value, value, f.E.Int32, 32);
            var (held, own) = (f.Local(1, f.E.Int32), f.Local(5, f.E.Int32));
            var caller = f.Caller(f.E.Int32, ("b", type));
            var result = f.Fold(caller, f.One(caller, f.NotNull(0xf, f.Arg(0, type)), f.Let(0x10, held, f.Field(f.Arg(0, type), secret, 0x10)), new ManagedReturn(0x11, same ? Twice(held) : held)),
                (core, f.One(core, f.Let(1, own, f.Field(self, secret)), new ManagedReturn(2, Twice(own)))),
                (get, f.One(get, Inlined(f.Call(1, core, own, self)), new ManagedReturn(2, own))));
            check.Equal(same, Lab.Found(result, get) is not null, same ? "访问权限：经私有方法读字段的公开方法也是候选" : "访问权限：算出来的不是那个值时不折回");
        }
    }

    /// <summary>包装方法单独编译时真的调用了私有方法，内联进调用方时却连它一起内联了：模板里的这次调用要展开。被调的方法访问得到时，先折回的是它自己。</summary>
    private static void Access_HelperInlinedOnlyInCaller(Assertions check)
    {
        foreach (var (name, access, extra) in new[] { ("私有方法", MethodAttributes.Private, false), ("私有方法里还有别的事件", MethodAttributes.Private, true), ("公开方法", MethodAttributes.Public, false) })
        {
            var f = new Lab();
            var native = f.Hidden(f.Pool, "Native", f.E.Void, ("x", f.E.Int32), ("kind", f.E.Int32));
            var core = f.E.AddMethod(f.Pool, "Core", access | MethodAttributes.Static, f.E.Void, ("x", f.E.Int32));
            var wrapper = f.Method(f.Pool, "Wrapper", f.E.Void, ("x", f.E.Int32));
            var caller = f.Caller(f.E.Void, ("n", f.E.Int32));
            ManagedStatement[] more = extra ? [f.Call(1, f.Look, null, null)] : [];
            var result = f.Fold(caller, f.One(caller, f.Secret(0x10, native, null, null, f.Arg(0, f.E.Int32), f.Int(2)), new ManagedReturn(0x11, null)),
                (core, f.One(core, [.. more, f.Call(2, native, null, null, f.Arg(0, f.E.Int32), f.Int(2)), new ManagedReturn(3, null)])),
                (wrapper, f.One(wrapper, f.Call(1, core, null, null, f.Arg(0, f.E.Int32)), new ManagedReturn(2, null))));
            check.Equal(access == MethodAttributes.Private && !extra, Lab.Found(result, wrapper) is not null, $"访问权限：包装里真实调用的方法在调用方里也内联了，{name}");
            if (access == MethodAttributes.Public) check.True(Lab.Found(result, core) is not null, "访问权限：包装里真实调用的方法访问得到时折回成它自己");
        }
    }

    /// <summary>快路径内联、慢路径仍是真实调用（列表的 Add）：调用方自己也调用了那个私有方法，两次调用要对应，不能把模板里的展开。</summary>
    private static void Access_SlowPathStaysCalled(Assertions check)
    {
        var f = new Lab();
        var list = f.Class("Bag");
        var type = Env.Ref(list);
        var (size, room) = (f.E.AddField(list, "size", FieldAttributes.Private, f.E.Int32), f.E.AddField(list, "room", FieldAttributes.Private, f.E.Int32));
        var slow = f.E.AddMethod(list, "AddWithResize", MethodAttributes.Private, f.E.Void);
        var add = f.Instance(list, "Add", f.E.Void);
        var self = new ArgumentValue(-1, type, 64);
        ManagedValue More(ManagedValue value) => new BinaryValue(BinOp.Add, value, f.Int(1), f.E.Int32, 32);
        ManagedBody Added(MethodDef method, ulong at, ManagedValue bag, bool pending)
        {
            var (n, m) = (f.Local(1, f.E.Int32), f.Local(2, f.E.Int32));
            ulong P(ulong address) => pending ? address : 0;
            return f.Blocks(method,
                (at, [.. pending ? new ManagedStatement[] { f.NotNull(at, bag) } : [], f.Let(at + 1, n, f.Field(bag, size, P(at + 1))), f.Let(at + 2, m, f.Field(bag, room, P(at + 2))), new ManagedBranch(at + 3, f.Equal(n, m, Cond.Ult), Lab.To(at + 8), Lab.To(at + 4))]),
                (at + 4, [f.Call(at + 4, slow, null, bag) with { Pending = pending ? Denied(at + 4) : null }, new ManagedJump(at + 5, Lab.To(at + 10))]),
                (at + 8, [new ManagedStore(at + 8, f.Field(bag, size, P(at + 8), pending), More(n)), new ManagedJump(at + 9, Lab.To(at + 10))]),
                (at + 10, [new ManagedReturn(at + 10, null)]));
        }
        var caller = f.Caller(f.E.Void, ("b", type));
        var result = f.Fold(caller, Added(caller, 0x10, f.Arg(0, type), true), (add, Added(add, 1, self, false)),
            (slow, f.One(slow, f.Call(1, f.Look, null, null), new ManagedStore(2, f.Field(self, room), f.Int(8)), new ManagedReturn(3, null))));
        check.True(Lab.Found(result, add) is not null, "访问权限：慢路径在两边都是真实调用时照常对应");
    }

    /// <summary>写入时位置还用形参表示，之后形参绑定到调用方的对象：读这个对象的字段读到的就是写进去的内容。</summary>
    private static void Access_StorageAfterBinding(Assertions check)
    {
        var f = new Lab();
        var depth = f.E.AddField(f.Class("Gate"), "depth", FieldAttributes.Private, f.E.Int32);
        var terms = new TermTable(f.E.Types);
        var solver = new Solver(terms, f.E.Types);
        var interpreter = new Interpreter(f.E.Types, solver, new InlineEvidence(f.E.Types, Env.Ref(f.Caller(f.E.Void)), _ => null));
        var (formal, argument, other) = (terms.Atom(AtomKind.Formal, 0, 64), terms.Atom(AtomKind.Argument, 0, 64), terms.Atom(AtomKind.Argument, 1, 64));
        var path = terms.Path([Env.Ref(depth)]);
        var side = new SideState { Frames = [] };
        interpreter.Write(side, terms.FieldRoot(formal, path), terms.Constant(7, 32), f.E.Int32);
        Term? Read(Term owner) => interpreter.ReadValue(side, terms.FieldRoot(owner, path), f.E.Int32, false);
        check.True(Read(argument) is null, "存储：形参没有绑定，可能写的是这个对象，内容说不清");
        check.True(solver.Unify(formal, argument) && Read(argument) is { IsConstant: true, Bits: 7 }, "存储：形参绑定之后，写过的就是这个对象的字段");
        check.True(Read(other) is null, "存储：另一个对象可能与它是同一个，内容说不清");
    }

    /// <summary>
    /// 被调方法的两次调用之间，调用方多一次类初始化：类型在前面已经初始化过，它什么也不做，起点要能越过它往回找。还没有初始化过的类型不行。
    /// </summary>
    private static void Access_InitializedBetweenEvents(Assertions check)
    {
        foreach (var before in new[] { true, false })
        {
            var f = new Lab();
            var target = f.Class("Target");
            f.E.AddMethod(target, ".cctor", MethodAttributes.Private | MethodAttributes.Static | MethodAttributes.RTSpecialName, f.E.Void);
            var core = f.Hidden(f.Pool, "Core", f.E.Void);
            var leave = f.Method(f.Pool, "Leave", f.E.Void);
            ManagedStatement Initialize(ulong at) => new ManagedCall(at, new ManagedInvocation(Env.Ref(f.E.RunCctor), null, [new TypeHandleValue(Env.Ref(target), f.E.Types.RuntimeTypeHandle, 64)], false), null);
            var caller = f.Caller(f.E.Void);
            var result = f.Fold(caller, f.One(caller, [.. before ? new[] { Initialize(0x10) } : [], f.Call(0x11, f.Look, null, null), Initialize(0x12), f.Secret(0x13, core, null, null), new ManagedReturn(0x14, null)]),
                (leave, f.One(leave, f.Call(1, f.Look, null, null), f.Call(2, core, null, null), new ManagedReturn(3, null))));
            check.Equal(before, Lab.Found(result, leave) is not null, before ? "访问权限：已经做过的类初始化不妨碍折回" : "访问权限：中间真的初始化了一个类型");
        }
    }

    /// <summary>对不上的尝试在起点的事实相同时不必重试：哪一种事实不同都要重试。</summary>
    private static void Access_SameFacts(Assertions check)
    {
        var f = new Lab();
        var (one, two) = (f.Local(1, f.E.Int32), f.Local(2, f.E.Int32));
        var changes = new (string Name, Action<EntryFacts.State> Change)[]
        {
            ("局部的定义", s => s.Vars[one.Variable] = f.Int(1)), ("位置的内容", s => s.Known[one] = two), ("判断过的条件", s => s.Literals[one] = true), ("非空的局部", s => s.NonNull.Add(one.Variable)),
            ("非空的实参", s => s.NonNullArgs.Add(0)), ("交出过的局部", s => s.Escaped.Add(one.Variable)), ("交出过的实参", s => s.EscapedArgs.Add(0)), ("初始化过的类型", s => s.Initialized.Add(f.Object)), ("事实作废", s => s.Detached = true),
        };
        foreach (var (name, change) in changes)
        {
            var (x, y) = (new EntryFacts.State(), new EntryFacts.State());
            change(x);
            check.True(!x.Same(y) && !y.Same(x) && x.Copy().Same(x), $"事实比较：{name}");
        }
        var (left, right) = (new EntryFacts.State(), new EntryFacts.State());
        (left.Vars[one.Variable], right.Vars[one.Variable]) = (f.Int(1), f.Int(2));
        check.True(!left.Same(right), "事实比较：同一个局部的定义不同");
    }

    /// <summary>连加的次序：编译器按各处的情形重排，单独编译与内联出来的不同。逐项对应，少一项、多一项都不行；减法与浮点不能重排。</summary>
    private static void Access_ReorderedSum(Assertions check)
    {
        foreach (var (name, op, repeated) in new[] { ("连加", BinOp.Add, false), ("异或", BinOp.Xor, false), ("有一项不同", BinOp.Add, true), ("浮点加", BinOp.FAdd, false), ("连减", BinOp.Sub, false) })
        {
            var f = new Lab();
            var number = op == BinOp.FAdd ? f.E.Types.Single : f.E.Int32;
            var (type, fields) = f.Struct("Colour", ("r", number), ("g", number), ("b", number));
            var colour = Env.Ref(type);
            var core = f.Hidden(f.Pool, "Mix", f.E.Void, ("n", number));
            var blend = f.Method(f.Pool, "Blend", f.E.Void, ("c", colour));
            ManagedValue Two(ManagedValue left, ManagedValue right) => new BinaryValue(op, left, right, number, 32);
            ManagedValue Part(int i) => f.Field(f.Arg(0, colour), fields[i]);
            var caller = f.Caller(f.E.Void, ("c", colour));
            var result = f.Fold(caller, f.One(caller, f.Secret(0x10, core, null, null, Two(Two(Part(2), Part(repeated ? 2 : 0)), Part(1))), new ManagedReturn(0x11, null)),
                (blend, f.One(blend, f.Call(1, core, null, null, Two(Two(Part(1), Part(2)), Part(0))), new ManagedReturn(2, null))));
            check.Equal(!repeated && op is BinOp.Add or BinOp.Xor, Lab.Found(result, blend) is not null, "访问权限：实参里几项的次序不同，" + name);
        }
        var terms = new TermTable(new Lab().E.Types);
        Term Atom(int id) => terms.Atom(AtomKind.Argument, id, 32);
        var (x, y, z) = (Atom(1), Atom(2), Atom(3));
        Term Op(BinOp op, Term left, Term right) => terms.Binary(op, left, right, 32);
        check.True(ReferenceEquals(Op(BinOp.Xor, Op(BinOp.Xor, x, y), z), Op(BinOp.Xor, x, Op(BinOp.Xor, z, y))), "项：连续的异或不看次序");
        check.True(ReferenceEquals(Op(BinOp.Xor, Op(BinOp.Xor, x, y), x), y) && ReferenceEquals(Op(BinOp.Or, Op(BinOp.Or, x, y), x), Op(BinOp.Or, y, x)), "项：异或里成对的项消去，或里重复的项只留一个");
        check.True(ReferenceEquals(Op(BinOp.Add, Op(BinOp.Add, x, terms.Constant(3, 32)), Op(BinOp.Add, y, terms.Constant(4, 32))), Op(BinOp.Add, Op(BinOp.Add, y, x), terms.Constant(7, 32))), "项：连加里的常量合成一个");
        check.True(!ReferenceEquals(Op(BinOp.Add, Op(BinOp.Add, x, y), y), Op(BinOp.Add, x, y)), "反例：连加里重复的项各算一次");
    }

    /// <summary>object 的位置与 int 的位置不会是同一处：写其中一个不影响另一个，编译器可以把读取提到写入之前。</summary>
    private static void Access_ObjectAndNumberPlaces(Assertions check)
    {
        foreach (var same in new[] { false, true })
        {
            var f = new Lab();
            var written = same ? (TypeRef)f.E.Int32 : f.Object;
            var core = f.Hidden(f.Pool, "Core", f.E.Void, ("n", f.E.Int32));
            var set = f.Method(f.Pool, "Set", f.E.Void, ("to", new ByRefRef(written)), ("value", written), ("n", new ByRefRef(f.E.Int32)));
            ManagedValue Place(int index, TypeRef type) => new IndirectValue(new ArgumentValue(index, new ByRefRef(type), 64), type, f.Width(type));
            var caller = f.Caller(f.E.Void, ("to", new ByRefRef(written)), ("value", written), ("n", new ByRefRef(f.E.Int32)));
            var read = f.Local(1, f.E.Int32);
            var result = f.Fold(caller, f.One(caller, f.Let(0x10, read, Place(2, f.E.Int32)), new ManagedStore(0x11, Place(0, written), f.Arg(1, written)), f.Secret(0x12, core, null, null, read), new ManagedReturn(0x13, null)),
                (set, f.One(set, new ManagedStore(1, Place(0, written), f.Arg(1, written)), f.Call(2, core, null, null, Place(2, f.E.Int32)), new ManagedReturn(3, null))));
            check.Equal(!same, Lab.Found(result, set) is not null, same ? "访问权限：两处都是 int，可能是同一处，不能调换" : "访问权限：对象与数的位置不重叠，读写可以调换");
        }
    }

    /// <summary>不会失败的转换：已经检查过的、向上的。会失败的转换多一条抛出的路径。</summary>
    private static void Access_KnownCast(Assertions check)
    {
        foreach (var (name, known, up, test) in new[] { ("前面检查过", true, false, false), ("向上转换", false, true, false), ("可能失败", false, false, false), ("判断向上的类型", false, true, true), ("判断更具体的类型", false, false, true) })
        {
            var f = new Lab();
            var (low, high) = (Env.Ref(f.Class("Leaf", f.Object)), f.Object);
            var (from, to) = up ? ((TypeRef)low, (TypeRef)high) : (high, low);
            var core = f.Hidden(f.Pool, "Core", f.E.Void, ("x", to));
            var send = f.Method(f.Pool, "Send", f.E.Void, ("x", from));
            var caller = f.Caller(f.E.Void, ("x", from));
            var result = f.Fold(caller, f.One(caller, f.Secret(0x10, core, null, null, f.Arg(0, from)), new ManagedReturn(0x11, null)),
                (send, f.One(send, f.Call(1, core, null, null, test ? new IsInstValue(f.Arg(0, from), to) : new CheckedCastValue(f.Arg(0, from), to) { Known = known }), new ManagedReturn(2, null))));
            check.Equal(known || up, Lab.Found(result, send) is not null, "访问权限：模板里的类型转换，" + name);
        }
    }

    /// <summary>减到零为止：模板写过计数再读回来，读写之间才由判断定下是哪个对象。写的与读的是同一处。</summary>
    private static void Access_WrittenBeforeBinding(Assertions check)
    {
        foreach (var other in new[] { false, true })
        {
            var f = new Lab();
            var gate = f.Class("Gate");
            var type = Env.Ref(gate);
            var (depth, armed) = (f.E.AddField(gate, "depth", FieldAttributes.Private, f.E.Int32), f.E.AddField(gate, "armed", FieldAttributes.Public, f.E.Bool));
            var leave = f.Method(gate, "Leave", f.E.Void, ("g", type));
            ManagedValue Less(ManagedValue value) => new BinaryValue(BinOp.Add, value, f.Int(-1), f.E.Int32, 32);
            var owner = f.Arg(0, type);
            var (before, after) = (f.Local(1, f.E.Int32), f.Local(2, f.E.Int32));
            var template = f.Blocks(leave,
                (1, [f.Let(1, before, f.Field(owner, depth)), new ManagedStore(2, f.Field(owner, depth), Less(before)), new ManagedBranch(3, f.Equal(f.Field(owner, armed), new ConstantValue(0, f.E.Bool, 8)), Lab.To(8), Lab.To(4))]),
                (4, [f.Let(4, after, f.Field(owner, depth)), new ManagedBranch(5, f.Equal(after, f.Int(0), Cond.Slt), Lab.To(6), Lab.To(8))]),
                (6, [new ManagedStore(6, f.Field(owner, depth), f.Int(0)), new ManagedJump(7, Lab.To(8))]),
                (8, [new ManagedReturn(8, null)]));
            var caller = f.Caller(f.E.Void, ("a", type), ("b", type));
            var (held, second) = (f.Arg(0, type), f.Arg(other ? 1 : 0, type));
            var result = f.Fold(caller, f.Blocks(caller,
                (0x10, [f.Let(0x11, before, f.Field(held, depth, 0x11)), new ManagedStore(0x12, f.Field(held, depth, 0x12, true), Less(before)),
                    new ManagedBranch(0x13, f.Equal(f.Field(held, armed), new ConstantValue(0, f.E.Bool, 8)), Lab.To(0x18), Lab.To(0x14))]),
                (0x14, [new ManagedBranch(0x14, f.Equal(Less(before), f.Int(0), Cond.Slt), Lab.To(0x16), Lab.To(0x18))]),
                (0x16, [new ManagedStore(0x16, f.Field(second, depth, 0x16, true), f.Int(0)), new ManagedJump(0x17, Lab.To(0x18))]),
                (0x18, [new ManagedReturn(0x18, null)])), (leave, template));
            check.Equal(!other, Lab.Found(result, leave) is not null, other ? "访问权限：清零的是另一个对象" : "访问权限：写过的位置在绑定之后仍认得是同一处");
        }
    }

    /// <summary>lock 的标志：前一个 lock 已经把它的地址传出过，这一次清零之后，传出过的地址不影响它。被调方能把地址留下时除外。</summary>
    private static void Access_FlagPassedBefore(Assertions check)
    {
        foreach (var (kept, cleared) in new[] { (false, true), (true, true), (false, false) })
        {
            var f = new Lab();
            var reference = new ByRefRef(f.E.Bool);
            var core = f.Hidden(f.Pool, "TakeCore", f.E.Void, ("taken", reference));
            var take = f.Method(f.Pool, "Take", f.E.Void, ("taken", reference));
            var first = f.Method(f.Pool, "First", kept ? new PointerRef(f.E.Bool) : f.E.Void, ("taken", reference));
            var flag = new ArgumentValue(0, reference, 64);
            var template = f.Blocks(take,
                (1, [new ManagedBranch(1, f.Equal(new IndirectValue(flag, f.E.Bool, 8), new ConstantValue(0, f.E.Bool, 8), Cond.Ne), Lab.To(4), Lab.To(2))]),
                (2, [f.Call(2, core, null, null, flag), new ManagedReturn(3, null)]),
                (4, [f.Call(4, f.Look, null, null), new ManagedReturn(5, null)]));
            var caller = f.Caller(f.E.Void);
            var taken = f.Local(1, f.E.Bool);
            var result = f.Fold(caller, f.Blocks(caller,
                (0x10, [f.Let(0x10, taken, new ConstantValue(0, f.E.Bool, 8)), f.Call(0x11, first, null, null, new AddressValue(taken)), .. cleared ? new ManagedStatement[] { f.Let(0x12, taken, new ConstantValue(0, f.E.Bool, 8)) } : [], f.Call(0x13, f.Look, null, null), new ManagedJump(0x14, Lab.To(0x20))]),
                (0x20, [f.Secret(0x20, core, null, null, new AddressValue(taken)), new ManagedReturn(0x21, null)])), (take, template));
            check.Equal(!kept && cleared, Lab.Found(result, take) is not null, !cleared ? "访问权限：前一次调用可能改过标志，没有重新清零" : kept ? "访问权限：标志的地址被留下过，清零之后仍可能被改" : "访问权限：标志的地址只在之前那次调用里有效");
        }
    }

    /// <summary>集合的 MoveNext：越界时清标志返回假，否则前进一格、置标志返回真。</summary>
    private sealed class WalkerFixture
    {
        public readonly Lab F = new();
        public readonly DefinitionRef Type;
        public readonly FieldDef Index, Count, Valid;
        public readonly MethodDef Next;
        public readonly ManagedBody Template;
        /// <param name="lying">走完时也返回 true：返回值不再等于写过的标志。</param>
        public WalkerFixture(bool lying = false)
        {
            var walker = F.Class("Walker");
            Type = Env.Ref(walker);
            (Index, Count, Valid) = (F.E.AddField(walker, "index", FieldAttributes.Private, F.E.Int32), F.E.AddField(walker, "count", FieldAttributes.Private, F.E.Int32), F.E.AddField(walker, "valid", FieldAttributes.Private, F.E.Bool));
            Next = F.Instance(walker, "MoveNext", F.E.Bool);
            var self = new ArgumentValue(-1, Type, 64);
            var (i, n) = (F.Local(5, F.E.Int32), F.Local(6, F.E.Int32));
            Template = F.Blocks(Next,
                (1, [F.Let(1, n, F.Field(self, Count)), F.Let(2, i, F.Field(self, Index)), new ManagedBranch(3, F.Equal(i, n, Cond.Slt), Lab.To(8), Lab.To(4))]),
                (4, [new ManagedStore(4, F.Field(self, Valid), Flag(0)), new ManagedReturn(5, Flag(lying ? 1ul : 0ul))]),
                (8, [new ManagedStore(8, F.Field(self, Index), More(i)), new ManagedStore(9, F.Field(self, Valid), Flag(1)), new ManagedReturn(10, Flag(1))]));
        }
        public ManagedValue Flag(ulong bit) => new ConstantValue(bit, F.E.Bool, 8);
        public ManagedValue More(ManagedValue value) => new BinaryValue(BinOp.Add, value, F.Int(1), F.E.Int32, 32);
        /// <summary>while (w.MoveNext()) Look(); 其中 MoveNext 已经内联；folded 时退出的一边先折回成了一次单独的调用。</summary>
        public (MethodDef Method, ManagedBody Body) Loop(bool folded, int step = 1)
        {
            var caller = F.Caller(F.E.Void, ("w", Type));
            var w = F.Arg(0, Type);
            var (i, n) = (F.Local(1, F.E.Int32), F.Local(2, F.E.Int32));
            ManagedStatement leave = folded ? Inlined(F.Call(0x40, Next, F.Local(3, F.E.Bool), w) with { Invocation = new ManagedInvocation(Env.Ref(Next), w, [], true) })
                : new ManagedStore(0x40, F.Field(w, Valid, 0x40, true), Flag(0));
            return (caller, F.Blocks(caller,
                (0x10, [new ManagedJump(0x10, Lab.To(0x20))]),
                (0x20, [F.Let(0x20, n, F.Field(w, Count, 0x20)), F.Let(0x21, i, F.Field(w, Index, 0x21)), new ManagedBranch(0x22, F.Equal(i, n, Cond.Sge), Lab.To(0x40), Lab.To(0x30))]),
                (0x30, [new ManagedStore(0x30, F.Field(w, Index, 0x30, true), new BinaryValue(BinOp.Add, i, F.Int(step), F.E.Int32, 32)), new ManagedStore(0x31, F.Field(w, Valid, 0x31, true), Flag(1)), F.Call(0x32, F.Look, null, null), new ManagedJump(0x33, Lab.To(0x20))]),
                (0x40, [leave, new ManagedReturn(0x41, null)])));
        }
    }

    /// <summary>while (w.MoveNext())：被内联的正是循环头，循环里没有别的未改动的块，两侧要能在循环头汇合。</summary>
    private static void Access_LoopCondition(Assertions check)
    {
        foreach (var step in new[] { 1, 2 })
        {
            var w = new WalkerFixture();
            var (caller, body) = w.Loop(false, step);
            var result = w.F.Fold(caller, body, (w.Next, w.Template));
            check.Equal(step == 1, Lab.Found(result, w.Next) is not null, step == 1 ? "访问权限：循环条件里的调用折回" : "访问权限：循环里每次前进的格数不同时不折回");
        }
    }

    /// <summary>退出的一边先折回成了单独的调用：复核时两侧遇到同一个可展开的调用，整体比较只知道返回值相同，要展开才知道是真是假。</summary>
    private static void Access_SmallerPieceFoldedFirst(Assertions check)
    {
        var w = new WalkerFixture();
        var (caller, body) = w.Loop(true);
        var result = w.F.Fold(caller, body, (w.Next, w.Template));
        check.Equal(1, result.Holes.Count > 0 ? -1 : result.Body.Blocks.SelectMany(b => b.Statements).OfType<ManagedCall>().Count(c => c.Invocation.Method.Method == w.Next), "访问权限：已经折回的一小块并进完整的调用");
    }

    /// <summary>while (w.MoveNext()) Use(w.Current)：MoveNext 已经折回，Current 的检查在原生代码里因为刚置过标志而省掉了。中间隔着别的调用时省不掉。</summary>
    private static void Access_FactsFromFoldedCall(Assertions check)
    {
        foreach (var (between, twice, lying) in new[] { (false, false, false), (true, false, false), (false, true, false), (false, false, true) })
        {
            var w = new WalkerFixture(lying);
            var f = w.F;
            var walker = w.Type.Definition;
            var current = f.Instance(walker, "get_Current", f.E.Int32);
            var show = f.Method(f.Pool, "Show", f.E.Void, ("n", f.E.Int32));
            var (self, flag, held) = (new ArgumentValue(-1, w.Type, 64), f.Local(5, f.E.Bool), f.Local(6, f.E.Int32));
            var getter = f.Blocks(current,
                (1, [f.Let(1, flag, f.Field(self, w.Valid)), new ManagedBranch(2, f.Equal(flag, w.Flag(0)), Lab.To(8), Lab.To(4))]),
                (4, [f.Let(4, held, f.Field(self, w.Index)), new ManagedReturn(5, held)]),
                (8, [f.Call(8, f.Look, null, null), new ManagedReturn(9, f.Int(0))]));
            var caller = f.Caller(f.E.Void, ("w", w.Type));
            var (more, read, again) = (f.Local(1, f.E.Bool), f.Local(2, f.E.Int32), f.Local(3, f.E.Bool));
            ManagedStatement[] gap = between ? [f.Call(0x30, f.Look, null, null)] : [];
            ManagedStatement[] Step(ulong at, LocalValue got) => [Inlined(f.Call(at, w.Next, got, f.Arg(0, w.Type))), new ManagedBranch(at + 1, f.Equal(got, w.Flag(0)), Lab.To(0x40), Lab.To(0x30))];
            // 循环常编译成进入之前判断一次、末尾再判断一次：两处各有各的返回值局部，在循环体的开头合流。
            var result = f.Fold(caller, f.Blocks(caller,
                (0x20, Step(0x20, more)),
                (0x30, [.. gap, f.Let(0x31, read, f.Field(f.Arg(0, w.Type), w.Index, 0x31)), f.Call(0x32, show, null, null, read), new ManagedJump(0x33, Lab.To(twice ? 0x38ul : 0x20ul))]),
                (0x38, Step(0x38, again)),
                (0x40, [new ManagedReturn(0x41, null)])), (w.Next, w.Template), (current, getter));
            check.Equal(!between && !lying, Lab.Found(result, current) is not null, lying ? "访问权限：返回值与写过的标志不同，判断过返回值不说明标志是什么" : twice ? "访问权限：两处折回的调用在这里合流，写过的字段相同" : between ? "访问权限：隔着别的调用，标志可能变了，检查不能省" : "访问权限：折回的调用刚写过的字段是什么，之后的证明用得上");
        }
    }

    /// <summary>x = x.Next()：被调方写的是原来那个对象的字段，返回值换成了另一个对象，对它什么也不知道。</summary>
    private static void Access_FactsAboutReplacedHolder(Assertions check)
    {
        foreach (var replaced in new[] { false, true })
        {
            var w = new WalkerFixture();
            var f = w.F;
            var walker = w.Type.Definition;
            var link = f.E.AddField(walker, "link", FieldAttributes.Public, w.Type);
            var (advance, current) = (f.Instance(walker, "Advance", w.Type), f.Instance(walker, "get_Current", f.E.Int32));
            var show = f.Method(f.Pool, "Show", f.E.Void, ("n", f.E.Int32));
            var (self, flag, held, next) = (new ArgumentValue(-1, w.Type, 64), f.Local(5, f.E.Bool), f.Local(6, f.E.Int32), f.Local(7, w.Type));
            var caller = f.Caller(f.E.Void, ("w", w.Type));
            var (walking, other, read) = (f.Local(1, w.Type), f.Local(2, w.Type), f.Local(3, f.E.Int32));
            var result = f.Fold(caller, f.Blocks(caller,
                (0x20, [f.Let(0x1f, walking, f.Arg(0, w.Type)), Inlined(f.Call(0x20, advance, replaced ? walking : other, walking)), new ManagedJump(0x21, Lab.To(0x30))]),
                (0x30, [f.Let(0x31, read, f.Field(walking, w.Index, 0x31)), f.Call(0x32, show, null, null, read), new ManagedReturn(0x33, null)])),
                (advance, f.One(advance, new ManagedStore(1, f.Field(self, w.Valid), w.Flag(1)), f.Let(2, next, f.Field(self, link)), new ManagedReturn(3, next))),
                (current, f.Blocks(current,
                    (1, [f.Let(1, flag, f.Field(self, w.Valid)), new ManagedBranch(2, f.Equal(flag, w.Flag(0)), Lab.To(8), Lab.To(4))]),
                    (4, [f.Let(4, held, f.Field(self, w.Index)), new ManagedReturn(5, held)]),
                    (8, [f.Call(8, f.Look, null, null), new ManagedReturn(9, f.Int(0))]))));
            check.Equal(!replaced, Lab.Found(result, current) is not null, replaced ? "访问权限：局部已经换成了返回值" : "访问权限：局部还是原来那个对象");
        }
    }

    /// <summary>if (bad) Fail(); 编译器知道 Fail 不返回时后面没有代码，恢复成抛出空对象；包装它的方法自己编译时照常返回。</summary>
    private static void Access_CallThatNeverReturns(Assertions check)
    {
        foreach (var returns in new[] { false, true })
        {
            var f = new Lab();
            var fail = f.Hidden(f.Pool, "Fail", f.E.Void);
            var guard = f.Method(f.Pool, "Guard", f.E.Void, ("n", f.E.Int32));
            var thrown = f.Class("Broken", Env.Ref(f.E.NreCtor.Owner));
            var constructor = f.E.AddMethod(thrown, ".ctor", MethodAttributes.Public | MethodAttributes.RTSpecialName, f.E.Void);
            var caller = f.Caller(f.E.Void, ("n", f.E.Int32));
            ManagedValue Bad(int argument) => f.Equal(f.Arg(argument, f.E.Int32), f.Int(3), Cond.Slt);
            var result = f.Fold(caller, f.Blocks(caller,
                    (0x10, [new ManagedBranch(0x10, Bad(0), Lab.To(0x20), Lab.To(0x30))]),
                    (0x20, [f.Secret(0x20, fail, null, null), new ManagedThrow(0x21, f.Null(f.Object))]),
                    (0x30, [f.Call(0x30, f.Look, null, null), new ManagedReturn(0x31, null)])),
                (guard, f.Blocks(guard, (1, [new ManagedBranch(1, Bad(0), Lab.To(2), Lab.To(4))]), (2, [f.Call(2, fail, null, null), new ManagedReturn(3, null)]), (4, [new ManagedReturn(4, null)]))),
                (fail, f.One(fail, returns ? new ManagedReturn(1, null) : new ManagedThrow(1, new NewObjectValue(Env.Ref(constructor), [])))));
            check.Equal(!returns, Lab.Found(result, guard) is not null, returns ? "访问权限：调用可能返回时，后面抛出空对象不能不管" : "访问权限：不返回的调用后面写法不同仍能折回");
        }
    }

    /// <summary>checked((byte)n)：形参与非零常量比较，模板先判断，调用方后判断；常量说明了是同一个检查。</summary>
    private static void Access_RangeTest(Assertions check)
    {
        foreach (var limit in new[] { 255, 127 })
        {
            var f = new Lab();
            var overflow = f.Hidden(f.Pool, "Overflow", f.E.Void);
            var narrow = f.Method(f.Pool, "Narrow", f.E.Int32, ("n", f.E.Int32));
            ManagedBody Checked(MethodDef method, ulong at, int top, bool pending) => f.Blocks(method,
                (at, [new ManagedBranch(at, f.Equal(f.Arg(0, f.E.Int32), f.Int(top), Cond.Ugt), Lab.To(at + 4), Lab.To(at + 8))]),
                (at + 4, [pending ? f.Secret(at + 4, overflow, null, null) : f.Call(at + 4, overflow, null, null), new ManagedThrow(at + 5, f.Null(f.Object))]),
                (at + 8, [new ManagedReturn(at + 8, new BinaryValue(BinOp.And, f.Arg(0, f.E.Int32), f.Int(255), f.E.Int32, 32))]));
            var caller = f.Caller(f.E.Int32, ("n", f.E.Int32));
            var result = f.Fold(caller, Checked(caller, 0x10, limit, true), (narrow, Checked(narrow, 1, 255, false)));
            check.Equal(limit == 255, Lab.Found(result, narrow) is not null, limit == 255 ? "访问权限：与同一个常量比较的检查对得上" : "访问权限：界限不同的检查不是同一个");
        }
    }

    /// <summary>Mark(false)：对形参的判断在内联时折叠掉了，不能拿调用方先前判过的条件去对。</summary>
    private static void Access_FoldedFlagArgument(Assertions check)
    {
        var f = new Lab();
        var holder = f.Class("Holder");
        var type = Env.Ref(holder);
        var handled = f.E.AddField(holder, "handled", FieldAttributes.Private, f.E.Bool);
        var mark = f.Instance(holder, "Mark", f.E.Void, ("final", f.E.Bool));
        var self = new ArgumentValue(-1, type, 64);
        ManagedValue Flag(ulong bit) => new ConstantValue(bit, f.E.Bool, 8);
        ManagedValue Is(ManagedValue value) => f.Equal(value, Flag(0), Cond.Ne);
        var (own, read) = (f.Local(5, f.E.Bool), f.Local(1, f.E.Bool));
        var template = f.Blocks(mark,
            (1, [f.Let(1, own, f.Field(self, handled)), new ManagedBranch(2, Is(own), Lab.To(10), Lab.To(4))]),
            (4, [new ManagedBranch(4, Is(f.Arg(0, f.E.Bool)), Lab.To(8), Lab.To(6))]),
            (6, [f.Call(6, f.Look, null, null), new ManagedJump(7, Lab.To(8))]),
            (8, [new ManagedStore(8, f.Field(self, handled), Flag(1)), new ManagedJump(9, Lab.To(10))]),
            (10, [new ManagedReturn(10, null)]));
        var caller = f.Caller(f.E.Void, ("h", type));
        var h = f.Arg(0, type);
        var result = f.Fold(caller, f.Blocks(caller,
            (0x10, [f.NotNull(0xf, h), f.Let(0x10, read, f.Field(h, handled, 0x10)), new ManagedBranch(0x11, Is(read), Lab.To(0x30), Lab.To(0x20))]),
            (0x20, [f.Call(0x20, f.Look, null, null), new ManagedStore(0x21, f.Field(h, handled, 0x21, true), Flag(1)), new ManagedJump(0x22, Lab.To(0x30))]),
            (0x30, [new ManagedReturn(0x30, null)])), (mark, template));
        check.True(Lab.Found(result, mark)?.Invocation.Arguments is [ConstantValue { Bits: 0 }], "访问权限：折叠掉的真假实参由走过的一边得出");

        // 模板一开始就判断这个形参：调用方那边最先遇到的判断问的是别的事，不能把它当作形参的内容。
        var leave = f.Instance(holder, "Leave", f.E.Void, ("quiet", f.E.Bool));
        var early = f.Blocks(leave,
            (1, [new ManagedBranch(1, Is(f.Arg(0, f.E.Bool)), Lab.To(2), Lab.To(4))]),
            (2, [f.Call(2, f.Look, null, null), new ManagedJump(3, Lab.To(10))]),
            (4, [f.Let(4, own, f.Field(self, handled)), new ManagedBranch(5, Is(own), Lab.To(10), Lab.To(6))]),
            (6, [new ManagedStore(6, f.Field(self, handled), Flag(1)), new ManagedJump(7, Lab.To(10))]),
            (10, [new ManagedReturn(10, null)]));
        var second = f.Caller(f.E.Void, ("h", type));
        result = f.Fold(second, f.Blocks(second,
            (0x10, [f.NotNull(0xf, h), f.Let(0x10, read, f.Field(h, handled, 0x10)), new ManagedBranch(0x11, Is(read), Lab.To(0x30), Lab.To(0x20))]),
            (0x20, [new ManagedStore(0x21, f.Field(h, handled, 0x21, true), Flag(1)), new ManagedJump(0x22, Lab.To(0x30))]),
            (0x30, [new ManagedReturn(0x30, null)])), (leave, early));
        check.True(Lab.Found(result, leave)?.Invocation.Arguments is [ConstantValue { Bits: 0 }], "访问权限：调用方的判断与真假形参无关");
    }

    /// <summary>方法体从不提到接收者：调用方是实例方法、能在 this 上调用时就写 this；没有 this 时看不出是谁。</summary>
    private static void Access_ReceiverNeverMentioned(Assertions check)
    {
        foreach (var instance in new[] { true, false })
        {
            var f = new Lab();
            var parent = f.Class("Logger");
            var enabled = f.E.AddField(parent, "enabled", FieldAttributes.Private | FieldAttributes.Static, f.E.Bool);
            var print = f.Instance(parent, "Print", f.E.Void, ("text", f.Object));
            ManagedValue Enabled(ulong pending) => new StaticFieldValue(Env.Ref(enabled), f.E.Bool, 8) { Pending = pending == 0 ? null : new PendingAccess(pending, "内存 静态字段对调用方不可访问", false) };
            ManagedBody Printed(MethodDef method, ulong at, ulong pending) => f.Blocks(method,
                (at, [f.Let(at, f.Local(5, f.E.Bool), Enabled(pending)), new ManagedBranch(at + 1, f.Equal(f.Local(5, f.E.Bool), new ConstantValue(0, f.E.Bool, 8)), Lab.To(at + 6), Lab.To(at + 4))]),
                (at + 4, [f.Call(at + 4, f.Use, null, null, f.Arg(0, f.Object)), new ManagedJump(at + 5, Lab.To(at + 6))]),
                (at + 6, [new ManagedReturn(at + 6, null)]));
            var host = f.E.AddType(f.E.App, "App", "Child", TypeAttributes.Public | TypeAttributes.Class, Env.Ref(parent));
            var caller = instance ? f.Instance(host, "Run", f.E.Void, ("text", f.Object)) : f.Caller(f.E.Void, ("text", f.Object));
            var found = Lab.Found(f.Fold(caller, Printed(caller, 0x10, 0x10), (print, Printed(print, 1, 0))), print);
            check.Equal(instance, found?.Invocation.Receiver is ArgumentValue { Index: -1 }, instance ? "访问权限：不提到接收者的方法在 this 上调用" : "访问权限：没有 this 可用时不折回");
        }
    }

    /// <summary>transition.Time.Hour：只用到按值传入的结构体里的内层结构体，接收者写成那个字段。</summary>
    private static void Access_StructInsideArgument(Assertions check)
    {
        foreach (var hidden in new[] { false, true })
        {
            var f = new Lab();
            var (time, data) = f.Struct("Time", ("data", f.E.Int32));
            var (transition, parts) = hidden ? f.Struct("Transition", ("time", Env.Ref(time)), ("day", f.E.Int32)) : f.Open("Transition", ("time", Env.Ref(time)), ("day", f.E.Int32));
            var hour = f.Instance(time, "get_Hour", f.E.Int32);
            ManagedValue Hour(ManagedValue owner, ulong pending) => new BinaryValue(BinOp.And, f.Field(owner, data[0], pending), f.Int(31), f.E.Int32, 32);
            var caller = f.Caller(f.E.Int32, ("t", Env.Ref(transition)));
            var result = f.Fold(caller, f.One(caller, new ManagedReturn(0x10, Hour(f.Field(f.Arg(0, Env.Ref(transition)), parts[0], hidden ? 0x10UL : 0), 0x10))),
                (hour, f.One(hour, new ManagedReturn(1, Hour(new ArgumentValue(-1, new ByRefRef(Env.Ref(time)), 64), 0)))));
            check.Equal(!hidden, Lab.Found(result, hour) is not null, hidden ? "访问权限：内层结构体的字段也不可访问时不折回" : "访问权限：接收者取按值实参里的内层结构体");
        }
    }

    /// <summary>检查没有抛出，条件此后成立；折回的调用从不返回空时，结果不必再判空。</summary>
    private static void Access_FactsFromChecks(Assertions check)
    {
        foreach (var (name, kind, expected) in new[] { ("转换前检查过类型", 0, true), ("折回的调用返回新建的对象", 1, true), ("折回的调用可能返回空", 2, false), ("没有检查", 3, false) })
        {
            var f = new Lab();
            var item = f.Class("Item");
            var type = Env.Ref(item);
            var constructor = f.E.AddMethod(item, ".ctor", MethodAttributes.Public | MethodAttributes.RTSpecialName, f.E.Void);
            var core = f.E.AddMethod(item, "Core", MethodAttributes.Private, f.E.Void, ("n", f.E.Int32));
            var show = f.Instance(item, "Show", f.E.Void);
            var make = f.Method(item, "Make", type);
            var caller = f.Caller(f.E.Void, ("o", f.Object));
            var (cast, ok) = (f.Local(1, type), f.Local(2, f.E.Bool));
            ManagedValue Cast() => new IsInstValue(f.Arg(0, f.Object), type);
            ManagedStatement[] before = kind switch
            {
                0 => [f.Let(0xc, ok, f.Equal(Cast(), f.Null(f.Object), Cond.Ne)), new ManagedCheck(0xd, f.Equal(ok, new ConstantValue(0, f.E.Bool, 8)), Env.Ref(f.E.NreCtor)), f.Let(0xe, cast, Cast())],
                3 => [f.Let(0xe, cast, Cast())],
                _ => [Inlined(f.Call(0xe, make, cast, null))],
            };
            var held = f.Local(5, type);
            var made = f.One(make, kind == 2 ? f.Let(1, held, f.Null(type)) : f.Let(1, held, new NewObjectValue(Env.Ref(constructor), [])), new ManagedReturn(2, held));
            var result = f.Fold(caller, f.Blocks(caller, (0xc, [.. before, f.Call(0xf, f.Look, null, null), new ManagedJump(0xf, Lab.To(0x10))]), (0x10, [f.Secret(0x10, core, null, cast, f.Int(1)), new ManagedReturn(0x11, null)])),
                (make, made), (show, f.One(show, f.Call(1, core, null, new ArgumentValue(-1, type, 64), f.Int(1)), new ManagedReturn(2, null))));
            check.Equal(expected, Lab.Found(result, show) is not null, $"访问权限：接收者非空的依据，{name}");
        }
    }

    /// <summary>值传递的副本被省掉，直接传调用方自己的局部的地址：这个局部此后不再用时才成立，否则被调方的改写会丢。</summary>
    private static void Access_ReferenceToExistingLocal(Assertions check)
    {
        foreach (var used in new[] { false, true })
        {
            var f = new Lab();
            var (ray, fields) = f.Open("Ray", ("x", f.E.Int32), ("y", f.E.Int32));
            var type = Env.Ref(ray);
            var core = f.Hidden(f.Pool, "CastCore", f.E.Int32, ("r", new ByRefRef(type)));
            var cast = f.Method(f.Pool, "Cast", f.E.Int32, ("r", type));
            var make = f.Method(f.Pool, "Make", type);
            var show = f.Method(f.Pool, "Show", f.E.Void, ("n", f.E.Int32));
            var caller = f.Caller(f.E.Void);
            var (held, hit, copy) = (f.Local(1, type), f.Local(2, f.E.Int32), f.Local(5, type));
            var result = f.Fold(caller, f.One(caller, f.Call(0x10, make, held, null), f.Call(0x11, show, null, null, f.Field(held, fields[0])), f.Secret(0x12, core, hit, null, new AddressValue(held)),
                    f.Call(0x13, show, null, null, hit), f.Call(0x14, show, null, null, used ? f.Field(held, fields[1]) : f.Int(0)), new ManagedReturn(0x15, null)),
                (cast, f.One(cast, f.Let(1, copy, f.Arg(0, type)), f.Call(2, core, f.Local(6, f.E.Int32), null, new AddressValue(copy)), new ManagedReturn(3, f.Local(6, f.E.Int32)))));
            check.Equal(!used, Lab.Found(result, cast) is not null, used ? "访问权限：传过地址的局部之后还要用时不折回" : "访问权限：直接传自己局部的地址，等同于按值传递");
        }
    }

    /// <summary>
    /// 复核直接比较两份方法体：传给被调方的单元内容要相同，被调方写过的单元、改写过的区域还要读的局部，在汇合处也要相同。
    /// </summary>
    private static void Access_ComparedStorage(Assertions check)
    {
        var f = new Lab();
        var (fill, show) = (f.Method(f.Pool, "Fill", f.E.Void, ("n", new ByRefRef(f.E.Int32))), f.Method(f.Pool, "Show", f.E.Void, ("n", f.E.Int32)));
        var caller = f.Caller(f.E.Void);
        var (x, y, w) = (f.Local(1, f.E.Int32), f.Local(2, f.E.Int32), f.Local(3, f.E.Int32));
        // 0x10 是改写过的块；0x20 两边是同一个块对象，在这里汇合。
        bool Same(ManagedStatement[] before, ManagedStatement[] after, params ManagedStatement[] rest)
        {
            var shared = new ManagedBlock(0x20, rest is [.., ManagedJump] ? rest : [.. rest, new ManagedReturn(0x2f, null)]);
            var terms = new TermTable(f.E.Types);
            var interpreter = new Interpreter(f.E.Types, new Solver(terms, f.E.Types), new InlineEvidence(f.E.Types, Env.Ref(caller), _ => null));
            // 局部在入口的内容两边相同，不论它在哪一份里取过地址。
            SideState Side(ManagedStatement[] statements)
            {
                var program = Cpp2CS.Recovery.Inlining.Program.Compile(new(Env.Ref(caller), [new ManagedBlock(0x10, statements), shared]), f.E.Types);
                return new SideState
                {
                    Frames = [new Frame { Program = program, Id = 0, Unit = program.BlockUnits[program.Entry], Op = 0, Arguments = [terms.Zero64], Temps = new Term[Math.Max(1, program.Temps)] }],
                    Entry = local => terms.Read(0, terms.CellRoot(0, local.Variable, FieldPath.Empty), 32, false), Unchanged = new HashSet<ulong> { 0x20 },
                };
            }
            var path = new JointPath { A = Side(before), B = Side(after) };
            return new Joint(interpreter, _ => null, JointMode.Validation).Run(path, true) is { Count: > 0 } outcomes && outcomes.All(o => o.Success);
        }
        ManagedCall Fill(LocalValue local) => f.Call(0x11, fill, null, null, new AddressValue(local));
        var next = new ManagedJump(0x1f, Lab.To(0x20));
        check.True(Same([Fill(x), next], [f.Let(0x10, y, x), Fill(y), next]), "复核：换一个局部传出去，先抄好内容");
        check.True(!Same([Fill(x), next], [Fill(y), next]), "复核：换一个局部传出去，里面的内容不同");
        var later = f.Call(0x21, show, null, null, x);
        check.True(Same([Fill(x), next], [f.Let(0x10, y, x), Fill(y), f.Let(0x12, x, y), next], later), "复核：被调方写过的内容写回了之后要用的局部");
        check.True(!Same([Fill(x), next], [f.Let(0x10, y, x), Fill(y), next], later), "复核：被调方写过的内容没有写回之后要用的局部");
        // 汇合之后又走回改写过的块：原来不再读 w，改写之后还要读它。
        var back = new ManagedJump(0x22, Lab.To(0x10));
        ManagedStatement[] Turn(int content, bool reads) => [.. reads ? new ManagedStatement[] { f.Let(0x10, y, w) } : [], f.Let(0x11, w, f.Int(content)), next];
        check.True(Same(Turn(1, false), Turn(1, true), back), "复核：改写过的块还要读的局部内容相同");
        check.True(!Same(Turn(1, false), Turn(2, true), back), "复核：改写过的块还要读的局部内容不同");
    }

    /// <summary>被调方只读接收者时，传字段的地址和传读进局部的副本一样；会改写它时不一样。</summary>
    private static void Access_ReferenceOnlyRead(Assertions check)
    {
        foreach (var writes in new[] { false, true })
        {
            var f = new Lab();
            var (number, inside) = f.Struct("Number", ("n", f.E.Int32));
            var numberRef = Env.Ref(number);
            var (id, parts) = f.Struct("Id", ("first", numberRef));
            var type = Env.Ref(id);
            var hash = f.Instance(number, "Hash", f.E.Int32);
            var whole = f.Instance(id, "Hash", f.E.Int32);
            ManagedValue Self(DefinitionRef owner) => new ArgumentValue(-1, new ByRefRef(owner), 64);
            var caller = f.Caller(f.E.Int32, ("i", new ByRefRef(type)));
            var (copy, own) = (f.Local(1, numberRef), f.Local(5, f.E.Int32));
            ManagedStatement[] write = writes ? [new ManagedStore(2, f.Field(Self(numberRef), inside[0]), f.Int(7))] : [];
            var result = f.Fold(caller, f.One(caller, f.Let(0x10, copy, f.Field(f.Arg(0, new ByRefRef(type)), parts[0], 0x10)), f.Call(0x11, hash, f.Local(2, f.E.Int32), new AddressValue(copy)), new ManagedReturn(0x12, f.Local(2, f.E.Int32))),
                (hash, f.One(hash, [f.Let(1, own, f.Field(Self(numberRef), inside[0])), .. write, new ManagedReturn(3, own)])),
                (whole, f.One(whole, f.Call(1, hash, own, new AddressValue(f.Field(Self(type), parts[0]))), new ManagedReturn(2, own))));
            check.Equal(!writes, Lab.Found(result, whole) is not null, writes ? "访问权限：被调方改写接收者时，改的是哪一份有区别" : "访问权限：被调方只读接收者时，字段与它的副本一样");
        }
    }

    /// <summary>拼出来的值对上的是私有的那个构造函数，源码调用的是带检查的公开构造函数。</summary>
    private static void Access_ConstructorBehindHiddenOne(Assertions check)
    {
        foreach (var same in new[] { true, false })
        {
            var f = new Lab();
            var (stamp, fields) = f.Struct("Stamp", ("data", f.E.Int32));
            var type = Env.Ref(stamp);
            var raw = f.E.AddMethod(stamp, ".ctor", MethodAttributes.Private | MethodAttributes.RTSpecialName, f.E.Void, ("data", f.E.Int32));
            var open = f.E.AddMethod(stamp, ".ctor", MethodAttributes.Public | MethodAttributes.RTSpecialName, f.E.Void, ("ticks", f.E.Int32), ("kind", f.E.Int32));
            ManagedValue Data(ManagedValue ticks, ManagedValue kind) => new BinaryValue(BinOp.Or, ticks, new BinaryValue(BinOp.Shl, kind, f.Int(30), f.E.Int32, 32), f.E.Int32, 32);
            ManagedStore Write(ulong at, ManagedValue value) => new(at, f.Field(new ArgumentValue(-1, new ByRefRef(type), 64), fields[0]), value);
            var caller = f.Caller(type, ("t", f.E.Int32), ("k", f.E.Int32));
            ManagedValue Passed(ManagedValue value) => new NewObjectValue(Env.Ref(raw), [value]) { Transparent = true, Pending = Denied(0x10) };
            var result = f.Fold(caller, f.One(caller, f.Call(0x10, f.Look, null, null), new ManagedReturn(0x11, Passed(same ? Data(f.Arg(0, f.E.Int32), f.Arg(1, f.E.Int32)) : f.Arg(0, f.E.Int32)))),
                (raw, f.One(raw, Write(1, f.Arg(0, f.E.Int32)), new ManagedReturn(2, null))), (open, f.One(open, f.Call(1, f.Look, null, null), Write(2, Data(f.Arg(0, f.E.Int32), f.Arg(1, f.E.Int32))), new ManagedReturn(3, null))));
            var made = result.Body.Blocks.SelectMany(b => b.Statements).SelectMany(ManagedValues.Of).SelectMany(ManagedValues.Walk).OfType<NewObjectValue>().Select(n => n.Constructor.Method).Distinct().ToArray();
            check.Equal(same, result.Holes.Count == 0 && made is [var only] && only == open, same ? "访问权限：私有构造函数的值写成公开的构造" : "访问权限：值不是公开构造函数写成的样子时不折回");
        }
    }

    /// <summary>
    /// Show(new View(items))：构造函数内联之后只剩判空，和由数据区的地址与长度拼出的值。取数据区的内部方法、收引用的构造函数调用方都引用不到，
    /// 要折回成收数组的那个构造函数。空数组不抛异常：调用方取第 0 个元素的地址时多一次界检，不是它。
    /// </summary>
    private static void Access_ViewOfArray(Assertions check)
    {
        foreach (var (name, expected, length, checks, stored) in new[] { ("地址与长度取自同一个数组", true, false, false, false), ("长度是别的数", false, true, false, false), ("取的是检查过界的元素", false, false, true, false), ("取的是检查过界的元素，之前已经写过它", true, false, true, true) })
        {
            var f = new Lab();
            var (array, reference) = (new ArrayRef(f.E.Int32, 1), new ByRefRef(f.E.Int32));
            var (view, fields) = f.Struct("View", ("first", reference), ("count", f.E.Int32));
            var type = Env.Ref(view);
            const MethodAttributes special = MethodAttributes.RTSpecialName;
            var raw = f.E.AddMethod(view, ".ctor", MethodAttributes.Assembly | special, f.E.Void, ("first", reference), ("count", f.E.Int32));
            var whole = f.E.AddMethod(view, ".ctor", MethodAttributes.Public | special, f.E.Void, ("items", array));
            var show = f.Method(f.Pool, "Show", f.E.Void, ("v", type));
            var self = new ArgumentValue(-1, new ByRefRef(type), 64);
            ManagedValue Length(ManagedValue items) => new ArrayLengthValue(items, f.E.Int32, 32);
            var rawBody = f.One(raw, new ManagedStore(1, f.Field(self, fields[0]), new ArgumentValue(0, reference, 64)), new ManagedStore(2, f.Field(self, fields[1]), f.Arg(1, f.E.Int32)), new ManagedReturn(3, null));
            var items = new ArgumentValue(0, array, 64);
            var count = f.Local(5, f.E.Int32);
            var wholeBody = f.Blocks(whole,
                (1, [new ManagedBranch(1, f.Equal(items, f.Null(array)), Lab.To(8), Lab.To(2))]),
                (2, [new ManagedStore(2, f.Field(self, fields[0]), new ArrayDataValue(items, f.E.Int32)), f.Let(3, count, Length(items)), new ManagedStore(4, f.Field(self, fields[1]), count), new ManagedReturn(5, null)]),
                (8, [new ManagedStore(8, new IndirectValue(self, type), new ComposedValue(type, [])), new ManagedReturn(9, null)]));
            // 转换运算符只是包着构造函数，两者都对得上时取构造函数。
            var convert = f.Method(view, "op_Implicit", type, ("items", array));
            var convertBody = f.Blocks(convert,
                (1, [new ManagedBranch(1, f.Equal(items, f.Null(array)), Lab.To(8), Lab.To(2))]),
                (2, [f.Let(2, count, Length(items)), new ManagedReturn(3, new NewObjectValue(Env.Ref(raw), [new ArrayDataValue(items, f.E.Int32), count]) { Transparent = true, ProofBody = rawBody })]),
                (8, [new ManagedReturn(8, new ComposedValue(type, []))]));
            var caller = f.Caller(f.E.Void, ("items", array));
            var (held, size) = (f.Local(1, type), f.Local(2, f.E.Int32));
            ManagedValue start = checks ? new AddressValue(new ArrayElementValue(items, f.Int(0), f.E.Int32, 32)) : new ArrayDataValue(items, f.E.Int32) { Pending = new PendingAccess(0x21, "内存 引用不到取数据区的内部方法", false) };
            var made = new NewObjectValue(Env.Ref(raw), [start, length ? f.Int(3) : size]) { Transparent = true, ProofBody = rawBody, Pending = new PendingAccess(0x22, "内存 构造函数对调用方不可访问", false) };
            var result = f.Fold(caller, f.Blocks(caller,
                (0x10, [.. stored ? [new ManagedStore(0xe, new ArrayElementValue(items, f.Int(1), f.E.Int32, 32), f.Int(6)), new ManagedStore(0xf, new ArrayElementValue(items, f.Int(0), f.E.Int32, 32), f.Int(5))] : Array.Empty<ManagedStatement>(), new ManagedBranch(0x10, f.Equal(items, f.Null(array)), Lab.To(0x30), Lab.To(0x20))]),
                (0x20, [f.Let(0x20, size, Length(items)), new ManagedJump(0x21, Lab.To(0x40, (held, made)))]),
                (0x30, [new ManagedJump(0x30, Lab.To(0x40, (held, new ComposedValue(type, []))))]),
                (0x40, [f.Call(0x40, show, null, null, held), new ManagedReturn(0x41, null)])), (raw, rawBody), (whole, wholeBody), (convert, convertBody));
            var written = result.Body.Blocks.SelectMany(b => b.Statements).SelectMany(s => ManagedValues.Of(s).Concat(ManagedValues.CopiedValues(s))).SelectMany(ManagedValues.Walk).OfType<NewObjectValue>().ToArray();
            check.Equal(expected, result.Holes.Count == 0 && written is [{ Constructor.Method: var chosen, Arguments: [ArgumentValue { Index: 0 }] }] && chosen == whole, $"访问权限：由数组构造的值，{name}");
        }
    }

    /// <summary>Show(new View(items))，构造函数先判空再取数据区。数组为空时取数据区本身就抛出，原来那次判空不必另写；抛出的是别的异常时不同。</summary>
    private static void Access_ArrayDataOfNull(Assertions check)
    {
        foreach (var same in new[] { true, false })
        {
            var f = new Lab();
            var (array, reference) = (new ArrayRef(f.E.Int32, 1), new ByRefRef(f.E.Int32));
            var (view, fields) = f.Struct("View", ("first", reference), ("count", f.E.Int32));
            var type = Env.Ref(view);
            const MethodAttributes special = MethodAttributes.RTSpecialName;
            var raw = f.E.AddMethod(view, ".ctor", MethodAttributes.Assembly | special, f.E.Void, ("first", reference), ("count", f.E.Int32));
            var whole = f.E.AddMethod(view, ".ctor", MethodAttributes.Public | special, f.E.Void, ("items", array));
            var other = f.E.AddMethod(f.E.AddType(f.E.Core, "System", "ArgumentNullException", TypeAttributes.Public | TypeAttributes.Class), ".ctor", MethodAttributes.Public | special, f.E.Void);
            var self = new ArgumentValue(-1, new ByRefRef(type), 64);
            var items = new ArgumentValue(0, array, 64);
            var rawBody = f.One(raw, new ManagedStore(1, f.Field(self, fields[0]), new ArgumentValue(0, reference, 64)), new ManagedStore(2, f.Field(self, fields[1]), f.Arg(1, f.E.Int32)), new ManagedReturn(3, null));
            var wholeBody = f.One(whole, f.NotNull(1, items) with { Exception = Env.Ref(same ? f.E.NreCtor : other) }, new ManagedStore(2, f.Field(self, fields[0]), new ArrayDataValue(items, f.E.Int32)),
                new ManagedStore(3, f.Field(self, fields[1]), f.Int(3)), new ManagedReturn(4, null));
            var caller = f.Caller(f.E.Void, ("items", array));
            var held = f.Local(1, type);
            var made = new NewObjectValue(Env.Ref(raw), [new ArrayDataValue(items, f.E.Int32) { Pending = Denied(0x20) }, f.Int(3)]) { Transparent = true, ProofBody = rawBody, Pending = Denied(0x20) };
            var result = f.Fold(caller, f.One(caller, f.Let(0x20, held, made), f.Call(0x21, f.Method(f.Pool, "Show", f.E.Void, ("v", type)), null, null, held), new ManagedReturn(0x22, null)), (raw, rawBody), (whole, wholeBody));
            check.Equal(same, result.Holes.Count == 0 && result.Body.Blocks.SelectMany(b => b.Statements).SelectMany(ManagedValues.Of).SelectMany(ManagedValues.Walk).OfType<NewObjectValue>().SingleOrDefault()?.Constructor.Method == whole,
                same ? "访问权限：取数据区时的判空就是构造函数里的那一次" : "访问权限：构造函数对空数组抛的是别的异常");
        }
    }

    /// <summary>Pool.Last = new S(4)：构造的值经属性存进私有的静态字段，接收者看起来就是那个字段，而它的地址对调用方不可访问。</summary>
    private static void Access_ConstructorIntoStaticField(Assertions check)
    {
        foreach (var same in new[] { true, false })
        {
            var f = new Lab();
            var (date, fields) = f.Struct("Date", ("ticks", f.E.Int32));
            var type = Env.Ref(date);
            var count = f.Hidden(date, "Count", f.E.Int32, ("y", f.E.Int32));
            var constructor = f.E.AddMethod(date, ".ctor", MethodAttributes.Public | MethodAttributes.RTSpecialName, f.E.Void, ("y", f.E.Int32));
            var own = f.Local(5, f.E.Int32);
            var template = f.One(constructor, f.Call(1, count, own, null, f.Arg(0, f.E.Int32)), new ManagedStore(2, f.Field(new ArgumentValue(-1, new ByRefRef(type), 64), fields[0]), own), new ManagedReturn(3, null));
            var place = f.E.AddField(f.Pool, "last", FieldAttributes.Private | FieldAttributes.Static, type);
            var setter = f.Method(f.Pool, "set_Last", f.E.Void, ("value", type));
            var caller = f.Caller(f.E.Void);
            var held = f.Local(1, f.E.Int32);
            var value = new ComposedValue(type, [([Env.Ref(fields[0])], same ? held : f.Int(9))]) { Pending = new PendingAccess(0x11, "内存 字段不可直接写入", true) };
            var result = f.Fold(caller, f.One(caller, f.Secret(0x10, count, held, null, f.Int(4)), new ManagedStore(0x11, new StaticFieldValue(Env.Ref(place), type, 0) { Pending = new PendingAccess(0x11, "内存 静态字段对调用方不可访问", true) }, value), new ManagedReturn(0x12, null)),
                (constructor, template), (setter, f.One(setter, new ManagedStore(1, new StaticFieldValue(Env.Ref(place), type, 0), f.Arg(0, type)), new ManagedReturn(2, null))));
            var made = result.Body.Blocks.SelectMany(b => b.Statements).OfType<ManagedAssignment>().Select(a => a.Value).OfType<NewObjectValue>().SingleOrDefault();
            check.Equal(same, result.Holes.Count == 0 && made is { Arguments: [ConstantValue { Bits: 4 }] }, same ? "访问权限：构造的值存进静态字段，先构造再赋值" : "访问权限：存进去的不是构造出来的值时不折回");
        }
    }
}
