using System.Reflection;
using Cpp2CS.Facts;
using Cpp2CS.Ir;
using Cpp2CS.Managed;
using Cpp2CS.Model;
using Cpp2CS.Output;
using Cpp2CS.Pipeline;
using Cpp2CS.Recovery;
using Cpp2CS.Recovery.Inlining;

namespace Cpp2CS.Tests;

/// <summary>定义代入别的实例证不出相符时，按类型条件合成两份见证的正反例。</summary>
internal static class ConditionalDefinitionChecks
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

    public static void Run(Assertions check)
    {
        var f = RuleCheckModel.Build(false, runtimeHelpers: true);
        var types = new ManagedTypes(f.Model, new Layouts(((DefinitionRef)f.HolderStruct).Definition));
        var method = f.Callers["Store"];
        method.GenericParameters = [new() { Name = "U", Position = 0, Attributes = 0 }];
        var u = MethodRef.Open(method).MethodArguments[0];
        // 定义取自引用类型的实例。
        var open = new MethodRef(method, [], [(GenericParameterRef)u with { Binding = new(NativeBindingKind.Reference, types.Object, 0) }]);
        var counts = new ArrayRef(types.Int32, 1);
        method.Parameters = [new("counts", counts, 0, null, false), new("items", new ArrayRef(u, 1), 0, null, false), new("value", u, 0, null, false)];
        var skeleton = new Skeleton(f.Model, types);
        ConstantValue Number(ulong bits) => new(bits, types.Int32, 32);
        ArrayElementValue Count(ulong index) => new(new ArgumentValue(0, counts, 64), Number(index), types.Int32, 32);
        LocalValue Local(int n) => new(new Variable(Storage.Temp(1000 + n), 1), types.Int32, 32);
        // 方法体的各段都用类型实参 t 表示；at 区分两份原生代码的地址。
        ManagedStatement Write(ulong at, ulong index) => new ManagedStore(at, Count(index), Number(0));
        ManagedStatement Clear(ulong at, TypeRef t) => new ManagedCall(at, new(new(f.Callers["CallRead"], [], []), null, [new ArgumentValue(1, new ArrayRef(t, 1), 64)], false), null);
        ManagedStatement Go(ulong at, ulong to) => new ManagedJump(at, new(to, []));
        ManagedStatement If(ulong at, ManagedValue condition, ulong yes, ulong no) => new ManagedBranch(at, condition, new(yes, []), new(no, []));
        ManagedValue Positive(ManagedValue value) => new ComparisonValue(Cond.Sgt, value, Number(0), types.Boolean);
        ManagedBody Body(TypeRef t, params (ulong At, ManagedStatement[] Statements)[] blocks) =>
            new(ReferenceEquals(t, u) ? open : new(method, [], [t]), blocks.Select(b => new ManagedBlock(b.At, b.Statements)).ToArray());
        ManagedStatement Return(ulong at) => new ManagedReturn(at, null);

        // n = counts[1]; counts[0] = 0; counts[1] = 0; if (n > 0) Clear(items)
        ManagedBody Shared(TypeRef t) => Body(t, (0x100, [new ManagedAssignment(0x100, Local(0), Count(1)), Write(0x104, 0), Write(0x108, 1), If(0x10c, Positive(Local(0)), 0x110, 0x118)]),
            (0x110, [Clear(0x110, t), Return(0x114)]), (0x118, [Return(0x118)]));
        // counts[0] = 0; counts[1] = 0。局部与块的编号有意与上面重复，局部的类型不同。
        var alias = new LocalValue(Local(0).Variable, counts, 64);
        ManagedBody Plain(TypeRef t) => Body(t, (0x100, [new ManagedAssignment(0x100, alias, new ArgumentValue(0, counts, 64)), Write(0x104, 0), Go(0x108, 0x110)]), (0x110, [new ManagedStore(0x110, Count(1) with { Array = alias }, Number(0)), Return(0x114)]));
        TypeRef[] all = [types.Object, types.String, types.Int32, f.Target, f.HolderStruct];
        bool Refers(TypeRef t) => TypeConditions.Evaluate(t, types) == true;

        ManagedBody? Of(Func<TypeRef, ManagedBody> shared, Func<TypeRef, ManagedBody> plain, TypeRef[]? instances = null, Func<TypeRef, ManagedBody?>? own = null, bool unwritable = false, Func<NativeMethodEntry, ManagedBody, ManagedBody, bool>? agrees = null)
        {
            var emitter = new BodyEmitter(skeleton, types);
            if (emitter.Check([shared(u), plain(u)], EmissionPolicy.Recovered).Values.FirstOrDefault() is { } problem != unwritable) throw new InvalidOperationException("用例的方法体能否写出与预期不符");
            var entries = (instances ?? all).Select((t, i) => new NativeMethodEntry(new(method, [], [t]), (ulong)(0x1000 + i))).ToArray();
            return new ConditionalDefinitions(types, _ => entries, (entry, generic) =>
            {
                var t = entry.Instance.MethodArguments[0];
                return generic ? plain(u) : own is null ? Refers(t) ? shared(t) : plain(t) : own(t);
            }, agrees).Of(shared(u), emitter);
        }

        check.True(all.Select(t => TypeConditions.Evaluate(t, types)).SequenceEqual([true, true, false, false, true]) && TypeConditions.Evaluate(new ArrayRef(types.Int32, 1), types) == true
            && TypeConditions.Evaluate(u, types) is null, "条件的值：引用类型和含引用的结构体成立，基元和不含引用的结构体不成立，未绑定的形参未知");
        GenericParameterRef Bound(NativeBindingKind kind, TypeRef layout) => (GenericParameterRef)u with { Binding = new(kind, layout, 0) };
        check.True(TypeConditions.Evaluate(Bound(NativeBindingKind.Reference, types.Object), types) == true && TypeConditions.Evaluate(Bound(NativeBindingKind.Scalar, types.Int32), types) == false
            && TypeConditions.Evaluate(Bound(NativeBindingKind.Aggregate, f.HolderStruct), types) == true && TypeConditions.Evaluate(Bound(NativeBindingKind.Shared, types.Object), types) is null, "形参绑定了原生布局时按布局判断，完全共享的入口未知");

        // 两种条件在每一类实参上的值：可空值类型、枚举、两种结构体。
        TypeDef Value(string name, TypeRef? underlying) { var type = new TypeDef { Index = 0, Assembly = "mscorlib.dll", Namespace = "System", Name = name, Token = 0, Attributes = 0, IsValueType = true, IsEnum = underlying is not null }; if (underlying is not null) type.Fields = [new() { Index = 0, Owner = type, Name = "value__", Token = 0, Attributes = 0, Type = underlying, Offset = 0 }]; return type; }
        (TypeRef Type, bool Refers, bool Null)[] kinds = [(types.String, true, true), (new ArrayRef(types.Int32, 1), true, true), (types.Int32, false, false), (f.Target, false, false), (f.HolderStruct, true, false),
            (new DefinitionRef(Value("DayOfWeek", types.Int32), []), false, false), (new DefinitionRef(Value("Nullable", null), [types.Int32]), false, true)];
        foreach (var (type, refers, isNull) in kinds)
            check.True(TypeConditions.Evaluate(TypeConditionKind.ContainsReferences, type, types) == refers && TypeConditions.Evaluate(TypeConditionKind.NullDefault, type, types) == isNull, $"{type}：是否含引用、默认值装箱后是否为空");

        var merged = Of(Shared, Plain);
        var checker = new BodyEmitter(skeleton, types);
        ManagedBody Take(ManagedBody body, TypeRef t) => TypeConditions.Specialize(ManagedTypeMap.Instantiate(body, new(method, [], [t]), types), types);
        check.True(merged is not null && all.All(t => checker.SameCode(Take(merged, t), Refers(t) ? Shared(t) : Plain(t))), "多执行的一段受类型条件控制时合成定义体，代入每个实例都得到它自己的方法体");
        check.True(merged is not null && InlinePublication.Template(merged, new(method, [], [types.Int32]), types) is { } template && checker.SameCode(template, Plain(types.Int32)), "作重证的模板时也按类型实参取执行的那一份");
        check.True(merged is not null && merged.Blocks[0].Statements is [ManagedBranch { Condition: StaticCallValue { Inlined: false } }] && !checker.SameCode(merged, Shared(u))
            && merged.Blocks.Select(b => b.Address).Distinct().Count() == merged.Blocks.Count && ReferenceEquals(TypeConditions.Specialize(merged, types), merged), "未知类型实参时条件保留，两份的块与局部互不冲突");
        var untouched = Shared(types.Int32);
        check.True(ReferenceEquals(TypeConditions.Specialize(untouched, types), untouched), "没有类型条件的方法体原样返回");

        var asked = 0;
        var once = new ConditionalDefinitions(types, _ => { asked++; return []; }, (_, _) => null);
        check.True(once.Of(Shared(u), checker) is null && once.Of(Shared(u), checker) is null && asked == 1, "每个定义只试一次");
        var hidden = RuleCheckModel.Build(false, runtimeHelpers: true, predicate: MethodAttributes.Assembly);
        check.True(TypeConditions.Merge(Shared(u), Plain(u), u, new ManagedTypes(hidden.Model, types.Layouts)) is null, "判断函数对这个定义不可访问时不合成");
        ManagedBody Protected(ManagedBody body) => body with { Regions = [new([0x100], 0x110, [0x110], null, ManagedRegionKind.Fault)] };
        check.True(TypeConditions.Merge(Protected(Shared(u)), Plain(u), u, types) is null && TypeConditions.Merge(Shared(u), Protected(Plain(u)), u, types) is null, "带保护区的方法体不合成");

        static bool Asks(ManagedBody? body, bool nullDefault) => body?.Blocks[0].Statements is [ManagedBranch { Condition: var condition }] && (nullDefault ? condition is ComparisonValue { Left: ComposedValue { Leaves.Count: 0 } } : condition is StaticCallValue);
        check.True(Asks(Of(Shared, Plain, [types.Object, types.Int32, f.Target]), nullDefault: false), "没有实例能分开两种条件时，按“含引用”写");
        ManagedBody ByNull(TypeRef t) => ManagedTypes.IsReferenceType(t) ? Shared(t) : Plain(t);
        var split = Of(Shared, Plain, own: ByNull);
        check.True(Asks(split, nullDefault: true) && all.All(t => checker.SameCode(Take(split!, t), ByNull(t))), "含引用的结构体也走值类型的一份时，条件是 default(T) == null");
        check.True(ReferenceEquals(TypeConditions.Specialize(split!, types), split), "default(T) == null：未知类型实参时条件保留");
        check.True(Of(Shared, Plain, [types.Object, f.HolderStruct]) is null, "反例：看过的实例都与定义相符，不合成");
        check.True(Of(Shared, Plain, own: t => t.Equals(f.Target) ? null : Refers(t) ? Shared(t) : Plain(t)) is null, "反例：条件另一边有实例没有完整的方法体可核对");
        ManagedBody Third(TypeRef t) => Body(t, (0x100, [Write(0x104, 1), Return(0x10c)]));
        check.True(Of(Shared, Plain, own: t => t.Equals(f.Target) ? Third(t) : Refers(t) ? Shared(t) : Plain(t)) is null, "反例：条件的另一边有两种写法");
        check.True(Of(Shared, Shared) is null, "反例：两份没有差别");
        // 登记的实例比看的上限多：最后一种基元没有看到，它走的是原来那一支。
        TypeRef[] plenty = [types.Object, types.Boolean, types.Byte, types.Char, types.Double, types.Int16, types.Int32, types.Int64, types.SByte, types.Single];
        check.True(Of(Shared, Plain, plenty, own: t => ManagedTypes.IsReferenceType(t) || t.Equals(types.Single) ? Shared(t) : Plain(t)) is null && Of(Shared, Plain, plenty) is not null, "反例：没看过的基元走的是原来那一支，合成的条件会把它换掉");
        // 六类基元占不满名额：引用与两种结构体各看一个。
        TypeRef[] many = [types.Object, types.Boolean, types.Byte, types.Int16, types.Int32, types.Int64, types.Single, f.Target, f.HolderStruct];
        check.True(Of(Shared, Plain, many, own: t => ManagedTypes.IsReferenceType(t) || t.Equals(f.Target) || t.Equals(f.HolderStruct) ? Shared(t) : Plain(t)) is null, "反例：结构体走的是原来那一支，合成的条件会把它换掉");
        check.True(Asks(Of(Shared, Plain, many, own: ByNull), nullDefault: true), "两种条件由含引用的结构体分开时，条件要对它也成立");
        var chosen = InstanceKinds.Representatives(many.Select((t, i) => new NativeMethodEntry(new(method, [], [t]), (ulong)(0x1000 + i))), types, 6).Select(e => e.Instance.MethodArguments[0]).ToArray();
        check.True(chosen.Length == 6 && new[] { types.Object, f.Target, f.HolderStruct }.All(chosen.Contains), "代表先保证引用与两种结构体各有一个，不会被基元占满");
        check.True(Of(Shared, Plain, agrees: (entry, own, body) => entry.Instance.MethodArguments[0].Equals(types.Int32) || entry.Instance.MethodArguments[0].Equals(f.Target)) is null, "反例：写出的指令不同，引擎证得相符，不合成");
        check.True(Of(Shared, Plain, agrees: (_, _, _) => false) is not null, "引擎证不出时仍按写出的指令比");

        TypeRef Native(TypeRef t) => ReferenceEquals(t, u) ? Bound(NativeBindingKind.Reference, types.Object) : t;
        // 类型形参的默认值只有绑定了引用布局时能写成空引用。
        ManagedBody Resets(TypeRef t, TypeRef native, bool clears) => Body(t, (0x100, [new ManagedStore(0x100, new ArrayElementValue(new ArgumentValue(1, new ArrayRef(t, 1), 64), Number(0), t, types.ValueWidth(t)), new ConstantValue(0, native, ReferenceEquals(t, u) ? 64 : types.ValueWidth(t))),
            .. clears ? [Clear(0x104, t)] : Array.Empty<ManagedStatement>(), Return(0x108)]));
        check.True(Of(t => Resets(t, Native(t), true), t => Resets(t, t, false), [types.Object, types.Int32, f.HolderStruct], unwritable: true) is null, "反例：合成体里有一份写不出来");
        // 取自 int 实例的一份里，T 的值直接当 int 用：代入 int 时与它相符，写成泛型定义却不合法。
        ManagedBody Scalar(TypeRef t, Func<TypeRef, ManagedStatement> use) => Body(t, (0x100, [use(ReferenceEquals(t, u) ? Bound(NativeBindingKind.Scalar, types.Int32) : t), Write(0x104, 0), Return(0x108)]));
        ManagedValue Given(TypeRef t) => new ArgumentValue(2, t, 32);
        (string What, Func<TypeRef, ManagedStatement> Use)[] uses =
        [
            ("写进 int 数组", t => new ManagedStore(0x100, Count(1), Given(t))), ("放进 int 局部", t => new ManagedAssignment(0x100, Local(3), Given(t))),
            ("参加运算", t => new ManagedStore(0x100, Count(1), new BinaryValue(BinOp.Add, Given(t), Number(1), types.Int32, 32))),
        ];
        foreach (var (what, use) in uses) check.True(Of(Shared, t => Scalar(t, use), [types.Object, types.Int32]) is null, $"反例：T 的值{what}，写成定义不合法");
        var truth = new LocalValue(new Variable(Storage.Temp(1005), 1), types.Boolean, 8);
        check.True(Of(Shared, t => Scalar(t, x => new ManagedAssignment(0x100, new LocalValue(new Variable(Storage.Temp(1006), 1), x, 32), Given(x))), [types.Object, types.Int32]) is not null
            && Of(Shared, t => Scalar(t, x => new ManagedAssignment(0x100, truth, new ComparisonValue(Cond.Eq, Given(x), new ConstantValue(0, x, 32), types.Boolean))), [types.Object, types.Int32]) is not null, "T 的值放进 T 的局部、与零判等时照样合成");
        Legality(check, f, types);
        var guessed = new MethodRecoveryResult(open, 0x1000, Plain(u), []) { HasAmbiguousFoldedCall = true };
        check.True(ConditionalDefinitions.Usable(guessed, open: true) is null && ConditionalDefinitions.Usable(guessed, open: false) is not null && ConditionalDefinitions.Usable(guessed with { HasAmbiguousFoldedCall = false }, open: true) is not null,
            "有折叠候选分不开的调用时，那一份不写进合成的定义：分级看不到它");
        Nulls(check, f, types);
        Placed(check);
        // write（写成哪个类型，常量取自哪个实例）：定义取自引用类型的实例，每个实例另给一份写成泛型定义的见证。
        Sizes(check, types, (instances, write) =>
        {
            var entries = instances.Select((t, i) => new NativeMethodEntry(new(method, [], [t]), (ulong)(0x1000 + i))).ToArray();
            return new ConditionalDefinitions(types, _ => entries, (entry, generic) => write(generic ? u : entry.Instance.MethodArguments[0], entry.Instance.MethodArguments[0]), null).Of(write(u, types.Object), new BodyEmitter(skeleton, types));
        }, (t, value) => Body(t, (0x100, [new ManagedStore(0x100, Count(0), value), Return(0x104)])), Count(1), Number);

        Publication(check, f, types, skeleton, method, open, all, Shared, Plain, Refers);
        method.GenericParameters = [method.GenericParameters[0], new() { Name = "V", Position = 1, Attributes = 0 }];
        var pair = MethodRef.Open(method);
        pair = pair with { MethodArguments = pair.MethodArguments.Select(a => (TypeRef)((GenericParameterRef)a with { Binding = new(NativeBindingKind.Reference, types.Object, 0) })).ToArray() };
        ManagedBody? Pair(params (TypeRef First, TypeRef Second)[] instances)
        {
            var emitter = new BodyEmitter(new Skeleton(f.Model, types), types);
            ManagedBody Owned(ManagedBody body, MethodRef owner) => body with { Method = owner };
            var entries = instances.Select((t, i) => new NativeMethodEntry(new(method, [], [t.First, t.Second]), (ulong)(0x1000 + i))).ToArray();
            return new ConditionalDefinitions(types, _ => entries, (entry, generic) => generic ? Owned(Plain(u), pair)
                : Owned(Refers(entry.Instance.MethodArguments[0]) ? Shared(entry.Instance.MethodArguments[0]) : Plain(entry.Instance.MethodArguments[0]), entry.Instance)).Of(Owned(Shared(u), pair), emitter);
        }
        check.True(Pair((types.Object, types.Object), (types.Int32, types.Int32), (f.HolderStruct, f.HolderStruct)) is null, "反例：两个形参都解释得通，不知道判断的是哪一个");
        check.True(Pair((types.Object, types.Object), (types.Object, types.Int32), (types.Int32, types.Object), (f.HolderStruct, types.Int32)) is
            { } first && first.Blocks[0].Statements is [ManagedBranch { Condition: StaticCallValue { Method.MethodArguments: [GenericParameterRef { Position: 0 }] } }], "实例能区分两个形参时，条件用对得上的那一个");
    }

    /// <summary>T 的值当成见证的具体类型用，写出检查放过，ILVerify 不放过：独立说明上面几种为什么不能采用。</summary>
    private static void Legality(Assertions check, RuleCheckModel.Fixture f, ManagedTypes types)
    {
        var owner = f.Callers["Store"].Owner;
        var method = new MethodDef { Index = 0, Owner = owner, Name = "Use", Token = 0x06000ffe, Attributes = MethodAttributes.Public | MethodAttributes.Static, ImplAttributes = 0, Slot = -1, GenericParameters = [new() { Name = "T", Position = 0, Attributes = 0 }] };
        var t = (GenericParameterRef)MethodRef.Open(method).MethodArguments[0] with { Binding = new(NativeBindingKind.Scalar, types.Int32, 0) };
        method.Parameters = [new("value", t, 0, null, false)];
        ManagedValue given = new ArgumentValue(0, t, 32);
        LocalValue Local(TypeRef type, int width) => new(new Variable(Storage.Temp(1), 1), type, width);
        string? Illegal(LocalValue target, ManagedValue value)
        {
            var (declared, body) = (owner.Methods, new ManagedBody(new(method, [], [t]), [new(0, [new ManagedAssignment(0, target, value), new ManagedReturn(4, null)])]));
            owner.Methods = [.. declared, method];
            var skeleton = new Skeleton(f.Model, types);
            owner.Methods = declared;
            if (new BodyEmitter(skeleton, types).Emit([body], EmissionPolicy.Recovered).Values.FirstOrDefault() is { } problem) throw new InvalidOperationException("用例的方法体不能写出 " + problem.Message);
            var directory = Path.Combine(Path.GetTempPath(), "cpp2cs-conditions-" + Guid.NewGuid().ToString("N"));
            try
            {
                skeleton.Write(directory);
                var images = Directory.GetFiles(directory, "*.dll").ToDictionary(p => Path.GetFileNameWithoutExtension(p)!, p => Path.GetFileName(p)!);
                return PublishedCilVerifier.Check(directory, images, [new(Skeleton.ImageFileName(owner.Assembly), checked((int)skeleton.Method(method).MetadataToken.ToUInt32()))]).Values.FirstOrDefault()?.Detail;
            }
            finally
            {
                if (Directory.Exists(directory)) Directory.Delete(directory, recursive: true);
            }
        }
        ManagedValue Compared(ManagedValue right) => new ComparisonValue(Cond.Eq, given, right, types.Boolean);
        check.True(Illegal(Local(t, 32), given) is null && Illegal(Local(types.Boolean, 8), Compared(new ConstantValue(0, t, 32))) is null && Illegal(Local(types.Boolean, 8), Compared(given)) is null, "T 的值放进 T 的局部、与 T 或零判等过得了 ILVerify");
        (string What, string? Detail)[] wrong =
        [
            ("放进 int 局部", Illegal(Local(types.Int32, 32), given)), ("参加运算", Illegal(Local(types.Int32, 32), new BinaryValue(BinOp.Add, given, new ConstantValue(1, types.Int32, 32), types.Int32, 32))),
        ];
        foreach (var (what, detail) in wrong) check.True(detail?.Contains("Stack", StringComparison.Ordinal) == true || detail?.Contains("Expected", StringComparison.Ordinal) == true, $"T 的值{what}过不了 ILVerify：{detail}");
    }

    /// <summary>元素大小折成的常量：两份大小不同的见证说明它是 k×sizeof(T)+c，写回来之后对登记的每个实例都要成立。</summary>
    private static void Sizes(Assertions check, ManagedTypes types, Func<TypeRef[], Func<TypeRef, TypeRef, ManagedBody>, ManagedBody?> define, Func<TypeRef, ManagedValue, ManagedBody> body, ManagedValue scaled, Func<ulong, ConstantValue> number)
    {
        TypeRef[] all = [types.Object, types.Boolean, types.Int32, types.Int64];
        ulong Size(TypeRef t) => (ulong)ElementSizes.Bytes(t, types)!.Value;
        ManagedBody? Merged(Func<TypeRef, ManagedValue> value) => define(all, (written, instance) => body(written, value(instance)));
        static SizeOfValue[] Asked(ManagedBody? merged) => merged is null ? [] : [.. merged.Blocks.SelectMany(b => b.Statements).SelectMany(ManagedValues.Of).SelectMany(ManagedValues.Walk).OfType<SizeOfValue>()];
        var plain = Merged(t => number(Size(t)));
        check.True(Asked(plain) is [{ Target: GenericParameterRef }], "常量就是元素大小：写成 sizeof(T)");
        check.True(plain is not null && all.All(t => ElementSizes.Folded(ManagedTypeMap.Instantiate(plain, new(plain.Method.Method, [], [t]), types), types).Blocks[0].Statements[0] is ManagedStore { Value: ConstantValue { Bits: var bits } } && bits == Size(t)), "代入每个实例都得到它自己的常量");
        check.True(Asked(Merged(t => number(3 * Size(t) + 5))).Length == 1, "元素大小乘三加五");
        // 加上一个窄的负数：扩展时要带上符号，不能当成二百多。
        foreach (var (name, width) in new[] { ("System.SByte", 8), ("System.Int16", 16) })
        {
            var less = Merged(t => new BinaryValue(BinOp.Add, number(Size(t)), new ConversionValue(ConvKind.SignExtend, new ConstantValue(Expr.Mask(width), types.Corlib(name)!, width), types.Int32, 32), types.Int32, 32));
            check.True(Asked(less).Length == 1 && all.All(t => ElementSizes.Folded(ManagedTypeMap.Instantiate(less!, new(less!.Method.Method, [], [t]), types), types).Blocks[0].Statements[0] is ManagedStore { Value: ConstantValue { Bits: var bits } } && (int)bits == (int)Size(t) - 1), $"元素大小减一，减的一是 {width} 位的负一");
        }
        check.True(Asked(Merged(t => Size(t) is 1 ? scaled : new BinaryValue(BinOp.Shl, scaled, number((ulong)System.Numerics.BitOperations.Log2(Size(t))), types.Int32, 32))).Length == 1, "左移的位数由元素大小决定：写成乘以 sizeof(T)");
        check.True(Merged(t => number(t.Equals(types.Int64) ? 9 : Size(t))) is null, "反例：有一个实例的常量不是它的大小");
        check.True(Merged(t => number(16 - Size(t))) is null, "反例：元素越大常量越小，不是大小的倍数");
        check.True(Merged(_ => number(8)) is null, "反例：各实例的常量相同，是源码里的数");
    }

    /// <summary>
    /// 一处在原位置调用，一处先取进局部再调用，调的是同一个方法。引用类型的实例两处一样；值类型的实例只有前一处在原位置，
    /// 后一处改动的是副本，不能因为前一处就一起换成原位置。
    /// </summary>
    private static void Placed(Assertions check)
    {
        var f = RuleCheckModel.Build(false, dispatch: true, runtimeHelpers: true);
        var types = new ManagedTypes(f.Model, new Layouts(((DefinitionRef)f.HolderStruct).Definition));
        var method = f.Callers["Store"];
        method.GenericParameters = [new() { Name = "U", Position = 0, Attributes = 0 }];
        var u = (GenericParameterRef)MethodRef.Open(method).MethodArguments[0] with { Binding = new(NativeBindingKind.Reference, types.Object, 0) };
        method.Parameters = [new("items", new ArrayRef(u, 1), 0, null, false)];
        int Width(TypeRef t) => t is GenericParameterRef ? 64 : types.ValueWidth(t);
        ManagedBody Called(TypeRef t, params bool[] places)
        {
            var direct = t is not GenericParameterRef && !ManagedTypes.IsReferenceType(t);
            var called = new MethodRef(((DefinitionRef)(direct ? t : types.Object)).Definition.Methods.Single(m => m.Name == "Virtual"), [], []);
            return new(new(method, [], [t]), [new(0x100, [.. places.SelectMany((place, i) =>
            {
                var item = new ArrayElementValue(new ArgumentValue(0, new ArrayRef(t, 1), 64), new ConstantValue((ulong)i, types.Int32, 32), t, Width(t));
                var kept = new LocalValue(new Variable(Storage.Temp(2000 + i), 1), t, Width(t));
                ManagedStatement Invoke(ManagedValue receiver) => new ManagedCall(0x100, new(called, receiver, [], !direct), null);
                return place && direct ? [Invoke(new AddressValue(item))] : new[] { new ManagedAssignment(0x100, kept, item), Invoke(direct ? new AddressValue(kept) : kept) };
            }), new ManagedReturn(0x140, null)])]);
        }
        ConditionalDefinitions Conditions(params bool[] places) => new(types, _ => [new(new(method, [], [types.String]), 0x1000), new(new(method, [], [types.Int32]), 0x1001)],
            (entry, generic) => generic ? null : Called(entry.Instance.MethodArguments[0], places), (_, _, _) => false);
        var skeleton = new Skeleton(f.Model, types);
        ManagedBody? Of(params bool[] places) => Conditions(places).Of(Called(u, places), new BodyEmitter(skeleton, types));
        static int Direct(ManagedBody? body) => body?.Blocks.SelectMany(b => b.Statements).OfType<ManagedCall>().Count(c => c.Invocation.Receiver is AddressValue { Target: ArrayElementValue }) ?? 0;
        check.True(Direct(Of(true, true)) == 2 && Of(false, false) is null, "值类型的实例两处都在原位置调用时一起换上，都先复制时不换");
        check.True(Of(true, false) is null && Of(false, true) is null, "反例：值类型的实例只有一处在原位置调用");

        // 换上之后写出的是另一份方法体，核对结果说的也是它：string 的实例原来写出相同的指令，换上之后没有证出。
        var conditions = Conditions(true);
        var (definition, emitter, recovered) = (Called(u, true), new BodyEmitter(skeleton, types), new Dictionary<MethodDef, MethodRecoveryResult>());
        var changed = conditions.Run([new(definition.Method, 0x900, definition, [])], emitter, new Dictionary<ManagedBody, EmissionProblem>(), recovered, 1);
        check.True(changed && conditions.Results.TryGetValue(recovered[method].Body!, out var said) && said.All(r => r.Result == "unproved"), "核对结果按换上之后的方法体写");
    }

    /// <summary>返回 object 的方法：T 的局部有一路是空。引用类型的实例看不出那一路是 null 还是 default(T)，值类型的实例看得出。</summary>
    private static void Nulls(Assertions check, RuleCheckModel.Fixture f, ManagedTypes types)
    {
        var method = new MethodDef { Index = 0, Owner = f.Callers["Store"].Owner, Name = "Find", Token = 0x06000fff, Attributes = MethodAttributes.Public | MethodAttributes.Static, ImplAttributes = 0, Slot = -1, ReturnType = types.Object, GenericParameters = f.Callers["Store"].GenericParameters };
        method.Parameters = [new("value", MethodRef.Open(method).MethodArguments[0], 0, null, false), new("found", types.Boolean, 0, null, false)];
        var declared = method.Owner.Methods;
        method.Owner.Methods = [.. declared, method];
        var skeleton = new Skeleton(f.Model, types);
        method.Owner.Methods = declared;
        var u = (GenericParameterRef)MethodRef.Open(method).MethodArguments[0] with { Binding = new(NativeBindingKind.Reference, types.Object, 0) };
        // if (found) v = value; else v = 空; return v
        ManagedBody Find(TypeRef t, bool isNull, bool used = false)
        {
            var held = new LocalValue(new Variable(Storage.Temp(1000), 1), isNull ? types.Object : t, 64);
            ManagedValue value = new ArgumentValue(0, t, types.ValueWidth(t));
            return new(new(method, [], [t]), [new(0, [new ManagedBranch(0, new ArgumentValue(1, types.Boolean, 8), new(0x10, []), new(0x20, [new(held, isNull ? new ConstantValue(0, types.Object, 64) : new ConstantValue(0, t, types.ValueWidth(t)))]))]),
                new(0x10, [new ManagedAssignment(0x10, held, isNull ? new BoxValue(value, t, types.Object) : value), new ManagedJump(0x14, new(0x20, []))]),
                new(0x20, [.. used ? [new ManagedAssignment(0x20, held with { Variable = new(Storage.Temp(1001), 1) }, held)] : Array.Empty<ManagedStatement>(), new ManagedReturn(0x24, held)])]);
        }
        ManagedBody? Of(bool isNull, bool used = false) => new ConditionalDefinitions(types, _ => [new(new(method, [], [types.String]), 0x1000), new(new(method, [], [types.Int32]), 0x1001)],
            (entry, generic) => generic ? null : Find(entry.Instance.MethodArguments[0], isNull && entry.Instance.MethodArguments[0].Equals(types.Int32), used), (entry, _, _) => entry.Instance.MethodArguments[0].Equals(types.String)).Of(Find(u, false, used), new BodyEmitter(skeleton, types));
        check.True(Of(isNull: true) is { Blocks: [{ Statements: [ManagedBranch { Fallthrough.Copies: [{ Value: ConstantValue { Bits: 0, Type: var type } }] }] }, { Statements: [ManagedAssignment { Value: BoxValue }, ManagedJump] }, _] } && type.Equals(types.Object), "值类型的实例那一路返回空：定义写成 return null，另一路装箱");
        check.True(Of(isNull: false) is null, "反例：值类型的实例返回装箱的 default(T)");
        check.True(Of(isNull: true, used: true) is null, "反例：局部还有别的用处");
    }

    /// <summary>折回到值类型实例的调用因发布体不同被拒：定义换成合成体，调用方不必重证；合成不了时照旧重证。</summary>
    private static void Publication(Assertions check, RuleCheckModel.Fixture f, ManagedTypes types, Skeleton skeleton, MethodDef method, MethodRef open, TypeRef[] all,
        Func<TypeRef, ManagedBody> shared, Func<TypeRef, ManagedBody> plain, Func<TypeRef, bool> refers)
    {
        var u = open.MethodArguments[0];
        var target = MethodRef.Open(f.Callers["CallRead"]);
        (bool Retried, int Reproved, ManagedBody? Definition, bool Settled) Run(bool complete)
        {
            var reproved = 0;
            var entries = all.Select((t, i) => new NativeMethodEntry(new(method, [], [t]), (ulong)(0x1000 + i))).ToArray();
            var conditional = new ConditionalDefinitions(types, _ => entries, (entry, generic) => !complete ? null
                : generic ? plain(u) : refers(entry.Instance.MethodArguments[0]) ? shared(entry.Instance.MethodArguments[0]) : plain(entry.Instance.MethodArguments[0]));
            ManagedStatement Call(ulong at, TypeRef t)
            {
                ManagedValue[] arguments = [new NewArrayValue(new ArrayRef(types.Int32, 1), new ConstantValue(4, types.Int32, 32)), new NewArrayValue(new ArrayRef(t, 1), new ConstantValue(1, types.Int32, 32)), new ConstantValue(0, t, types.ValueWidth(t))];
                return new ManagedCall(at, new(new(method, [], [t]), null, arguments, false), null) { Inlined = true, ProofBody = refers(t) ? shared(t) : plain(t) };
            }
            var caller = new ManagedBody(target, [new(0, [Call(0, types.Int32), Call(4, types.String), new ManagedReturn(8, null)])]);
            var publication = new InlinePublication(types, b => b, (result, _) => { reproved++; return result with { Body = new(target, [new(0, [new ManagedReturn(0, null)])]) }; }, conditional);
            var results = new[] { new MethodRecoveryResult(target, 0, caller, []), new MethodRecoveryResult(open, 0, shared(u), []) };
            var emitter = new BodyEmitter(skeleton, types);
            if (emitter.Check(results.Select(r => r.Body!), EmissionPolicy.Recovered).Values.FirstOrDefault() is { } problem) throw new InvalidOperationException("用例的方法体不能写出 " + problem.Message);
            var recovered = new Dictionary<MethodDef, MethodRecoveryResult>();
            var retried = publication.Retry(results, emitter, [], recovered);
            var definition = recovered.GetValueOrDefault(method)?.Body;
            results = results.Select(r => recovered.GetValueOrDefault(r.Method.Method) ?? r).ToArray();
            emitter.Check(results.Select(r => r.Body!), EmissionPolicy.Recovered);
            return (retried, reproved, definition, !publication.Retry(results, emitter, [], []));
        }
        check.True(Run(complete: true) is { Retried: true, Reproved: 0, Definition: not null, Settled: true }, "折回被拒时定义换成合成体，值类型与引用类型的折回都保留，调用方不重证");
        check.True(Run(complete: false) is { Retried: true, Reproved: 1, Definition: null, Settled: true }, "合成不了时保持单见证，调用方照旧重证");
    }
}
