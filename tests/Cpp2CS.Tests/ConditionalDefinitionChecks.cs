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

/// <summary>引用实例多执行一段、值类型实例没有时，按 IsReferenceOrContainsReferences&lt;T&gt;() 合成定义体的正反例。</summary>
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
        var open = MethodRef.Open(method);
        var u = open.MethodArguments[0];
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

        ManagedBody? Of(Func<TypeRef, ManagedBody> shared, Func<TypeRef, ManagedBody> plain, TypeRef[]? instances = null, Func<TypeRef, ManagedBody?>? own = null, bool unwritable = false)
        {
            var emitter = new BodyEmitter(skeleton, types);
            if (emitter.Check([shared(u), plain(u)], EmissionPolicy.Recovered).Values.FirstOrDefault() is { } problem != unwritable) throw new InvalidOperationException("用例的方法体能否写出与预期不符");
            var entries = (instances ?? all).Select((t, i) => new NativeMethodEntry(new(method, [], [t]), (ulong)(0x1000 + i))).ToArray();
            return new ConditionalDefinitions(types, _ => entries, (entry, generic) =>
            {
                var t = entry.Instance.MethodArguments[0];
                return generic ? plain(u) : own is null ? Refers(t) ? shared(t) : plain(t) : own(t);
            }).Of(shared(u), emitter);
        }

        check.True(all.Select(t => TypeConditions.Evaluate(t, types)).SequenceEqual([true, true, false, false, true]) && TypeConditions.Evaluate(new ArrayRef(types.Int32, 1), types) == true
            && TypeConditions.Evaluate(u, types) is null, "条件的值：引用类型和含引用的结构体成立，基元和不含引用的结构体不成立，未绑定的形参未知");
        GenericParameterRef Bound(NativeBindingKind kind, TypeRef layout) => (GenericParameterRef)u with { Binding = new(kind, layout, 0) };
        check.True(TypeConditions.Evaluate(Bound(NativeBindingKind.Reference, types.Object), types) == true && TypeConditions.Evaluate(Bound(NativeBindingKind.Scalar, types.Int32), types) == false
            && TypeConditions.Evaluate(Bound(NativeBindingKind.Aggregate, f.HolderStruct), types) == true && TypeConditions.Evaluate(Bound(NativeBindingKind.Shared, types.Object), types) is null, "形参绑定了原生布局时按布局判断，完全共享的入口未知");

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

        check.True(Of(Shared, Plain, [types.Object, types.Int32, f.Target]) is null, "反例：没有含引用的结构体见证，分不出条件是不是“T 是引用类型”");
        check.True(Of(Shared, Plain, [types.Object, f.HolderStruct]) is null, "反例：没有不含引用的见证");
        check.True(Of(Shared, Plain, own: t => t.Equals(f.HolderStruct) ? Plain(t) : Refers(t) ? Shared(t) : Plain(t)) is null, "反例：含引用的结构体实例没有执行这一段");
        check.True(Of(Shared, Plain, own: t => t.Equals(f.Target) ? null : Refers(t) ? Shared(t) : Plain(t)) is null, "反例：有登记的实例没有完整的方法体可核对");
        check.True(Of(Plain, Shared) is null, "反例：值类型的实例反而多执行一段");
        check.True(Of(Shared, Shared) is null, "反例：两份没有差别");

        // 差异不止一段：两次写入之间、末尾各多一次调用。
        ManagedBody Twice(TypeRef t) => Body(t, (0x100, [Write(0x104, 0), Clear(0x106, t), Write(0x108, 1), Clear(0x10c, t), Return(0x110)]));
        ManagedBody Once(TypeRef t) => Body(t, (0x100, [Write(0x104, 0), Write(0x108, 1), Clear(0x10c, t), Return(0x110)]));
        check.True(Of(Twice, Plain) is null && Of(Once, Plain) is not null, "反例：差异不止一段；只有末尾一段时可以");
        ManagedBody Both(TypeRef t) => Body(t, (0x100, [Write(0x104, 0), If(0x108, Positive(Count(2)), 0x110, 0x120)]), (0x110, [Clear(0x110, t), Write(0x114, 1), Return(0x118)]), (0x120, [Clear(0x120, t), Write(0x124, 2), Return(0x128)]));
        ManagedBody Neither(TypeRef t) => Body(t, (0x100, [Write(0x104, 0), If(0x108, Positive(Count(2)), 0x110, 0x120)]), (0x110, [Write(0x114, 1), Return(0x118)]), (0x120, [Write(0x124, 2), Return(0x128)]));
        check.True(Of(Both, Neither) is null, "反例：两条分支上各多一段");
        ManagedBody Reversed(TypeRef t) => Body(t, (0x100, [Write(0x104, 1), Write(0x108, 0), Return(0x10c)]));
        check.True(Of(Shared, Reversed) is null, "反例：两份的写入次序不同");
        // 段后还有共同的读取：读取按发生在第几个事件之后比较，多出的一段不计入。
        ManagedBody Copies(TypeRef t, bool clears, bool early) => Body(t, (0x100, [.. early ? [new ManagedAssignment(0x100, Local(1), Count(2))] : Array.Empty<ManagedStatement>(), Write(0x104, 0), .. clears ? [Clear(0x108, t)] : Array.Empty<ManagedStatement>(),
            .. early ? Array.Empty<ManagedStatement>() : [new ManagedAssignment(0x10c, Local(1), Count(2))], new ManagedStore(0x110, Count(3), Local(1)), Return(0x114)]));
        check.True(Of(t => Copies(t, true, false), t => Copies(t, false, false)) is not null, "多出的一段之后仍有相同的读取和写入");
        check.True(Of(t => Copies(t, true, false), t => Copies(t, false, true)) is null, "反例：同一个读取在一份里先于写入，在另一份里后于写入");
        ManagedBody Leaves(TypeRef t) => Body(t, (0x100, [Write(0x104, 0), If(0x108, Positive(Count(2)), 0x110, 0x118)]), (0x110, [Clear(0x110, t), Return(0x114)]), (0x118, [Write(0x118, 1), Return(0x11c)]));
        check.True(Of(Leaves, Plain) is null, "反例：多出的一段不回到共同的后续");
        ManagedBody Reads(TypeRef t) => Body(t, (0x100, [Write(0x104, 0), Write(0x108, 1), If(0x10c, Positive(Count(1)), 0x110, 0x118)]), (0x110, [Return(0x114)]), (0x118, [Return(0x118)]));
        check.True(Of(Reads, Plain) is null, "反例：多出的一段什么也没做");

        // 差异来自编码：对 T 判空、装箱、类型测试在值类型实例里被编译器折叠掉，不是源码里的类型条件。
        TypeRef Native(TypeRef t) => ReferenceEquals(t, u) ? Bound(NativeBindingKind.Reference, types.Object) : t;
        ManagedValue Value(TypeRef t) => new ArgumentValue(2, Native(t), types.ValueWidth(Native(t)));
        ManagedValue Null(TypeRef t) => new ConstantValue(0, Native(t), types.ValueWidth(Native(t)));
        // 类型形参的默认值只有绑定了引用布局时能写成空引用。
        ManagedBody Resets(TypeRef t, TypeRef native, bool clears) => Body(t, (0x100, [new ManagedStore(0x100, new ArrayElementValue(new ArgumentValue(1, new ArrayRef(t, 1), 64), Number(0), t, types.ValueWidth(t)), new ConstantValue(0, native, ReferenceEquals(t, u) ? 64 : types.ValueWidth(t))),
            .. clears ? [Clear(0x104, t)] : Array.Empty<ManagedStatement>(), Return(0x108)]));
        TypeRef[] scalars = [types.Object, types.Int32, f.HolderStruct];
        check.True(Of(t => Resets(t, Native(t), true), t => Resets(t, t, false), scalars, unwritable: true) is null, "反例：合成体里有一份写不出来");
        ManagedBody Guarded(TypeRef t, ManagedValue condition) => Body(t, (0x100, [Write(0x104, 0), Write(0x108, 1), If(0x10c, condition, 0x110, 0x118)]), (0x110, [Clear(0x110, t), Return(0x114)]), (0x118, [Return(0x118)]));
        check.True(Of(t => Guarded(t, new ComparisonValue(Cond.Ne, Value(t), Null(t), types.Boolean)), Plain) is null, "反例：差异来自对 T 判空");
        check.True(Of(t => Guarded(t, new ComparisonValue(Cond.Ne, new BoxValue(Value(t), t, types.Object), new ConstantValue(0, types.Object, 64), types.Boolean)), Plain) is null, "反例：差异来自装箱");
        // 差异来自字段布局：值类型实例逐个字段写，引用实例整体写。
        ManagedBody Whole(TypeRef t) => Body(t, (0x100, [new ManagedStore(0x100, new ArrayElementValue(new ArgumentValue(1, new ArrayRef(t, 1), 64), Number(0), t, types.ValueWidth(t)), Value(t)), Return(0x104)]));
        ManagedBody Pieces(TypeRef t) => Body(t, (0x100, [Write(0x100, 0), Write(0x104, 1), Return(0x108)]));
        check.True(Of(Whole, Pieces) is null, "反例：差异来自字段布局");

        Publication(check, f, types, skeleton, method, open, all, Shared, Plain, Refers);
        method.GenericParameters = [method.GenericParameters[0], new() { Name = "V", Position = 1, Attributes = 0 }];
        var pair = MethodRef.Open(method);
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

    /// <summary>折回到值类型实例的调用因发布体不同被拒：定义换成合成体，调用方不必重证；合成不了时照旧重证。</summary>
    private static void Publication(Assertions check, RuleCheckModel.Fixture f, ManagedTypes types, Skeleton skeleton, MethodDef method, MethodRef open, TypeRef[] all,
        Func<TypeRef, ManagedBody> shared, Func<TypeRef, ManagedBody> plain, Func<TypeRef, bool> refers)
    {
        var u = open.MethodArguments[0];
        var target = MethodRef.Open(f.Callers["CallRead"]);
        (bool Retried, int Reproved, int Recovered, ManagedBody? Definition, bool Settled) Run(TypeRef[] instances)
        {
            var (reproved, recoveredInstances) = (0, 0);
            var entries = instances.Select((t, i) => new NativeMethodEntry(new(method, [], [t]), (ulong)(0x1000 + i))).ToArray();
            var conditional = new ConditionalDefinitions(types, _ => entries, (entry, generic) =>
            {
                recoveredInstances++;
                return generic ? plain(u) : refers(entry.Instance.MethodArguments[0]) ? shared(entry.Instance.MethodArguments[0]) : plain(entry.Instance.MethodArguments[0]);
            });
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
            return (retried, reproved, recoveredInstances, definition, !publication.Retry(results, emitter, [], []));
        }
        check.True(Run(all) is { Retried: true, Reproved: 0, Definition: not null, Settled: true }, "折回被拒时定义换成合成体，值类型与引用类型的折回都保留，调用方不重证");
        check.True(Run([types.Object, types.Int32]) is { Retried: true, Reproved: 1, Recovered: 0, Definition: null, Settled: true }, "合成不了时保持单见证，调用方照旧重证");
    }
}
