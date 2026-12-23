using System.Reflection;
using Cpp2CS.Facts;
using Cpp2CS.Ir;
using Cpp2CS.Model;
using Cpp2CS.Recovery;
using Cpp2CS.Recovery.Inlining;

namespace Cpp2CS.Tests;

/// <summary>模板返回时的绑定：调用方在下一个观察点之前又改了模板写过的位置、最后的内容对不上时，按轨迹上最早相同的时刻绑定。</summary>
internal static partial class InlineRulesChecks
{
    /// <summary>Bag.Clear 与 Bag.Add 都改私有的 version 和 size；调用方内联了 Clear，后面紧跟着已证成的内联调用 Add。</summary>
    private sealed class BagFixture
    {
        public readonly Env E = CreateEnv();
        public readonly TypeDef Bag;
        public readonly DefinitionRef BagRef, PanelRef;
        public readonly FieldDef Version, Size, First, Second;
        public readonly MethodDef Clear, Add, Put, Caller, Observe;

        public BagFixture()
        {
            Bag = E.AddType(E.Core, "Core", "Bag", TypeAttributes.Public | TypeAttributes.Class);
            BagRef = Env.Ref(Bag);
            Version = E.AddField(Bag, "version", FieldAttributes.Private, E.Int32);
            Size = E.AddField(Bag, "size", FieldAttributes.Private, E.Int32);
            Clear = E.AddMethod(Bag, "Clear", MethodAttributes.Public, E.Void);
            Add = E.AddMethod(Bag, "Add", MethodAttributes.Public, E.Void);
            Put = E.AddMethod(Bag, "Put", MethodAttributes.Public, E.Void, ("value", E.Int32));
            var panel = E.AddType(E.App, "App", "Panel", TypeAttributes.Public | TypeAttributes.Class);
            PanelRef = Env.Ref(panel);
            First = E.AddField(panel, "first", FieldAttributes.Private, BagRef);
            Second = E.AddField(panel, "second", FieldAttributes.Private, BagRef);
            Observe = E.AddMethod(panel, "Observe", MethodAttributes.Public | MethodAttributes.Static, E.Void);
            Caller = E.AddMethod(panel, "Run", MethodAttributes.Public, E.Void);
        }

        public ManagedValue Int(long value) => new ConstantValue((uint)value, E.Int32, 32);
        public ManagedValue Plus(ManagedValue value, long more) => new BinaryValue(BinOp.Add, value, Int(more), E.Int32, 32);
        public FieldValue Read(ulong at, ManagedValue owner, FieldDef field, bool pending) => new(owner, Env.Ref(field), field.Type, field.Type.Equals(E.Int32) ? 32 : 64)
            { Pending = pending ? new PendingAccess(at, "内存 字段对调用方不可访问", false) : null };
        public ManagedStatement Set(ulong at, ManagedValue owner, FieldDef field, ManagedValue value, bool pending) =>
            new ManagedStore(at, Read(at, owner, field, false) with { Pending = pending ? new PendingAccess(at, "内存 字段对调用方不可访问", true) : null }, value);
        public ManagedValue Self(TypeRef type) => new ArgumentValue(-1, type, 64);
        public ManagedStatement Load(ulong at, int local, FieldDef field) => new ManagedAssignment(at, Env.Local(local, BagRef), Read(at, Self(PanelRef), field, false));
        public ManagedStatement Look(ulong at) => new ManagedCall(at, new ManagedInvocation(Env.Ref(Observe), null, [], false), null);
        public ManagedStatement CallAdd(ulong at, int local) => new ManagedCall(at, new ManagedInvocation(Env.Ref(Add), Env.Local(local, BagRef), [], false), null) { Inlined = true };

        /// <summary>version 加上 by。</summary>
        public ManagedStatement[] Bump(ulong at, ManagedValue owner, int scratch, bool pending, long by = 1) =>
        [
            new ManagedAssignment(at, Env.Local(scratch, E.Int32), Read(at, owner, Version, pending)),
            Set(at + 1, owner, Version, Plus(Env.Local(scratch, E.Int32), by), pending),
        ];

        public (MethodRef, ManagedBody) ClearBody => (Env.Ref(Clear), Body(Env.Ref(Clear), [.. Bump(1, Self(BagRef), 0, false), Set(3, Self(BagRef), Size, Int(0), false), new ManagedReturn(4, null)]));
        /// <summary>Add 改同样的两个字段：version 加二，size 加一。</summary>
        public (MethodRef, ManagedBody) AddBody => (Env.Ref(Add), Body(Env.Ref(Add), [.. Bump(1, Self(BagRef), 0, false, 2),
            new ManagedAssignment(3, Env.Local(1, E.Int32), Read(3, Self(BagRef), Size, false)), Set(4, Self(BagRef), Size, Plus(Env.Local(1, E.Int32), 1), false), new ManagedReturn(5, null)]));
        /// <summary>Put 把实参写进两个字段。</summary>
        public (MethodRef, ManagedBody) PutBody => (Env.Ref(Put), Body(Env.Ref(Put), Set(1, Self(BagRef), Version, new ArgumentValue(0, E.Int32, 32), false), Set(2, Self(BagRef), Size, new ArgumentValue(0, E.Int32, 32), false), new ManagedReturn(3, null)));

        public ManagedStatement[] Cleared(ulong at, int local) => [.. Bump(at, Env.Local(local, BagRef), local + 1, true), Set(at + 2, Env.Local(local, BagRef), Size, Int(0), true)];

        public TemplateResult Fold(ManagedStatement[] statements, params (MethodRef Method, ManagedBody Body)[] templates)
        {
            MethodRecoveryResult? Summary(MethodRef m) => templates.FirstOrDefault(t => t.Method.Equals(m)) is { Body: { } found } ? new(m, 0x100, found, []) : null;
            var evidence = new InlineEvidence(E.Types, Env.Ref(Caller), Summary, referenced: [.. templates.Select(t => t.Method)]);
            return new InlineProof(E.Types, Env.Ref(Caller), Summary, evidence).Run(Body(Env.Ref(Caller), [.. statements, new ManagedReturn(0x90, null)]), new Dictionary<Variable, PendingConstruction>(), 40);
        }

        /// <summary>折回后的调用，依次写成“方法(接收者的字段，实参)”；还有洞时为 null。</summary>
        public string? Calls(TemplateResult result)
        {
            if (result.Holes.Count > 0) return null;
            var statements = result.Body.Blocks.SelectMany(b => b.Statements).ToArray();
            var sources = statements.OfType<ManagedAssignment>().Where(a => a.Value is FieldValue).GroupBy(a => a.Target.Variable).ToDictionary(g => g.Key, g => ((FieldValue)g.Last().Value).Field.Field.Name);
            string Owner(ManagedValue? value) => value switch { LocalValue local => sources.GetValueOrDefault(local.Variable, "?"), FieldValue field => field.Field.Field.Name, _ => "" };
            return string.Join(" ", statements.OfType<ManagedCall>().Select(c =>
                $"{c.Invocation.Method.Method.Name}({string.Join(",", new[] { Owner(c.Invocation.Receiver) }.Concat(c.Invocation.Arguments.Select(a => a is ConstantValue k ? k.Bits.ToString() : "?")).Where(s => s.Length > 0))})"));
        }
    }

    private static void ReturnBinding(Assertions check)
    {
        ReturnBinding_LaterInlinedCall(check);
        ReturnBinding_EarliestMoment(check);
    }

    private static void ReturnBinding_LaterInlinedCall(Assertions check)
    {
        var f = new BagFixture();
        ManagedStatement[] clear = [f.Load(0x10, 10, f.First), .. f.Cleared(0x11, 10)];
        ManagedStatement[] add = [f.Load(0x20, 20, f.First), f.CallAdd(0x21, 20)];
        void Same(string? expected, string name, ManagedStatement[] statements, params (MethodRef, ManagedBody)[] templates)
        {
            var actual = f.Calls(f.Fold(statements, templates));
            check.True(actual == expected, $"返回时的绑定：{name}（应为 {expected ?? "留洞"}，实为 {actual ?? "留洞"}）");
        }
        Same("Clear(first) Observe()", "后面没有别的写入", [.. clear, f.Look(0x30)], f.ClearBody, f.AddBody);
        Same("Clear(first) Add(first) Observe()", "后面紧跟着同一个对象上已内联的 Add", [.. clear, .. add, f.Look(0x30)], f.ClearBody, f.AddBody);
        Same("Clear(first) Add(first)", "Add 之后直接返回", [.. clear, .. add], f.ClearBody, f.AddBody);
        Same("Clear(first) Clear(second) Add(second) Observe()", "两个对象先后清空，接收者各归各的",
            [.. clear, f.Load(0x18, 14, f.Second), .. f.Cleared(0x19, 14), f.Load(0x20, 20, f.Second), f.CallAdd(0x21, 20), f.Look(0x30)], f.ClearBody, f.AddBody);

        // 反例：没有任何时刻，调用方的内容与 Clear 写完时相同。
        var bag = Env.Local(10, f.BagRef);
        Same(null, "反例：两次写入合并成一次", [f.Load(0x10, 10, f.First), .. f.Bump(0x11, bag, 11, true, 3), f.Set(0x13, bag, f.Size, f.Int(1), true), f.Look(0x30)], f.ClearBody);
        Same(null, "反例：size 在 Add 之后才清零", [f.Load(0x10, 10, f.First), .. f.Bump(0x11, bag, 11, true), .. add, f.Set(0x23, bag, f.Size, f.Int(0), true), f.Look(0x30)], f.ClearBody, f.AddBody);
        Same(null, "反例：只清空了一半，另一半写在别的对象上", [f.Load(0x10, 10, f.First), f.Load(0x11, 14, f.Second), .. f.Bump(0x12, bag, 11, true),
            f.Set(0x14, Env.Local(14, f.BagRef), f.Size, f.Int(0), true), .. add, f.Look(0x30)], f.ClearBody, f.AddBody);
        Same(null, "反例：中途有人能看到只清空了一半", [f.Load(0x10, 10, f.First), .. f.Bump(0x11, bag, 11, true), f.Look(0x18), f.Set(0x19, bag, f.Size, f.Int(0), true), .. add, f.Look(0x30)], f.ClearBody, f.AddBody);
    }

    private static void ReturnBinding_EarliestMoment(Assertions check)
    {
        var f = new BagFixture();
        var bag = Env.Local(10, f.BagRef);
        ManagedStatement[] Put(ulong at, long value) => [f.Set(at, bag, f.Version, f.Int(value), true), f.Set(at + 1, bag, f.Size, f.Int(value), true)];
        var load = f.Load(0x10, 10, f.First);
        ManagedStatement[] twice = [load, .. Put(0x11, 1), .. Put(0x13, 2)];
        ManagedStatement[] add = [f.Load(0x20, 20, f.First), f.CallAdd(0x21, 20)];
        // 第一次 Put 的写入全被第二次覆盖，区域可以把它并进来；要紧的是实参取第二次的，Add 不被吞掉。
        foreach (var (name, after, expected) in new (string, ManagedStatement[], string)[] { ("最后的内容已经相同", [], "Put(first,2) Observe()"), ("后面还有 Add", add, "Put(first,2) Add(first) Observe()") })
        {
            var folded = f.Calls(f.Fold([.. twice, .. after, f.Look(0x30)], f.PutBody, f.AddBody));
            check.True(folded?.EndsWith(expected, StringComparison.Ordinal) == true, $"返回时的绑定：连着两次 Put，{name}（实为 {folded ?? "留洞"}）");
        }

        // 直接看联合执行的绑定：Put(value) 返回时，调用方先写 1 再写 2。
        (string? Failure, ulong? Value) Bind(long steps, params ManagedStatement[] statements)
        {
            var solver = new Solver(new TermTable(f.E.Types), f.E.Types);
            var interpreter = new Interpreter(f.E.Types, solver, new InlineEvidence(f.E.Types, Env.Ref(f.Caller), _ => null)) { Meter = new Meter(steps) };
            var (receiver, value, panel) = (interpreter.Atom(AtomKind.Formal, -1, f.BagRef), interpreter.Atom(AtomKind.Formal, 0, f.E.Int32), interpreter.Atom(AtomKind.Argument, -1, f.PanelRef));
            SideState Side(ManagedBody body, int id, Term[] arguments, bool tracing)
            {
                var program = Cpp2CS.Recovery.Inlining.Program.Compile(body, f.E.Types);
                return new SideState { Tracing = tracing, Frames = [new Frame { Program = program, Id = id, Unit = program.BlockUnits[0], Op = 0, Arguments = arguments, Temps = new Term[Math.Max(1, program.Temps)] }] };
            }
            var start = new JointPath { A = Side(f.PutBody.Item2, 1, [receiver, value], false), B = Side(Body(Env.Ref(f.Caller), [.. statements, new ManagedReturn(0x90, null)]), 0, [panel], true) };
            var outcomes = new Joint(interpreter, _ => null, JointMode.Discovery).Run(start, true);
            return (outcomes.FirstOrDefault(o => !o.Success)?.Failure, solver.Apply(value) is { IsConstant: true } bound ? bound.Bits : null);
        }
        ManagedStatement[] changed = [.. twice, f.Set(0x15, bag, f.Size, f.Int(3), true)];
        check.Equal(1UL, Bind(1000, changed).Value ?? 0, "返回时的绑定：最后的内容对不上时，取最早相同的时刻");
        check.Equal(2UL, Bind(1000, twice).Value ?? 0, "返回时的绑定：最后的内容相同");
        check.True(Bind(1000, load).Value is null, "返回时的绑定反例：调用方没有写过这个位置时不绑定");
        // 步数用完时停在调用方的半路上：只取已经走过的时刻，不猜后面的。
        var limited = Enumerable.Range(1, 60).Select(steps => (Steps: steps, Bound: Bind(steps, changed))).ToArray();
        check.True(limited[0].Bound is { Failure: not null, Value: null }, "返回时的绑定反例：步数在模板返回之前用完时失败，不绑定");
        check.True(limited.All(l => l.Bound.Value is null or 1 or 2) && limited[^1].Bound.Value == 1, $"返回时的绑定反例：步数在哪里用完，都不会绑定成没有同时出现过的内容（{string.Join(" ", limited.Select(l => l.Bound.Value?.ToString() ?? "-"))}）");
    }
}
