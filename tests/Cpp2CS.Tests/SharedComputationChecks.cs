using System.Reflection;
using Cpp2CS.Calls;
using Cpp2CS.Facts;
using Cpp2CS.Idioms;
using Cpp2CS.Ir;
using Cpp2CS.Machine.Flow;
using Cpp2CS.Managed;
using Cpp2CS.Managed.Analysis;
using Cpp2CS.Model;
using Cpp2CS.Recovery;
using Cpp2CS.Recovery.Calls;
using Cpp2CS.Recovery.Memory;
using Cpp2CS.Recovery.Typing;
using Cpp2CS.Recovery.Values;
using Convert = Cpp2CS.Ir.Convert;

namespace Cpp2CS.Tests;

/// <summary>每一步都多次用到前一步结果的运算（散列函数）：写出的大小不随轮数成倍增长，算出的值与机器语句一致，局部在每条路径上先赋值再使用。</summary>
internal static class SharedComputationChecks
{
    private static readonly ulong[] Samples = [0, 1, 0x8000000000000000, 0x0123456789ABCDEF, 0xFEDCBA9876543210, 0xFFFFFFFF, 0xDEADBEEFCAFEF00D];

    public static void Run(Assertions check)
    {
        Rearranged(check);
        Addresses(check);
        Division(check);
        Handler(check);
        foreach (var width in new[] { 64, 32 })
        {
            var (few, many) = (Lower(width, Straight(width, 12)), Lower(width, Straight(width, 36)));
            check.True(few.Holes == 0 && many.Holes == 0 && Size(many.Body) < 4 * Size(few.Body), $"{width} 位：轮数为三倍，写出的节点数从 {Size(few.Body)} 到 {Size(many.Body)}，没有成倍增长");
            check.True(Agrees(width, Straight(width, 12)) && Agrees(width, Straight(width, 36)), $"{width} 位：写出的方法体与机器语句算出同样的值");
            var low = Lower(width, Straight(width, 36, 7));
            check.True(low.Holes == 0 && Size(low.Body) < 4 * Size(few.Body) && Agrees(width, Straight(width, 36, 7)), $"{width} 位：只用结果的低 3 位时，不按 3 位宽把整条链重算一遍");
            check.True(Assigned(Lower(width, Straight(width, 1)).Body) == 0, $"{width} 位：展开不大的方法不引入局部");
            foreach (var form in new[] { Form.Arms, Form.After, Form.Loop })
                check.True(Lower(width, Branched(width, form)) is { Holes: 0, Body: { } body } && LocalDefinitions.Check(body) is null && Assigned(body) > 0 && Size(body) < 20_000 && Agrees(width, Branched(width, form)),
                    $"{width} 位 {form}：局部只在一定赋过值的地方使用，每条路径算出的值都对");
        }
    }

    /// <summary>运算的各段换了次序仍是那个运算；凑不满、或来自两个运算的不是。</summary>
    private static void Rearranged(Assertions check)
    {
        var syms = new SymTable();
        var (a, b) = (syms.Arg(0, 32), syms.Arg(1, 32));
        foreach (var op in new[] { BinOp.Add, BinOp.Xor })
        {
            var whole = syms.Binary(op, a, b, 32);
            Sym Rotated(Sym value, int by) => syms.Concat([syms.Slice(value, by, 32 - by), syms.Slice(value, 0, by)]);
            check.True(syms.Rearranged((ConcatSym)Rotated(whole, 7)) is var (origin, lows) && ReferenceEquals(origin, whole) && lows.SequenceEqual([7, 0]), $"{op} 的循环移位取自同一个运算");
            check.True(syms.Concat([syms.Slice(whole, 7, 25), syms.Slice(whole, 0, 7), syms.Const(0, 32)]) is ConcatSym extended && syms.Rearranged(extended) is var (wide, _) && ReferenceEquals(wide, whole), $"{op}：高位补零不影响");
            check.True(syms.Rearranged((ConcatSym)syms.Concat([syms.Slice(whole, 7, 25), syms.Slice(whole, 0, 6), syms.Const(1, 1)])) is null, $"反例 {op}：有一位来自别处");
            check.True(syms.Rearranged((ConcatSym)syms.Concat([syms.Slice(whole, 7, 25), syms.Slice(syms.Binary(op, a, syms.Const(12345, 32), 32), 0, 7)])) is null, $"反例 {op}：两段来自两个运算");
            check.True(syms.Rearranged((ConcatSym)syms.Concat([syms.Slice(whole, 8, 24), syms.Slice(whole, 8, 8)])) is null, $"反例 {op}：同一段取了两次");
        }
        // 单独一段也认得出属于哪个运算；比那个运算更早存在的不算：那个运算可能正是由它算出来的。
        var sum = syms.Binary(BinOp.Add, a, b, 32);
        check.True(syms.Origin(syms.Slice(sum, 0, 3)) is var (owner, at) && ReferenceEquals(owner, sum) && at == 0 && syms.Origin(sum) is null, "取低几位的窄运算属于原来的运算");
        var mixed = syms.Binary(BinOp.Xor, a, syms.Concat([syms.Slice(b, 5, 27), syms.Slice(b, 0, 5)]), 32);
        check.True(syms.Origin(syms.Slice(syms.Slice(mixed, 9, 20), 2, 6)) is var (outer, bit) && ReferenceEquals(outer, mixed) && bit == 11, "从片里再取的片属于最初的运算");
        var (low, high) = (syms.Arg(2, 8), syms.Arg(3, 8));
        var early = syms.Binary(BinOp.Or, low, high, 8);
        var later = syms.Binary(BinOp.Or, syms.Concat([low, early, syms.Const(0, 16)]), syms.Concat([high, syms.Const(0, 24)]), 32);
        check.True(ReferenceEquals(syms.Slice(later, 0, 8), early) && syms.Origin(early) is null, "反例：大运算里用到的窄运算不反过来属于它");
        // 洞的说明里写出整个表达式：长度有上限。
        for (var i = 0; i < 64; i++) sum = syms.Binary(BinOp.Xor, sum, syms.Binary(BinOp.Shl, sum, syms.Const(3, 8), 32), 32);
        check.True(sum.ToString().Length < 100_000 && sum.ToString().Contains('…') && syms.Binary(BinOp.Add, a, b, 32).ToString() == "Add(arg0, arg1)", "展开之后很长的表达式只写出前面一部分");
    }

    /// <summary>元素的地址也是反复用到的运算，但它归位置的写法管；下标里的数值照样落成局部。</summary>
    private static void Addresses(Assertions check)
    {
        var writer = Start(32);
        var index = new Convert(ConvKind.SignExtend, writer.Sum(writer.Rounds(State(writer), 10)), 64);
        var items = writer.Fresh();
        writer.Statements.Add(new Define(writer.Address, items, new Load(new Binary(BinOp.Add, new Use(new Variable(Storage.Gpr(4), 0), 64), Expr.C(0x10, 64), 64), 64)));
        var (first, at, next, count, counted, total, added) = (writer.Fresh(), writer.Fresh(), writer.Fresh(), writer.Fresh(), writer.Fresh(), writer.Fresh(), writer.Fresh());
        var (zero, none) = (writer.Fresh(), writer.Fresh());
        writer.Statements.AddRange([new Define(writer.Address, first, new Binary(BinOp.Add, new Binary(BinOp.Add, new Use(items, 64), new Binary(BinOp.Shl, index, Expr.C(2, 8), 64), 64), Expr.C(0x20, 64), 64)),
            new Define(writer.Address, zero, Expr.C(0, 64)), new Define(writer.Address, none, new Convert(ConvKind.ZeroExtend, new Load(new Use(first, 64), 32), 64)), new Jump(writer.Address, 0x10000)]);
        var entry = new Block(0) { End = 0x10000, Statements = writer.Statements };
        var loop = new Block(0x10000) { End = 0x20000, Statements = [new Phi(0x10000, at, [first, next]), new Phi(0x10000, count, [zero, counted]), new Phi(0x10000, total, [none, added]),
            new Define(0x10004, added, writer.Whole(writer.Sum(writer.Word(new Use(total, 64)), new Load(new Use(first, 64), 32)))), new Define(0x10008, next, new Binary(BinOp.Add, new Use(at, 64), Expr.C(4, 64), 64)),
            new Define(0x1000c, counted, new Binary(BinOp.Add, new Use(count, 64), Expr.C(1, 64), 64)), new Branch(0x10010, new Compare(Cond.Ult, new Use(counted, 64), Expr.C(4, 64)), 0x10000, 0x20000)] };
        var end = new Block(0x20000) { End = 0x30000, Statements = [new Return(0x20000) { Pieces = [new(0, new Use(added, 64))] }] };
        MachineFunction.AddEdge(entry, loop); MachineFunction.AddEdge(loop, loop); MachineFunction.AddEdge(loop, end);
        var (body, holes) = Lower(32, [entry, loop, end]);
        var values = body!.Blocks.SelectMany(b => b.Statements).SelectMany(s => ManagedValues.Of(s).Concat(ManagedValues.CopiedValues(s))).SelectMany(ManagedValues.Walk).ToArray();
        check.True(holes == 0 && Assigned(body) > 10 && Size(body) < 5_000 && !values.OfType<BinaryValue>().Any(v => v.Left.Type is ArrayRef || v.Right.Type is ArrayRef), "下标用到这些运算时落成局部，数组元素照旧写成元素，没有对数组引用做的算术");
    }

    /// <summary>条件选择的一路里的除法：机器码先算好再选，除以零不抛出；写出的方法体不能提前求值。</summary>
    private static void Division(Assertions check)
    {
        var writer = Start(64);
        var divisor = writer.Inputs[3];
        var quotient = writer.Define(new Binary(BinOp.UDiv, writer.Sum(writer.Rounds(State(writer), 10)), divisor, 64));
        Expr Picked(ulong otherwise) => writer.Define(new Select(new Compare(Cond.Eq, divisor, Expr.C(0, 64)), Expr.C(otherwise, 64), quotient, 64));
        writer.Statements.Add(writer.Give(writer.Sum(Picked(5), Picked(7))));
        var body = Lower(64, [new Block(0) { End = 0x10000, Statements = writer.Statements }]).Body!;
        check.True(body.Blocks.SelectMany(b => b.Statements).OfType<ManagedAssignment>().All(a => !Unguarded(a.Value)) && Assigned(body) > 0, "反例：会抛出的除法不提前到条件之外");
        // 除数是不为零的常量时不会抛出，后面反复用到它的运算照样落成局部。
        List<Block> Scaled()
        {
            var writer = Start(64);
            var state = writer.Rounds(State(writer), 4).Select(v => writer.Define(new Binary(BinOp.UDiv, v, Expr.C(1000003, 64), 64))).ToArray();
            writer.Statements.Add(writer.Give(writer.Sum(writer.Rounds(state, 16))));
            return [new Block(0) { End = 0x10000, Statements = writer.Statements }];
        }
        check.True(Lower(64, Scaled()) is { Holes: 0 } scaled && Size(scaled.Body) < 10_000 && Agrees(64, Scaled()), "除以不为零的常量没有副作用");
        static bool Unguarded(ManagedValue value) => value is BinaryValue { Op: BinOp.UDiv } || value is not ChoiceValue && ManagedValues.Children(value).Any(Unguarded);
    }

    /// <summary>受保护的块可能在赋值之前就离开：处理块之后的代码自己再算一遍。</summary>
    private static void Handler(Assertions check)
    {
        foreach (var caught in new[] { false, true })
        {
            var blocks = Branched(64, Form.After);
            var (head, left, join) = (blocks[0], blocks[1], blocks[3]);
            // 去掉分支：唯一的一臂通向合流，它算过的在合流处都可用；有处理块时不再可用。
            var pad = blocks[2];
            head.Statements[^1] = new Jump(head.Statements[^1].Address, left.Start);
            MachineFunction.RemoveEdge(head, pad);
            if (caught) { MachineFunction.AttachHandler(left, pad); pad.IsLandingPad = true; }
            else { MachineFunction.RemoveEdge(pad, join); blocks.Remove(pad); }
            var after = Lower(64, blocks).Body?.Blocks.FirstOrDefault(b => b.Address == join.Start);
            var assigned = after?.Statements.OfType<ManagedAssignment>().Count() ?? -1;
            check.True(caught ? assigned > 10 : assigned is >= 0 and < 5, $"合流之前算过的{(caught ? "可能没有算完，合流之后自己再算" : "直接用")}：{assigned} 次赋值");
        }
    }

    private enum Form { Arms, After, Loop }

    /// <summary>构造一段机器语句，并能直接计算它。</summary>
    private sealed class Writer(int width, Expr[] inputs)
    {
        private int next;
        private ulong at = 0x10;
        public Expr[] Inputs { get; } = inputs;
        public List<Stmt> Statements { get; set; } = [];
        public ulong Address => at += 4;
        public Expr Word(Expr value) => width == 64 ? value : new Convert(ConvKind.Truncate, value, 32);
        public Expr Whole(Expr value) => width == 64 ? value : new Convert(ConvKind.ZeroExtend, value, 64);
        public Variable Fresh() => new(Storage.Gpr(11), ++next);
        public Expr Define(Expr value)
        {
            var target = Fresh();
            Statements.Add(new Define(Address, target, Whole(value)));
            return Word(new Use(target, 64));
        }
        private Expr Op(BinOp op, Expr left, Expr right) => new Binary(op, left, right, width);
        public Expr Rotated(Expr value, int by) => Op(BinOp.Or, Op(BinOp.LShr, value, Expr.C((ulong)by, 8)), Op(BinOp.Shl, value, Expr.C((ulong)(width - by), 8)));
        public Expr Sum(params Expr[] terms) => terms.Aggregate((x, y) => Op(BinOp.Add, x, y));

        /// <summary>SHA-2 的轮函数：八个状态字，每轮算出两个新的。</summary>
        public Expr[] Rounds(Expr[] state, int rounds)
        {
            for (var round = 0; round < rounds; round++)
            {
                var (a, b, c, d, e, f, g, h) = (state[0], state[1], state[2], state[3], state[4], state[5], state[6], state[7]);
                var first = Define(Sum(h, Op(BinOp.Xor, Op(BinOp.Xor, Rotated(e, 14), Rotated(e, 18)), Rotated(e, 5)), Op(BinOp.Xor, Op(BinOp.And, e, f), Op(BinOp.And, new Unary(UnOp.Not, e, width), g)),
                    Expr.C((ulong)(round + 1) * 0x9E3779B9 & Expr.Mask(width), width)));
                var second = Define(Sum(Op(BinOp.Xor, Op(BinOp.Xor, Rotated(a, 28), Rotated(a, 7)), Rotated(a, 13)), Op(BinOp.Xor, Op(BinOp.Xor, Op(BinOp.And, a, b), Op(BinOp.And, a, c)), Op(BinOp.And, b, c))));
                state = [Define(Op(BinOp.Add, first, second)), a, b, c, Define(Op(BinOp.Add, d, first)), e, f, g];
            }
            return state;
        }
        public Return Give(Expr value) => new(Address) { Pieces = [new(0, Whole(value))] };
    }

    private static Writer Start(int width)
    {
        var writer = new Writer(width, [.. Enumerable.Range(0, 4).Select(i => (Expr)new Use(new Variable(Storage.Gpr(i), 0), 64))]);
        return writer;
    }

    private static Expr[] State(Writer writer) => [.. Enumerable.Range(0, 8).Select(i => writer.Word(writer.Inputs[i % 4]))];

    private static List<Block> Straight(int width, int rounds, ulong mask = ulong.MaxValue)
    {
        var writer = Start(width);
        var state = writer.Rounds(State(writer), rounds);
        // 最后从运算中间取几位，这一段不是循环移位的一部分。
        var middle = new Binary(BinOp.And, new Binary(BinOp.LShr, new Binary(BinOp.Xor, state[0], writer.Rotated(state[4], 11), width), Expr.C(9, 8), width), Expr.C(0x1f, width), width);
        var result = writer.Sum([.. state, middle]);
        writer.Statements.Add(writer.Give(mask == ulong.MaxValue ? result : new Binary(BinOp.And, result, Expr.C(mask, width), width)));
        return [new Block(0) { End = 0x10000, Statements = writer.Statements }];
    }

    /// <summary>两臂各算一遍同样的几轮（Arms）；一臂算过、合流之后又算一遍（After）；循环里算，下一次用上一次的结果（Loop）。</summary>
    private static List<Block> Branched(int width, Form form)
    {
        var writer = Start(width);
        Block Take(ulong start, ulong end)
        {
            var block = new Block(start) { End = end, Statements = writer.Statements };
            writer.Statements = [];
            return block;
        }
        var test = new Compare(Cond.Ult, writer.Inputs[0], writer.Inputs[1]);
        if (form == Form.Loop)
        {
            var counter = (First: writer.Fresh(), Merged: writer.Fresh(), Next: writer.Fresh());
            var merged = Enumerable.Range(0, 8).Select(_ => writer.Fresh()).ToArray();
            writer.Statements.Add(new Define(writer.Address, counter.First, Expr.C(0, 64)));
            var initial = State(writer).Select(v => { var target = writer.Fresh(); writer.Statements.Add(new Define(writer.Address, target, writer.Whole(v))); return target; }).ToArray();
            writer.Statements.Add(new Jump(writer.Address, 0x10000));
            var entry = Take(0, 0x10000);
            var state = writer.Rounds([.. merged.Select(v => writer.Word(new Use(v, 64)))], 10);
            var back = state.Select(v => { var target = writer.Fresh(); writer.Statements.Add(new Define(writer.Address, target, writer.Whole(v))); return target; }).ToArray();
            writer.Statements.Add(new Define(writer.Address, counter.Next, new Binary(BinOp.Add, new Use(counter.Merged, 64), Expr.C(1, 64), 64)));
            writer.Statements.Add(new Branch(writer.Address, new Compare(Cond.Ult, new Use(counter.Next, 64), Expr.C(3, 64)), 0x10000, 0x20000));
            var loop = Take(0x10000, 0x20000);
            loop.Statements.InsertRange(0, merged.Select((v, i) => (Stmt)new Phi(0x10000, v, [initial[i], back[i]])).Append(new Phi(0x10000, counter.Merged, [counter.First, counter.Next])));
            writer.Statements.Add(writer.Give(writer.Sum([.. back.Select(v => writer.Word(new Use(v, 64)))])));
            var end = Take(0x20000, 0x30000);
            MachineFunction.AddEdge(entry, loop); MachineFunction.AddEdge(loop, loop); MachineFunction.AddEdge(loop, end);
            return [entry, loop, end];
        }
        writer.Statements.Add(new Branch(writer.Address, test, 0x20000, 0x10000));
        var head = Take(0, 0x10000);
        Block Arm(ulong start, ulong end, bool computes, out Variable result)
        {
            result = writer.Fresh();
            writer.Statements.Add(new Define(writer.Address, result, writer.Whole(computes ? writer.Sum(writer.Rounds(State(writer), 10)) : writer.Word(writer.Inputs[2]))));
            writer.Statements.Add(new Jump(writer.Address, 0x30000));
            return Take(start, end);
        }
        var left = Arm(0x10000, 0x20000, true, out var one);
        var right = Arm(0x20000, 0x30000, form == Form.Arms, out var two);
        var joined = writer.Fresh();
        var tail = form == Form.After ? writer.Sum([writer.Word(new Use(joined, 64)), .. writer.Rounds(State(writer), 10)]) : writer.Word(new Use(joined, 64));
        writer.Statements.Add(writer.Give(tail));
        var join = Take(0x30000, 0x40000);
        join.Statements.Insert(0, new Phi(0x30000, joined, [one, two]));
        MachineFunction.AddEdge(head, right); MachineFunction.AddEdge(head, left); MachineFunction.AddEdge(left, join); MachineFunction.AddEdge(right, join);
        return [head, left, right, join];
    }

    private static (ManagedBody? Body, int Holes) Lower(int width, List<Block> blocks)
    {
        var f = new FoldedCallChecks.Fixture();
        var number = width == 64 ? f.Int64 : f.Int32;
        var host = f.AddType("Tests.dll", "Hash", TypeAttributes.Public);
        var holder = f.AddType("Tests.dll", "Holder", TypeAttributes.Public);
        holder.Size = 8;
        holder.Fields = [new() { Index = 0, Owner = holder, Name = "Items", Type = new ArrayRef(number, 1) { IsVector = true }, Attributes = FieldAttributes.Public, Offset = 0 }];
        var caller = f.AddMethod(host, "Mix", MethodAttributes.Public | MethodAttributes.Static, number, 0x06000001, [.. "abcd".Select(n => f.Param(n.ToString(), number)), f.Param("holder", new DefinitionRef(holder, []))]);
        var function = new MachineFunction { Entry = 0, Range = new(0, 0x40000, CodeRegion.Managed, default), Blocks = blocks };
        function.Renumber();
        var facts = f.BuildFacts([]);
        var method = MethodRef.Open(caller);
        var environment = new MethodEnvironment(method, facts.Abi.Machine(method, out _)!, new CallShapes(facts, facts.Abi, (_, _) => false));
        var analysis = new MethodAnalysis(method, 0, environment.Signature, function, new(), new([]), ValueModel.Build(function, environment)) { Environment = environment };
        var lowered = MethodDecompiler.Lower(analysis, f.Types, facts, _ => null, _ => null);
        return (lowered.Body ?? lowered.Partial, lowered.Holes.Count);
    }

    private static long Size(ManagedBody? body) => body?.Blocks.SelectMany(b => b.Statements).SelectMany(s => ManagedValues.Of(s).Concat(ManagedValues.CopiedValues(s))).SelectMany(ManagedValues.Walk).LongCount() ?? long.MaxValue;
    private static int Assigned(ManagedBody? body) => body?.Blocks.SelectMany(b => b.Statements).OfType<ManagedAssignment>().Count() ?? -1;

    /// <summary>机器语句与写出的方法体分别执行，几组输入的返回值相同。</summary>
    private static bool Agrees(int width, List<Block> blocks)
    {
        var body = Lower(width, blocks).Body;
        if (body is null) return false;
        for (var i = 0; i < Samples.Length; i++)
        {
            var inputs = Enumerable.Range(0, 4).Select(j => Samples[(i + j * (j + 1)) % Samples.Length] & Expr.Mask(width)).ToArray();
            if ((Native(blocks, inputs) & Expr.Mask(width)) != Managed(body, inputs)) return false;
        }
        return true;
    }

    private static ulong Native(List<Block> blocks, ulong[] inputs)
    {
        var known = new Dictionary<Variable, ulong>();
        ulong Of(Expr value) => value switch
        {
            Const c => c.Value,
            Use { Variable: { Version: 0 } entry } => inputs[Enumerable.Range(0, 4).First(i => entry.Storage == Storage.Gpr(i))],
            Use use => known[use.Variable],
            Unary { Op: UnOp.Not } not => ~Of(not.Operand) & Expr.Mask(not.Width),
            Convert convert => Of(convert.Operand) & Expr.Mask(convert.Width),
            Compare { Cond: Cond.Ult } compare => Of(compare.Left) < Of(compare.Right) ? 1UL : 0,
            Binary binary => Combine(binary.Op, Of(binary.Left), Of(binary.Right), binary.Width),
            _ => throw new NotSupportedException(value.ToString()),
        };
        var (block, from) = (blocks[0], (Block?)null);
        while (true)
        {
            var merged = block.Statements.OfType<Phi>().Select(p => (p.Target, Value: known[p.Sources[block.Predecessors.IndexOf(from!)]])).ToArray();
            foreach (var (target, value) in merged) known[target] = value;
            ulong? next = null;
            foreach (var statement in block.Statements)
                switch (statement)
                {
                    case Define define: known[define.Target] = Of(define.Value); break;
                    case Jump jump: next = jump.Target; break;
                    case Branch branch: next = Of(branch.Condition) != 0 ? branch.Target : branch.Fallthrough; break;
                    case Return ret: return Of(ret.Pieces[0].Value);
                }
            (block, from) = (blocks.First(b => b.Start == next), block);
        }
    }

    private static ulong Managed(ManagedBody body, ulong[] inputs)
    {
        var known = new Dictionary<Variable, ulong>();
        ulong Of(ManagedValue value) => value switch
        {
            ConstantValue constant => constant.Bits,
            ArgumentValue argument => inputs[argument.Index],
            LocalValue local => known[local.Variable],
            UnaryValue { Op: UnOp.Not } not => ~Of(not.Operand) & Expr.Mask(not.Width),
            ConversionValue { Kind: ConvKind.SignExtend } wide => (ulong)((long)(Of(wide.Operand) << 64 - wide.Operand.Width) >> 64 - wide.Operand.Width) & Expr.Mask(wide.Width),
            ConversionValue narrow => Of(narrow.Operand) & Expr.Mask(narrow.Width),
            ComparisonValue compare => compare.Condition switch
            {
                Cond.Ult => Of(compare.Left) < Of(compare.Right),
                Cond.Uge => Of(compare.Left) >= Of(compare.Right),
                Cond.Slt => (long)Of(compare.Left) < (long)Of(compare.Right),
                Cond.Sge => (long)Of(compare.Left) >= (long)Of(compare.Right),
                _ => throw new NotSupportedException(compare.Condition.ToString()),
            } ? 1UL : 0,
            NegatedValue negated => Of(negated.Operand) ^ 1,
            BinaryValue binary => Combine(binary.Op, Of(binary.Left), Of(binary.Right), binary.Width),
            _ => throw new NotSupportedException(value.GetType().Name),
        };
        var block = body.Blocks[0];
        while (true)
        {
            ManagedEdge? next = null;
            foreach (var statement in block.Statements)
                switch (statement)
                {
                    case ManagedAssignment assignment: known[assignment.Target.Variable] = Of(assignment.Value); break;
                    case ManagedReturn ret: return Of(ret.Value!);
                    case ManagedJump jump: next = jump.Edge; break;
                    case ManagedBranch branch: next = Of(branch.Condition) != 0 ? branch.Taken : branch.Fallthrough; break;
                    default: throw new NotSupportedException(statement.GetType().Name);
                }
            var copies = next!.Copies.Select(c => (c.Target.Variable, Value: Of(c.Value))).ToArray();
            foreach (var (target, value) in copies) known[target] = value;
            block = body.Blocks.First(b => b.Address == next.Target);
        }
    }

    private static ulong Combine(BinOp op, ulong left, ulong right, int width) => Expr.Mask(width) & op switch
    {
        BinOp.Add => left + right,
        BinOp.Sub => left - right,
        BinOp.And => left & right,
        BinOp.Or => left | right,
        BinOp.Xor => left ^ right,
        BinOp.Shl => left << (int)right,
        BinOp.LShr => (left & Expr.Mask(width)) >> (int)right,
        BinOp.UDiv => (left & Expr.Mask(width)) / (right & Expr.Mask(width)),
        _ => throw new NotSupportedException(op.ToString()),
    };
}
