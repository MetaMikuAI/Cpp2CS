using System.Text;
using Cpp2CS.Contracts;
using Cpp2CS.Front.X64;
using Cpp2CS.Ir;
using Cpp2CS.Machine.Arm64;
using Cpp2CS.Machine.Flow;
using Cpp2CS.Machine.Ssa;
using Cpp2CS.Model;

namespace Cpp2CS.Tests;

/// <summary>
/// 成对用例：同一句 C 由同一个编译器出三个平台的机器码（PairedCode.tsv：名字、C、arm64、x64 SysV、x64 Windows），提升归一之后的文本必须相同。
/// 编译器自己排的次序不算：可交换的操作数、比较的左右、扩展写在读取上还是写在用处，比较之前先排成一样。
/// 还不相同的逐条登记原因，清单只许减少；变得相同了也要报，好把它从清单里去掉。
/// </summary>
internal static class PairedCodeChecks
{
    private static readonly Dictionary<string, string> Different = Listed(
        ("div2 rem8 abs_ sel_inc clz", "编译器选了不同的算法，值相同但不是换写法"),
        ("divv remv udivv div64", "x64 的除法是两倍宽除以一倍宽，符号层再收窄"),
        ("f2u d2u ul2f", "x64 经有符号数转换，超出范围时结果不同"),
        ("boolnot pack", "窄实参的高位由谁清零，两边的约定不同；arm64 的拼接另写成位段插入"),
        ("selm1", "无符号的界在 0 上（x > 0 就是 x != 0）：越界检查的规则还依赖原来的写法"),
        ("fsel early sum", "基本块的划分与循环计数的选择"),
        ("st0x2 st0x3 cp32 cp12", "整块清零与搬运的宽度和次序，归整块操作一条"),
        ("callp callv callt", "目标未定的调用按各平台的候选寄存器列实参"));

    private static Dictionary<string, string> Listed(params (string Names, string Reason)[] groups)
    {
        var listed = new Dictionary<string, string>();
        foreach (var (names, reason) in groups)
            foreach (var name in names.Split(' ')) listed[name] = reason;
        return listed;
    }

    public static void Run(Assertions check)
    {
        using var reader = new StreamReader(typeof(PairedCodeChecks).Assembly.GetManifestResourceStream("PairedCode.tsv")!);
        var platforms = new (bool Arm, CallingConvention Convention)[] { (true, Arm64Machine.CreateConvention()), (false, X64Machine.CreateSysVConvention()), (false, X64Machine.CreateWin64Convention()) };
        var seen = new HashSet<string>();
        while (reader.ReadLine() is { } line)
        {
            var row = line.Split('\t');
            var (name, source) = (row[0], row[1]);
            seen.Add(name);
            var texts = platforms.Select((p, i) => Text(System.Convert.FromHexString(row[i + 2]), p.Arm, p.Convention, source)).ToArray();
            var same = texts.Distinct().Count() == 1;
            if (Different.ContainsKey(name)) check.True(!same, $"成对用例：{name} 已经相同，从清单里去掉");
            else check.True(same, $"成对用例：{source} → {string.Join(" ｜ ", texts)}");
        }
        check.Equal("", string.Join(" ", Different.Keys.Except(seen)), "成对用例：清单里的名字都有对应的机器码");
    }

    private static string Text(byte[] code, bool arm, CallingConvention convention, string source)
    {
        var function = Lifted(code, arm);
        var open = source.IndexOf('(');
        var result = source[..source.IndexOf(' ')];
        var parameters = Parameters(source, open);
        var width = Width(result);
        Expr? returned = result == "void" ? null : new Read(result is "f32" or "f64" ? convention.FloatResults[0] : convention.IntegerResults[0], width);
        var errors = Lowering.Registers(function, convention, new ConservativeCallModel(convention), returned);
        if (errors.Count == 0) errors = Lowering.Cleanup(function);
        if (errors.Count > 0) return "失败：" + errors[0];
        return new Printer(function, convention, parameters).Text();
    }

    private static int Width(string type) => type switch { "u8" or "i8" => 8, "u16" or "i16" => 16, "u32" or "i32" or "f32" => 32, _ => 64 };

    private static string[] Parameters(string source, int open)
    {
        var (depth, start, found) = (0, open + 1, new List<string>());
        for (var i = open; i < source.Length; i++)
        {
            if (source[i] == '(') depth++;
            if (source[i] is ',' && depth == 1 || source[i] == ')' && depth == 1) { found.Add(source[start..i]); start = i + 1; }
            if (source[i] == ')' && --depth == 0) break;
        }
        return found.Where(p => p is not ("" or "void")).ToArray();
    }

    /// <summary>按跳转目标切块，不经映像与展开表。</summary>
    private static MachineFunction Lifted(byte[] code, bool arm)
    {
        var units = new List<(ulong Start, ulong End, List<Stmt> Statements)>();
        for (var at = 0; at < code.Length;)
        {
            var statements = new List<Stmt>();
            var size = arm ? 4 : X64Lifter.Lift((ulong)at, code.AsSpan(at), statements);
            if (arm) Arm64Lifter.Lift((ulong)at, BitConverter.ToUInt32(code, at), statements);
            units.Add(((ulong)at, (ulong)(at + size), statements));
            at += size;
        }
        var leaders = new HashSet<ulong> { 0 };
        foreach (var (_, end, statements) in units)
            switch (statements.LastOrDefault())
            {
                case Branch branch: leaders.Add(branch.Target); leaders.Add(branch.Fallthrough); break;
                case Jump jump: leaders.Add(jump.Target); leaders.Add(end); break;
                case Return or IndirectJump or Opaque: leaders.Add(end); break;
            }
        var blocks = new SortedDictionary<ulong, Block>();
        Block current = null!;
        foreach (var (start, end, statements) in units)
        {
            if (leaders.Contains(start)) blocks[start] = current = new Block(start);
            current.Statements.AddRange(statements);
            current.End = end;
        }
        foreach (var block in blocks.Values)
            switch (block.Statements.LastOrDefault())
            {
                case Branch branch: MachineFunction.AddEdge(block, blocks[branch.Target]); MachineFunction.AddEdge(block, blocks[branch.Fallthrough]); break;
                case Jump jump: MachineFunction.AddEdge(block, blocks[jump.Target]); break;
                case Return or IndirectJump or Opaque: break;
                case var _ when blocks.TryGetValue(block.End, out var next): block.Statements.Add(new Jump(block.End, next.Start)); MachineFunction.AddEdge(block, next); break;
            }
        var function = new MachineFunction { Entry = 0, Range = new(0, (ulong)code.Length, CodeRegion.Managed, default), Blocks = [.. blocks.Values] };
        function.Renumber();
        return function;
    }

    /// <summary>实参写成第几个，其余变量按出现次序编号，没有副作用的定义代入使用处。</summary>
    private sealed class Printer(MachineFunction function, CallingConvention convention, string[] parameters)
    {
        private readonly Dictionary<Variable, string> names = [];
        private readonly Dictionary<Variable, Expr> values = [];
        private int fresh;

        public string Text()
        {
            var (integers, floats) = (0, 0);
            for (var i = 0; i < parameters.Length; i++)
            {
                var real = parameters[i].StartsWith("f32", StringComparison.Ordinal) && !parameters[i].Contains('*') || parameters[i].StartsWith("f64", StringComparison.Ordinal) && !parameters[i].Contains('*');
                var at = convention.PositionalSlots ? i : real ? floats : integers;
                if (real) floats++; else integers++;
                names[new((real ? convention.FloatArguments : convention.IntegerArguments)[at], 0)] = $"arg{i}";
            }
            foreach (var define in function.Blocks.SelectMany(b => b.Statements).OfType<Define>())
                if (define.Value is Ir.Convert { Kind: ConvKind.ZeroExtend, Operand: Load { Width: < 64 } load }) values[define.Target] = Fold.Convert(ConvKind.ZeroExtend, new Use(Narrow(define.Target, load.Width), load.Width), define.Target.Width);
                else if (!ExprMap.Walk(define.Value).Any(e => e is Load or Intrinsic)) values[define.Target] = define.Value;
            var text = new StringBuilder();
            foreach (var block in function.Blocks)
            {
                text.Append($"L{block.Index}: ");
                foreach (var statement in block.Statements) text.Append(Line(block, statement));
            }
            return text.ToString().Trim();
        }

        private static Variable Narrow(Variable variable, int width) => new(new Storage(variable.Storage.Bank, variable.Storage.Index, width), variable.Version);

        private string Line(Block block, Stmt statement) => statement switch
        {
            Define { Value: Ir.Convert { Kind: ConvKind.ZeroExtend, Operand: Load { Width: < 64 } load } } define => $"{Name(Narrow(define.Target, load.Width))} = {Shown(load)}; ",
            Define define when values.ContainsKey(define.Target) => "",
            Define define => $"{Name(define.Target)} = {Shown(define.Value)}; ",
            Phi phi => $"{Name(phi.Target)} = φ({string.Join(", ", phi.Sources.Select(s => Shown(new Use(s, s.Width))))}); ",
            Store store => $"[{Shown(store.Target)}]:{store.Value.Width} = {Shown(store.Value)}; ",
            Branch branch => $"if {Shown(branch.Condition)} L{block.Successors[0].Index} L{block.Successors[1].Index}; ",
            Jump => $"L{block.Successors[0].Index}; ",
            Return done => $"返回 {(done.Value is null ? "" : Shown(done.Value))} ",
            Nop => "",
            _ => statement + "; ",
        };

        private string Name(Variable variable) => names.TryGetValue(variable, out var name) ? name : names[variable] = variable.Version == 0 ? $"入口{variable.Storage}" : $"v{fresh++}";

        private string Shown(Expr expression) => Print(CanonicalForm.Of(Fold.Simplify(Expanded(expression))));

        private Expr Expanded(Expr expression) => ExprMap.Map(expression, e => e is Use use && values.TryGetValue(use.Variable, out var value) ? Fold.Convert(ConvKind.Truncate, Expanded(value), use.Width) : null);

        private string Print(Expr expression)
        {
            string Ordered(string op, Expr left, Expr right) => $"({string.Join($" {op} ", new[] { Print(left), Print(right) }.Order(StringComparer.Ordinal))})";
            switch (expression)
            {
                case Use use: return $"{Name(use.Variable)}.{use.Width}";
                case Const constant: return constant.ToString();
                case Binary { Op: BinOp.Add or BinOp.Mul or BinOp.And or BinOp.Or or BinOp.Xor or BinOp.FAdd or BinOp.FMul } both: return Ordered(both.Op.ToString(), both.Left, both.Right);
                case Binary binary: return $"({Print(binary.Left)} {binary.Op} {Print(binary.Right)})";
                case Unary unary: return $"{unary.Op}({Print(unary.Operand)})";
                case Logical logical: return Ordered(logical.IsAnd ? "&&" : "||", logical.Left, logical.Right);
                case Compare { Right: not Const } compare when Fold.Mirror(compare.Cond) is { } mirrored && mirrored < compare.Cond: return $"({Print(compare.Right)} {mirrored} {Print(compare.Left)})";
                case Compare { Cond: Cond.Eq or Cond.Ne } equal: return Ordered(equal.Cond.ToString(), equal.Left, equal.Right);
                case Compare compare: return $"({Print(compare.Left)} {compare.Cond} {Print(compare.Right)})";
                case Select select: return $"({Print(select.Condition)} ? {Print(select.True)} : {Print(select.False)})";
                case Ir.Convert convert: return $"{convert.Kind}{convert.Width}({Print(convert.Operand)})";
                case Extract field: return $"{Print(field.Operand)}[{field.Low}:{field.Width}]";
                case Insert part: return $"insert({Print(part.Base)}, {Print(part.Value)}, {part.Low})";
                case Not not: return $"Not({Print(not.Operand)})";
                case Load load: return $"[{Print(load.Address)}]:{load.Width}";
                default: return expression.ToString()!;
            }
        }
    }
}
