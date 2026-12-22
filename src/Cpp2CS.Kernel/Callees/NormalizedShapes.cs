using Cpp2CS.Contracts;
using Cpp2CS.Facts;
using Cpp2CS.Idioms;
using Cpp2CS.Ir;
using Cpp2CS.Machine.Flow;
using Cpp2CS.Machine.Lifting;

namespace Cpp2CS.Kernel.Callees;

/// <summary>
/// 函数归一之后的形状。同一份源码在不同翻译单元里编译出的副本，机器码在寄存器分配、保存寄存器的栈布局、各自的初始化守卫
/// 和是否转传 MethodInfo 上可以不同，归一之后这些差别都消去：块用序号代替地址，变量按出现的次序统一编号，
/// 不计被调用者保存寄存器的入栈与隐藏 MethodInfo 实参。其余的常量、偏移、类型、字段与调用目标都保留，形状相同的函数行为相同。
/// </summary>
internal sealed class NormalizedShapes(BaseFacts facts, FunctionLifter lifter, IdiomRewriter rewriter)
{
    private readonly Dictionary<ulong, string?> known = [];

    public string? Of(ulong entry)
    {
        if (known.TryGetValue(entry, out var shape)) return shape;
        var lifted = lifter.Lift(entry);
        if (lifted.Succeeded && rewriter.Run(lifted.Function) is { Errors.Count: 0 })
            shape = Render(lifted.Function, facts.Abi.Convention.Clobbered, Hidden(lifter));
        return known[entry] = shape;
    }

    private static Func<ulong, Storage?> Hidden(FunctionLifter lifter) => target => lifter.Calls is FactsCallModel calls ? calls.Signature(target)?.MethodInfo : null;

    internal static Call WithoutMethodInfo(FunctionLifter lifter, Call call) => WithoutMethodInfo(call, Hidden(lifter));

    internal static string Render(MachineFunction function, IReadOnlyList<Storage> clobbered, Func<ulong, Storage?> hidden)
    {
        var statements = function.Blocks.SelectMany(b => b.Statements).ToArray();
        var read = statements.SelectMany(ExprMap.Operands).SelectMany(ExprMap.Walk).OfType<Load>().Select(l => l.Address).OfType<FrameAddress>().Select(f => f.Offset).ToHashSet();
        // 恢复寄存器的读取已随返回清理掉：没有人读的保存不影响行为。
        bool Saved(Stmt statement) => statement is Store { Target: FrameAddress frame, Value: var value } && !read.Contains(frame.Offset)
            && (value is Extract { Operand: var whole } ? whole : value) is Use { Variable: { Version: 0, Storage: { Bank: Bank.Gpr or Bank.Vec } register } } && !clobbered.Contains(register);

        var names = new Dictionary<Variable, Variable>();
        Variable Name(Variable variable) => variable.Version <= 0 ? variable
            : names.TryGetValue(variable, out var name) ? name : names[variable] = new(Storage.Temp(names.Count) with { StackWidth = variable.Width }, 1);
        Expr Renamed(Expr e) => ExprMap.Map(e, x => x is Use use ? use with { Variable = Name(use.Variable) } : null);
        var index = function.Blocks.Select((b, i) => (b.Start, i)).ToDictionary(p => p.Start, p => p.i);
        string Block(ulong address) => index.TryGetValue(address, out var i) ? $"B{i}" : $"0x{address:x}";
        string Text(Stmt statement) => statement switch
        {
            Branch b => $"if {Renamed(b.Condition)} goto {Block(b.Target)} else {Block(b.Fallthrough)}",
            Jump j => $"goto {Block(j.Target)}",
            Phi p => $"{Name(p.Target)} = phi({string.Join(", ", p.Sources.Select(Name))})",
            Define d => Renamed(d.Value) is var value ? $"{Name(d.Target)}:{d.Target.Width} = {value}" : "",
            Call c => (ExprMap.MapOperands(WithoutMethodInfo(c, hidden), Renamed), c.Defines.Select(Name).ToArray()) is (Call call, var defines) ? $"{string.Join(", ", defines.Select(v => v.ToString()))} <- {call with { Defines = [] }}" : "",
            _ => ExprMap.MapOperands(statement, Renamed).ToString()!,
        };
        var text = new System.Text.StringBuilder();
        foreach (var block in function.Blocks)
        {
            text.Append('|');
            if (block.IsLandingPad) text.Append("landing:");
            if (block.Handler is { } handler) text.Append($"try {Block(handler.Start)}:");
            foreach (var statement in block.Statements) if (!Saved(statement)) text.Append(Text(statement)).Append(';');
        }
        return text.ToString();
    }

    /// <summary>直接调用去掉隐藏 MethodInfo 实参（按被调者签名的寄存器）：原函数转传自己的 MethodInfo，副本传 0。</summary>
    private static Call WithoutMethodInfo(Call call, Func<ulong, Storage?> hidden)
    {
        if (call is not { Op: null, Target: Const target } || hidden(target.Value) is not { } register) return call;
        var keep = Enumerable.Range(0, call.Sources.Length).Where(k => call.Sources[k] != register).ToArray();
        return call with { Arguments = keep.Select(k => call.Arguments[k]).ToArray(), Sources = keep.Select(k => call.Sources[k]).ToArray() };
    }
}
