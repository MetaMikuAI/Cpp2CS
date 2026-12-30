using System.Collections.Concurrent;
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
/// 不计没有人读的寄存器保存，以及不带信息的隐藏 MethodInfo 实参。其余的常量、偏移、类型、字段、调用目标、泛型实例与返回值都保留。
/// 返回值写在哪些寄存器里由签名给出，机器码本身看不出来，因此按给定的返回位置求形状：漏掉它时，只差返回值的两个方法（如相等与不等）会同形。
/// </summary>
/// <remarks>可以几个线程一起用：提升器与改写器每个线程一套，求得的形状共用。</remarks>
internal sealed class NormalizedShapes(BaseFacts facts)
{
    private readonly ThreadLocal<(FunctionLifter Lifter, IdiomRewriter Rewriter)> workers = new(() => (new(facts), Rewriter(facts)));
    private FunctionLifter Lifter => workers.Value.Lifter;

    /// <summary>求形状用的改写器：副本的入口没有登记签名，两边都不做要靠签名的改写。</summary>
    internal static IdiomRewriter Rewriter(BaseFacts facts) => new(facts) { WithoutSignatures = true };

    private readonly ConcurrentDictionary<(ulong Entry, string Returned), string?> known = [];
    private readonly ConcurrentDictionary<(ulong Entry, string Expanded, string Returned), MachineFunction?> expansions = [];

    public string? Of(ulong entry, IReadOnlyList<(Storage Register, int Width, int Offset)> returned)
    {
        var key = (entry, string.Join(',', returned));
        if (known.TryGetValue(key, out var shape)) return shape;
        if (Normalized(entry, returned) is { } function) shape = Render(function, Arguments(), Hidden(Lifter));
        return known[key] = shape;
    }

    /// <summary>把各自列出的被调函数换成副本展开之后，两个函数逐路径做同样的事。有异常区的函数还有不在正常路径上的行为，不比较。</summary>
    public bool SamePaths((ulong Entry, SortedSet<ulong> Callees) left, (ulong Entry, SortedSet<ulong> Callees) right, IReadOnlyList<(Storage Register, int Width, int Offset)> returned) =>
        !Protected(left.Entry) && !Protected(right.Entry) && Expanded(left.Entry, left.Callees, returned) is { } a && Expanded(right.Entry, right.Callees, returned) is { } b
        && PathEquivalence.Same(a, b, Passed, (call, register) => FloatWidths(call, results: true).GetValueOrDefault(register, register.Width), f => Saved(f, Arguments()),
            facts.Abi.Convention.PrivateHomeRange(facts.Abi.Convention.StackPointer.Width / 8));

    private MachineFunction? Expanded(ulong entry, SortedSet<ulong> callees, IReadOnlyList<(Storage Register, int Width, int Offset)> returned)
    {
        var key = (entry, string.Join(',', callees), string.Join(',', returned));
        return expansions.TryGetValue(key, out var function) ? function : expansions[key] = Normalized(entry, returned, callees.Contains);
    }

    private bool Protected(ulong entry) => facts.Exceptions.HasExceptions(facts.Code.At(entry)!);

    /// <summary>
    /// 调用真正传给被调方的实参：去掉不带信息的 MethodInfo，标量浮点只留有定义的低位。被调方可能从栈上取实参时为 null，那部分内容不在调用里。
    /// 运行时函数里实参超出寄存器的只有约束调用，它只出现在完全共享的泛型代码里，那里的副本本来就不认。
    /// </summary>
    internal Call? Passed(Call call)
    {
        if (call.Target is not Const target)
        {
            // 接口调用和泛型虚调用的目标运行时才知道，叫的是哪个声明却写明了，实参按它的签名取，别的寄存器里是残值。
            if (Dispatched(call) is not { } declared || facts.Abi.Machine(declared, out _) is not { StackSize: 0 } signature) return null;
            var inputs = signature.Inputs.Select(p => p.Piece.Register).ToHashSet();
            var kept = Enumerable.Range(0, call.Sources.Length).Where(i => inputs.Contains(call.Sources[i])).ToArray();
            return call.Arguments.Length != call.Sources.Length ? null : call with { Arguments = [.. kept.Select(i => call.Arguments[i])], Sources = [.. kept.Select(i => call.Sources[i])] };
        }
        if (Callees(target.Value) is { Length: > 0 } methods ? methods.Any(m => m is null || facts.Abi.Machine(m, out _) is not { StackSize: 0 })
            : call.Op is null && (Lifter.Calls as FactsCallModel)?.Signature(target.Value) is null) return null;
        var widths = FloatWidths(call, results: false);
        var first = call.Arguments.Length - call.Sources.Length;
        return WithoutMethodInfo(call with
        {
            Arguments = [.. call.Arguments.Select((a, i) => i >= first && widths.TryGetValue(call.Sources[i - first], out var width) ? Fold.Convert(ConvKind.Truncate, a, width) : a)],
        }, Hidden(Lifter), implied: true);
    }

    private static MethodRef? Dispatched(Call call) => call.Op switch
    {
        { Kind: OpKind.CallGenericVirtual, Operand: MethodRef method } => method,
        { Kind: OpKind.CallInterface, Operand: ValueTuple<object?, int> { Item1: DefinitionRef type } slot } => Recovery.Calls.DispatchResolution.Slot(type, slot.Item2, interfaceOnly: true),
        _ => null,
    };

    /// <summary>目标地址上的托管方法，或以它为原生实现的内部调用；不是方法的登记入口为 null。</summary>
    private MethodRef?[] Callees(ulong target) =>
        [.. facts.EntriesAt(target).Select(e => e.Method), .. facts.InternalCallImplementationsAt(target).Select(m => new MethodRef(m, [], []))];

    /// <summary>
    /// 被调方签名里标量浮点实参或返回值的位宽。调用约定只规定向量寄存器的这些低位，更高的位由调用方随意留着旧值或清零，被调方不看。
    /// 同一地址有几个方法时取最宽的；不在其中的寄存器整个都算。先由 <see cref="Passed"/> 确认这些方法的签名都能求出。
    /// </summary>
    private Dictionary<Storage, int> FloatWidths(Call call, bool results)
    {
        var widths = new Dictionary<Storage, int>();
        foreach (var method in call is { Op: null, Target: Const target } ? Callees(target.Value) : Dispatched(call) is { } declared ? [declared] : [])
        {
            var signature = facts.Abi.Classify(method!, out _)!;
            foreach (var piece in (results ? signature.Return is { } value ? [value] : [] : signature.Arguments).SelectMany(v => v.Pieces))
                if (piece.Register.Bank == Bank.Vec) widths[piece.Register] = Math.Max(piece.Width, widths.GetValueOrDefault(piece.Register));
        }
        return widths;
    }

    private MachineFunction? Normalized(ulong entry, IReadOnlyList<(Storage Register, int Width, int Offset)> returned, Func<ulong, bool>? expanded = null)
    {
        var lifted = Lifter.Lift(entry, null, [.. returned.Select(r => new ReturnPiece(r.Offset, new Read(r.Register, r.Width)))], simplify: true, Lifter.PromoteFrameSlots, expanded: expanded);
        return lifted.Succeeded && workers.Value.Rewriter.Run(lifted.Function) is { Errors.Count: 0 } ? lifted.Function : null;
    }

    private Storage[] Arguments()
    {
        var convention = facts.Abi.Convention;
        return [.. convention.IntegerArguments, .. convention.FloatArguments, .. convention.IndirectResult is { } buffer ? [buffer] : Array.Empty<Storage>()];
    }

    private static Func<ulong, Storage?> Hidden(FunctionLifter lifter) => target => lifter.Calls is FactsCallModel calls ? calls.Signature(target)?.MethodInfo : null;

    internal static Call WithoutMethodInfo(FunctionLifter lifter, Call call) => WithoutMethodInfo(call, Hidden(lifter));

    internal static string Render(MachineFunction function, IReadOnlyList<Storage> arguments, Func<ulong, Storage?> hidden)
    {
        var saved = Saved(function, arguments);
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
            Call c => (ExprMap.MapOperands(WithoutMethodInfo(c, hidden, implied: true), Renamed), c.Defines.Select(Name).ToArray()) is (Call call, var defines) ? $"{string.Join(", ", defines.Select(v => v.ToString()))} <- {call with { Defines = [] }}" : "",
            _ => ExprMap.MapOperands(statement, Renamed).ToString()!,
        };
        var text = new System.Text.StringBuilder();
        foreach (var block in function.Blocks)
        {
            text.Append('|');
            if (block.IsLandingPad) text.Append("landing:");
            if (block.Handler is { } handler) text.Append($"try {Block(handler.Start)}:");
            foreach (var statement in block.Statements) if (!saved(statement)) text.Append(Text(statement)).Append(';');
        }
        return text.ToString();
    }

    /// <summary>
    /// 不影响行为的寄存器保存：恢复寄存器的读取已随返回清理掉，没有人读，返回地址的保存也一样。实参的保存不算，它的槽可能还有别的读者。
    /// </summary>
    internal static Func<Stmt, bool> Saved(MachineFunction function, IReadOnlyList<Storage> arguments)
    {
        var read = function.Blocks.SelectMany(b => b.Statements).SelectMany(ExprMap.Operands).SelectMany(ExprMap.Walk).OfType<Load>()
            .Where(l => l.Address is FrameAddress).Select(l => (Start: ((FrameAddress)l.Address).Offset, End: ((FrameAddress)l.Address).Offset + l.Width / 8)).ToArray();
        return statement => statement is Store { Target: FrameAddress frame, Value: var value } && !read.Any(r => r.Start < frame.Offset + value.Width / 8 && frame.Offset < r.End)
            && (value is Extract { Operand: var whole } ? whole : value) is Use { Variable: { Version: 0, Storage: { Bank: Bank.Gpr or Bank.Vec } register } } && !arguments.Contains(register);
    }

    /// <summary>
    /// 直接调用去掉隐藏 MethodInfo 实参（按被调者签名的寄存器）：原函数转传自己的 MethodInfo，副本传 0。
    /// implied 时只去掉这类不带信息的值：共享泛型的目标地址相同，实例只由 MethodInfo 区分，必须留下。
    /// </summary>
    private static Call WithoutMethodInfo(Call call, Func<ulong, Storage?> hidden, bool implied = false)
    {
        if (call is not { Op: null, Target: Const target } || hidden(target.Value) is not { } register) return call;
        static bool Implied(Expr value) => value is Const { Value: 0 } or Unknown or Use { Variable.Version: <= 0 }
            or Symbol { Kind: SymbolKind.Method, Value: MethodRef { TypeArguments.Count: 0, MethodArguments.Count: 0 } };
        var keep = Enumerable.Range(0, call.Sources.Length).Where(k => call.Sources[k] != register || implied && !Implied(call.Arguments[k])).ToArray();
        return call with { Arguments = keep.Select(k => call.Arguments[k]).ToArray(), Sources = keep.Select(k => call.Sources[k]).ToArray() };
    }
}
