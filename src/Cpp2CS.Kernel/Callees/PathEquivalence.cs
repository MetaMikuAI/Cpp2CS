using Cpp2CS.Ir;
using Cpp2CS.Machine.Flow;

namespace Cpp2CS.Kernel.Callees;

/// <summary>
/// 两个函数是否逐路径做同样的事：从入口起同步执行，依次遇到的调用、写入、分支条件与返回值都相同。
/// 值展开到入口值、调用结果和读取为止，不看寄存器、块的划分与排列，因此编译器复制尾部、改名寄存器不影响结论。
/// 只作肯定的结论：对不上、执行不了或超出步数都算不同；循环不收敛，由步数截止。
/// </summary>
internal sealed class PathEquivalence
{
    private const int MaxSteps = 4096;
    private const int MaxTerms = 1024;

    private readonly Func<Call, Call?> passed;
    private readonly Func<Call, Storage, int> returned;
    private readonly (long Start, long End)? home;
    private int steps;

    private PathEquivalence(Func<Call, Call?> passed, Func<Call, Storage, int> returned, (long Start, long End)? home) =>
        (this.passed, this.returned, this.home) = (passed, returned, home);

    /// <summary>
    /// passed 只留下调用真正传给被调方的实参内容，不能确定时为 null；returned 给出结果寄存器里有定义的低位数；saved 判定不影响行为的寄存器保存；
    /// home 是入口 SP 上方归本函数私有的区间。
    /// </summary>
    public static bool Same(MachineFunction left, MachineFunction right, Func<Call, Call?> passed, Func<Call, Storage, int> returned,
        Func<MachineFunction, Func<Stmt, bool>> saved, (long Start, long End)? home)
    {
        if (left.Problems.Count + right.Problems.Count > 0) return false;
        var comparison = new PathEquivalence(passed, returned, home);
        return comparison.Run(new(comparison, left, saved(left)), new(comparison, right, saved(right)), 0, null);
    }

    /// <summary>帧里归本函数私有的位置；其余是经栈传入的实参，位置由调用约定给定。</summary>
    private bool Private(long offset) => offset < 0 || home is var (start, end) && offset >= start && offset < end;

    /// <summary>effects 是两边已经同步执行的调用与写入数；shift 是右边的私有帧地址换算到左边要加的数，一条路径上只有一个。</summary>
    private bool Run(Cursor left, Cursor right, int effects, long? shift)
    {
        while (left.Advance(effects) && right.Advance(effects))
            switch (left.Statement, right.Statement)
            {
                case (Branch a, Branch b):
                    {
                        var (first, second) = (left.Value(a.Condition, effects), right.Value(b.Condition, effects));
                        var flipped = !Equal(first, second, ref shift);
                        if (flipped && !Equal(first, Fold.Not(second), ref shift)) return false;
                        return Run(left.Fork(0), right.Fork(flipped ? 1 : 0), effects, shift) && Run(left.Fork(1), right.Fork(flipped ? 0 : 1), effects, shift);
                    }
                case (Return a, Return b):
                    return Equal([.. a.Pieces.Select(p => left.Value(p.Value, effects))], [.. b.Pieces.Select(p => right.Value(p.Value, effects))], ref shift);
                case (Store a, Store b):
                    if (!Equal([left.Value(a.Target, effects), left.Value(a.Value, effects)], [right.Value(b.Target, effects), right.Value(b.Value, effects)], ref shift)) return false;
                    effects++;
                    break;
                case (Call x, Call y):
                    {
                        // 先求值再去掉不带信息的实参：寄存器里是什么要到这条路径上才知道。
                        if (passed(left.Values(x, effects)) is not { } a || passed(right.Values(y, effects)) is not { } b
                            || Bare(a) != Bare(b) || !a.Sources.SequenceEqual(b.Sources) || !a.Results.SequenceEqual(b.Results)
                            || !Equal(Operands(a), Operands(b), ref shift)) return false;
                        effects++;
                        if (a.DoesNotReturn || a.Kind is CallKind.Tail or CallKind.TailIndirect) return true;
                        left.Define(a, effects);
                        right.Define(b, effects);
                        break;
                    }
                default:
                    return false;
            }
        return false;
    }

    private static Expr[] Operands(Call call) => [call.Target, .. call.DelegateReceiver is { } receiver ? [receiver] : Array.Empty<Expr>(), .. call.Arguments];

    private static readonly CallSite Anywhere = new();

    /// <summary>调用里不经表达式表示的部分：种类、运行时操作、已解析的方法等，按记录整体比较。</summary>
    private static Call Bare(Call call) => call with
    {
        Address = 0, Site = Anywhere, NativeExceptionSite = null, StackPointer = null,
        Target = Expr.C(0, 64), DelegateReceiver = call.DelegateReceiver is null ? null : Expr.C(0, 64), Arguments = [], Sources = [], Residual = [], Results = [], Defines = [], SameObject = CastEquality.None,
    };

    private bool Equal(Expr[] left, Expr[] right, ref long? shift)
    {
        if (left.Length != right.Length) return false;
        for (var i = 0; i < left.Length; i++) if (!Equal(left[i], right[i], ref shift)) return false;
        return true;
    }

    private bool Equal(Expr left, Expr right, ref long? shift)
    {
        // 被破坏的寄存器、放弃展开的值没有内容可比。
        if (ExprMap.Walk(left).Concat(ExprMap.Walk(right)).Any(e => e is Unknown)) return false;
        long? First(Expr e) => ExprMap.Walk(e).OfType<FrameAddress>().Where(f => Private(f.Offset)).Select(f => (long?)f.Offset).FirstOrDefault();
        // 两个函数的帧大小不同，同一个局部的偏移差一个常数。局部之间的相对位置要一致，否则一次写入盖住的内容不同。
        var moved = shift ?? First(left) - First(right);
        if (left != ExprMap.Map(right, e => e is FrameAddress frame && Private(frame.Offset)
            ? moved is { } delta && Private(frame.Offset + delta) ? new FrameAddress(frame.Offset + delta) : new Unknown("帧外", 64) : null)) return false;
        shift = moved;
        return true;
    }

    /// <summary>一个函数在一条路径上的执行位置与已求出的值。</summary>
    private sealed class Cursor
    {
        private readonly PathEquivalence owner;
        private readonly Func<Stmt, bool> saved;
        private readonly Dictionary<Variable, Expr> values;
        private Block block;
        private int index;

        public Stmt? Statement { get; private set; }

        public Cursor(PathEquivalence owner, MachineFunction function, Func<Stmt, bool> saved)
        {
            (this.owner, this.saved, values, block) = (owner, saved, [], function.EntryBlock);
        }

        private Cursor(Cursor other) => (owner, saved, values, block, index) = (other.owner, other.saved, new(other.values), other.block, other.index);

        public Cursor Fork(int successor)
        {
            var fork = new Cursor(this);
            fork.Enter(successor);
            return fork;
        }

        /// <summary>执行到下一处可观察的语句。没有这样的语句、遇到不认识的语句或异常区时为 false。</summary>
        public bool Advance(int effects)
        {
            while (++owner.steps <= MaxSteps)
            {
                if (block.Handler is not null) return false;
                Statement = index < block.Statements.Count ? block.Statements[index++] : null;
                switch (Statement)
                {
                    // 有的前端把内存栅栏提升成带这个文字的空语句。栅栏是行为，和专门的栅栏语句一样不比较。
                    case Nop { Text: not "barrier" } or Phi:
                    case Store store when saved(store):
                        break;
                    case Define define:
                        values[define.Target] = Value(define.Value, effects);
                        break;
                    // 函数自己写进帧里、又没有提升成变量的内容可能是经栈传递的实参，位置有含义，不比较。
                    case Store { Target: var target }:
                        return Value(target, effects) is not FrameAddress frame || !owner.Private(frame.Offset);
                    case Branch branch:
                        if (Value(branch.Condition, effects) is not Const known) return true;
                        Enter(known.Value != 0 ? 0 : 1);
                        break;
                    case Call or Return:
                        return true;
                    case null or Jump:
                        if (block.Successors.Count != 1) return false;
                        Enter(0);
                        break;
                    default:
                        return false;
                }
            }
            return false;
        }

        private void Enter(int successor)
        {
            var next = block.Successors[successor];
            var from = MachineFunction.PredecessorIndex(block, successor);
            var merged = next.Statements.OfType<Phi>().Select(p => (p.Target, Value: Read(new(p.Sources[from], p.Target.Width)))).ToArray();
            foreach (var (target, value) in merged) values[target] = value;
            (block, index) = (next, 0);
        }

        /// <summary>调用的结果以它在路径上的次序命名，两边同步，名字相同。没有定义的高位两边不一定相同，不给名字。</summary>
        public void Define(Call call, int effects)
        {
            foreach (var target in call.Defines)
                if (target is not null)
                    values[target] = Fold.Insert(new Unknown("高位未定义", target.Width, UnknownKind.Undefined), new Use(new(target.Storage, effects), Math.Min(target.Width, owner.returned(call, target.Storage))), 0);
        }

        /// <summary>目标与实参求出值之后的调用。</summary>
        public Call Values(Call call, int effects) => call with
        {
            Target = Value(call.Target, effects), DelegateReceiver = call.DelegateReceiver is { } receiver ? Value(receiver, effects) : null,
            Arguments = [.. call.Arguments.Select(a => Value(a, effects))],
        };

        private Expr Read(Use use) => use.Variable.Version == 0 ? use
            : values.TryGetValue(use.Variable, out var value) ? Fold.Convert(ConvKind.Truncate, value, use.Width) : new Unknown("未定义", use.Width, UnknownKind.Undefined);

        /// <summary>展开后的值。读取按此前的调用与写入数命名：期间没有别的写入，同一地址读出的内容相同。</summary>
        public Expr Value(Expr expr, int effects)
        {
            var value = Fold.Simplify(ExprMap.Map(expr, e => e switch
            {
                Use use => Read(use),
                Load load => new Intrinsic("load", [Value(load.Address, effects), Expr.C((ulong)effects, 64)], load.Width),
                _ => null,
            }));
            return ExprMap.Walk(value).Skip(MaxTerms).Any() ? new Unknown("过大", value.Width) : value;
        }
    }
}
