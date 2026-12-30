using System.Reflection;
using Cpp2CS.Ir;
using Cpp2CS.Model;
using Cpp2CS.Recovery.Inlining;

namespace Cpp2CS.Tests;

/// <summary>访问不到的成员：源码里本来就是另一种写法，或者模板单独看时少了一点调用方才有的线索。每条配一个真的不同的反例。</summary>
internal static partial class InlineRulesChecks
{
    private static void Reach(Assertions check)
    {
        Reach_ExplicitImplementation(check);
        Reach_RaisedByTheRuntime(check);
        Reach_FirstElement(check);
    }

    /// <summary>using (scope) 的 Dispose 是显式实现的，私有：源码写的是受约束的接口调用，去虚化成了直接调用。</summary>
    private static void Reach_ExplicitImplementation(Assertions check)
    {
        foreach (var (name, hidden, implements) in new[] { ("显式实现的接口方法写成受约束调用", false, true), ("接口也引用不到时照旧", true, true), ("私有方法没有实现接口时照旧", false, false) })
        {
            var f = new Lab();
            var contract = f.E.AddType(f.E.Core, "Core", "ICloseable", (hidden ? TypeAttributes.NotPublic : TypeAttributes.Public) | TypeAttributes.Interface | TypeAttributes.Abstract);
            var declared = f.E.AddSlotted(contract, "Close", MethodAttributes.Public | MethodAttributes.Virtual | MethodAttributes.Abstract, 0, f.E.Void);
            var (scope, _) = f.Struct("Scope", ("id", f.E.Int32));
            var close = f.E.AddSlotted(scope, "Core.ICloseable.Close", MethodAttributes.Private | MethodAttributes.Virtual | MethodAttributes.Final, 2, f.E.Void);
            scope.VTable = [null, null, Env.Ref(close)];
            scope.InterfaceOffsets = [(Env.Ref(contract), implements ? 2 : 1)];
            var (caller, held) = (f.Caller(f.E.Void), f.Local(1, Env.Ref(scope)));
            var result = f.Fold(caller, f.One(caller, f.Call(0x10, f.Method(f.Pool, "Open", Env.Ref(scope)), held, null), f.Secret(0x11, close, null, new AddressValue(held)), new ManagedReturn(0x12, null)),
                (f.Look, f.One(f.Look, new ManagedReturn(1, null))));
            var written = result.Body.Blocks.SelectMany(b => b.Statements).OfType<ManagedCall>().Last().Invocation;
            check.Equal(implements && !hidden, written is { Virtual: true, Constraint: DefinitionRef { Definition: var owner } } && owner == scope && written.Method.Method == declared, $"可达：{name}");
        }
    }

    /// <summary>
    /// Buffer.At(i) { Look(); return i &lt; count ? data : throw }，抛出写在公开的 Fail() 里：throw new IndexOutOfRangeException()。内联的一份换成了内建，直接由运行时抛出同一种异常。
    /// 抛的是别的异常、Fail 在抛出之前还做了别的事时不是同一段。
    /// </summary>
    private static void Reach_RaisedByTheRuntime(Assertions check)
    {
        foreach (var (name, other, busy) in new[] { ("抛出异常的方法与运行时抛出同一种异常", false, false), ("抛的是另一种异常", true, false), ("抛出之前还调用过别的方法", false, true) })
        {
            var f = new Lab();
            var exception = Env.Ref(f.E.AddType(f.E.Core, "System", "Exception", TypeAttributes.Public | TypeAttributes.Class));
            MethodDef Raise(string type) => f.E.AddMethod(f.E.AddType(f.E.Core, "System", type, TypeAttributes.Public | TypeAttributes.Class, exception), ".ctor", Constructor, f.E.Void);
            var (range, state) = (Raise("IndexOutOfRangeException"), Raise("InvalidOperationException"));
            var buffer = f.Class("Buffer");
            var (count, data) = (f.E.AddField(buffer, "count", FieldAttributes.Private, f.E.Int32), f.E.AddField(buffer, "data", FieldAttributes.Private, f.Object));
            var type = Env.Ref(buffer);
            var fail = f.Method(f.Pool, "Fail", f.E.Void);
            var at = f.Instance(buffer, "At", f.Object, ("i", f.E.Int32));
            var self = new ArgumentValue(-1, type, 64);
            var (n, d, made) = (f.Local(1, f.E.Int32), f.Local(2, f.Object), f.Local(3, exception));
            var template = f.Blocks(at, (1, [f.Call(0, f.Look, null, null), f.Let(1, n, f.Field(self, count)), new ManagedBranch(2, f.Equal(f.Arg(0, f.E.Int32), n, Cond.Ult), Lab.To(5), Lab.To(3))]),
                (3, [f.Call(3, fail, null, null), new ManagedThrow(4, f.Null(f.Object))]), (5, [f.Let(5, d, f.Field(self, data)), new ManagedReturn(6, d)]));
            var thrower = f.One(fail, [.. busy ? [f.Call(0, f.Look, null, null)] : Array.Empty<ManagedStatement>(), f.Let(1, made, new NewObjectValue(Env.Ref(other ? state : range), [])), new ManagedThrow(2, made)]);
            var caller = f.Caller(f.Object, ("b", type), ("i", f.E.Int32));
            var (length, item) = (f.Local(4, f.E.Int32), f.Local(5, f.Object));
            var result = f.Fold(caller, f.One(caller, f.NotNull(0xe, f.Arg(0, type)), f.Call(0xf, f.Look, null, null), f.Let(0x10, length, f.Field(f.Arg(0, type), count, 0x10)), new ManagedCheck(0x11, f.Equal(f.Arg(1, f.E.Int32), length, Cond.Uge), Env.Ref(range)),
                f.Let(0x12, item, f.Field(f.Arg(0, type), data, 0x12)), new ManagedReturn(0x13, item)), (at, template), (fail, thrower));
            check.Equal(!other && !busy, Lab.Found(result, at) is not null, $"可达：{name}");
        }
    }

    /// <summary>元素地址 = 起点 + 下标 × 元素大小，元素大小是 sizeof(T)：调用方取第一个元素时没有下标那一项，取第二个时只剩元素大小。</summary>
    private static void Reach_FirstElement(Assertions check)
    {
        var f = new Lab();
        var terms = new TermTable(f.E.Types);
        var (start, index, held, size) = (terms.Atom(AtomKind.Formal, 0, 64), terms.Atom(AtomKind.Formal, 1, 32), terms.Atom(AtomKind.Argument, 0, 64), terms.Atom(AtomKind.Token, "size", 64));
        var pattern = terms.Binary(BinOp.Add, start, terms.Binary(BinOp.Mul, terms.Convert(ConvKind.SignExtend, index, 64), size, 64), 64);
        string Solved(Term target)
        {
            var solver = new Solver(terms, f.E.Types);
            return solver.Unify(pattern, target) ? $"{(ReferenceEquals(solver.Apply(start), held) ? "起点" : "?")}[{(solver.Apply(index) is { IsConstant: true } at ? at.Bits.ToString() : "?")}]" : "";
        }
        check.Equal("起点[0]", Solved(held), "可达：第一个元素的地址就是起点");
        check.Equal("起点[1]", Solved(terms.Binary(BinOp.Add, held, size, 64)), "可达：第二个元素差一个元素大小");
        check.Equal("起点[3]", Solved(terms.Binary(BinOp.Add, held, terms.Binary(BinOp.Mul, size, terms.Constant(3, 64), 64), 64)), "可达：下标是常量倍数");
        var masked = terms.Binary(BinOp.And, start, size, 64);
        check.True(!new Solver(terms, f.E.Types).Unify(masked, size), "可达：按位与没有剩下的项时不取零");

        // 下标检查 i < count 在 i 是常量时写成 count 与常量的比较，归一之后看不出原来的 i。
        var (count, given) = (terms.Convert(ConvKind.ZeroExtend, terms.Atom(AtomKind.Formal, 2, 16), 32), terms.Convert(ConvKind.ZeroExtend, terms.Atom(AtomKind.Argument, 1, 16), 32));
        ulong? Index(Term target)
        {
            var solver = new Solver(terms, f.E.Types);
            return solver.Unify(terms.Compare(Cond.Ult, index, count), target) && solver.Apply(index) is { IsConstant: true } at ? at.Bits : null;
        }
        check.Equal(0UL, Index(terms.Compare(Cond.Ne, given, terms.Constant(0, 32))), "可达：第一个元素的下标检查写成长度非零");
        check.Equal(3UL, Index(terms.Compare(Cond.Uge, given, terms.Constant(4, 32))), "可达：下标是 3 时写成长度至少是 4");
        check.Equal(null, Index(terms.Compare(Cond.Eq, given, terms.Constant(4, 32))), "可达：长度等于某个数不是下标检查");
    }
}
