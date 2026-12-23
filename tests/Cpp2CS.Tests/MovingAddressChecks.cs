using System.Reflection;
using Cpp2CS.Facts;
using Cpp2CS.Ir;
using Cpp2CS.Machine.Flow;
using Cpp2CS.Recovery.Typing;
using Cpp2CS.Recovery.Values;
using Found = (Cpp2CS.Recovery.Typing.Location? Place, Cpp2CS.Recovery.Values.Sym[] Heads, Cpp2CS.Recovery.Values.SymTable Syms, Cpp2CS.Recovery.Values.Sym? Distance);

namespace Cpp2CS.Tests;

/// <summary>循环里移动的指针和已经乘好步长的偏移：认出是哪个数组的第几个元素，并认回做越界检查的那个计数器。</summary>
internal static class MovingAddressChecks
{
    private const int Data = 0x20;

    private static Expr Argument(int index, int width = 64) => new Use(new Variable(Storage.Gpr(index), 0), width);
    private static Expr Plus(Expr a, Expr b) => new Binary(BinOp.Add, a, b, a.Width);
    private static Expr Plus(Expr a, long b) => Plus(a, Expr.C(unchecked((ulong)b) & Expr.Mask(a.Width), a.Width));
    private static Expr Minus(Expr a, Expr b) => new Binary(BinOp.Sub, a, b, 64);
    private static Expr Times(Expr a, ulong b) => new Binary(BinOp.Mul, a, Expr.C(b, 64), 64);
    private static Expr Wide(Expr narrow) => new Ir.Convert(ConvKind.SignExtend, narrow, 64);

    /// <summary>循环变量：初值、条件成立的那条路径上的新值（没有就不变）、每圈末尾的新值。</summary>
    private sealed record Walker(int Width, Expr Seed, Func<Expr[], Expr>? Taken, Func<Expr[], Expr>? Step);

    internal static void Run(Assertions check)
    {
        var f = new FoldedCallChecks.Fixture();
        var host = f.AddType("Tests.dll", "Host", TypeAttributes.Public);
        ArrayRef Vector(TypeRef element) => new(element, 1) { IsVector = true };
        var pair = f.AddType("Tests.dll", "Pair", TypeAttributes.Public, valueType: true);
        pair.Size = 16;
        pair.Fields = [.. Enumerable.Range(0, 2).Select(i => new FieldDef { Index = i, Owner = pair, Name = $"F{i}", Type = f.Int64, Attributes = FieldAttributes.Public, Offset = i * 8 })];
        // 形参：long[] a、long[] b、int[] narrow、ref long place、int n、Pair[] pairs、string text、long x。
        var caller = f.AddMethod(host, "Caller", MethodAttributes.Public | MethodAttributes.Static, f.Void, 0x06000900,
            f.Param("a", Vector(f.Int64)), f.Param("b", Vector(f.Int64)), f.Param("narrow", Vector(f.Int32)), f.Param("place", new ByRefRef(f.Int64)),
            f.Param("n", f.Int32), f.Param("pairs", Vector(new DefinitionRef(pair, []))), f.Param("x", f.Int64));
        var (a, b, narrow, place, n, pairs, x) = (Argument(0), Argument(1), Argument(2), Argument(3), Argument(4, 32), Argument(5), Argument(6));

        // 入口 -> 循环头（合流）-> 条件块 -> 汇合块（合流，每圈末尾加步长）-> 回到循环头或离开；访问写在循环头里。
        // 返回访问的位置，以及各循环变量在循环头的值；Distance 是把这个式子当作两个地址之差时的写法。
        Found At(Func<Expr[], Expr> address, int width, params Walker[] walkers)
        {
            var (entry, head, taken, join, exit) = (new Block(0) { End = 0x10 }, new Block(0x10) { End = 0x30 }, new Block(0x30) { End = 0x40 }, new Block(0x40) { End = 0x60 }, new Block(0x60) { End = 0x70 });
            Variable V(int k, int version) => new(Storage.Temp(10 + k) with { StackWidth = walkers[k].Width }, version);
            Expr[] Uses(int version) => [.. walkers.Select((w, k) => (Expr)new Use(V(k, version), w.Width))];
            for (var k = 0; k < walkers.Length; k++)
            {
                var w = walkers[k];
                entry.Statements.Add(new Define(0, V(k, 1), w.Seed));
                head.Statements.Add(new Phi(0x10, V(k, 2), [V(k, 1), V(k, 5)]));
                if (w.Taken is not null) taken.Statements.Add(new Define(0x30, V(k, 3), w.Taken(Uses(2))));
                join.Statements.Add(new Phi(0x40, V(k, 4), [V(k, 2), w.Taken is null ? V(k, 2) : V(k, 3)]));
            }
            for (var k = 0; k < walkers.Length; k++)
                join.Statements.Add(new Define(0x44, V(k, 5), walkers[k].Step?.Invoke(Uses(4)) ?? new Use(V(k, 4), walkers[k].Width)));
            entry.Statements.Add(new Jump(0x8, 0x10));
            var access = new Store(0x18, address(Uses(2)), Expr.C(0, width));
            head.Statements.Add(access);
            head.Statements.Add(new Branch(0x20, new Compare(Cond.Eq, n, Expr.C(0, 32)), 0x40, 0x30));
            taken.Statements.Add(new Jump(0x38, 0x40));
            join.Statements.Add(new Branch(0x50, new Compare(Cond.Ne, n, Expr.C(3, 32)), 0x10, 0x60));
            exit.Statements.Add(new Return(0x60));
            MachineFunction.AddEdge(entry, head);
            MachineFunction.AddEdge(head, join);
            MachineFunction.AddEdge(head, taken);
            MachineFunction.AddEdge(taken, join);
            MachineFunction.AddEdge(join, head);
            MachineFunction.AddEdge(join, exit);
            var (values, oracle, _, _) = LocationChecks.Analyze(f, caller, [entry, head, taken, join, exit]);
            return (oracle.Locate(values.Operands(access)[0], width), [.. Enumerable.Range(0, walkers.Length).Select(k => values.Of(V(k, 2)))], values.Syms, oracle.Distance(values.Operands(access)[0]));
        }
        // 下标就是第 k 个循环变量（加常数 shift）。
        bool Indexed(Found found, int k, Expr root, long shift = 0)
        {
            if (found.Place is not { Kind: LocationKind.Element or LocationKind.Reference, Index: { } index, Base: ArgSym from } || from.Index != ((Use)root).Variable.Storage.Index) return false;
            var wide = found.Syms.Convert(ConvKind.SignExtend, found.Heads[k], 64);
            return ReferenceEquals(found.Syms.Convert(ConvKind.SignExtend, TypeOracle.ArrayIndex(found.Syms, index), 64), shift == 0 ? wide : found.Syms.Binary(BinOp.Add, wide, found.Syms.Const(unchecked((ulong)shift), 64), 64));
        }
        // 别的计数器在，但没有认成它。
        bool Separate(Found found) => found.Place is { Index: { } index } && !found.Heads.Any(h => ReferenceEquals(h, TypeOracle.ArrayIndex(found.Syms, index)));

        // “目前最优项”：第 0 个是已经乘好的偏移，第 1 个是它的下标，第 2、3 个是同一个循环变量的 64 位与 32 位两份。
        Walker[] Best(Func<Expr, Expr> offset, Func<Expr, Expr> index) =>
        [
            new(64, Expr.C(0, 64), v => offset(v[2]), null), new(32, Expr.C(0, 32), v => index(v[3]), null),
            new(64, Expr.C(1, 64), null, v => Plus(v[2], 1)), new(32, Expr.C(1, 32), null, v => Plus(v[3], 1)),
        ];
        Expr Offset(Expr[] v) => Plus(Plus(v[0], a), Data);
        check.True(Indexed(At(Offset, 64, Best(i => Times(i, 8), i => i)), 1, a), "只在条件成立时才更新的偏移：下标就是同时更新的那个计数器");
        check.True(Indexed(At(v => Plus(Plus(v[0], pairs), Data + 8), 64, Best(i => Times(i, 16), i => i)), 1, pairs), "元素是 16 字节的结构体，访问第二个字段时也一样");
        Walker[] Units(long step, long first = 0) => [new(64, Expr.C((ulong)first, 64), null, v => Plus(v[0], step)), new(32, Expr.C(0, 32), null, v => Plus(v[1], 1))];
        check.True(Indexed(At(v => Plus(Plus(Times(v[0], 8), pairs), Data + 8), 64, Units(2)), 1, pairs), "偏移写成 8 乘以每次加 2 的计数器，元素 16 字节");
        check.True(Indexed(At(v => Plus(Plus(Times(v[0], 8), pairs), Data - 8), 64, Units(2, 2)), 1, pairs), "计数器的初值里带着元素内偏移");
        check.True(At(v => Plus(Plus(Times(v[0], 8), pairs), Data + 8), 64, Units(3)).Place is null, "反例：合起来除不尽元素大小");
        check.True(At(v => Plus(Plus(Times(v[0], 6), pairs), Data + 8), 64, Units(2)).Place is null, "反例：单位本身除不尽元素大小");
        check.True(Separate(At(Offset, 64, Best(i => Times(i, 8), i => Plus(i, 1)))), "反例：另一个计数器更新成别的值时，不当作同一个下标");
        Expr Low(Expr wide) => new Ir.Convert(ConvKind.Truncate, wide, 32);
        var ahead = Best(i => Times(i, 8), i => i);
        ahead[1] = ahead[1] with { Taken = v => Plus(Low(v[2]), 1) };
        check.True(Separate(At(Offset, 64, ahead)), "反例：同一个变量，另一个计数器多加了一");
        check.True(Separate(At(Offset, 64, Best(i => Times(i, 8), i => new Binary(BinOp.Shl, i, Expr.C(1, 32), 32)))), "反例：另一个计数器步长不同时，不当作同一个下标");
        check.True(At(Offset, 64, Best(i => Times(i, 4), i => i)).Place is null, "反例：步长不是元素大小的倍数时不是数组元素");
        check.True(At(Offset, 64, Best(i => Plus(Times(i, 8), 4), i => i)).Place is null, "反例：各入边的元素内偏移不同时不是数组元素");
        check.True(At(Offset, 64, [new(64, Expr.C(4, 64), v => Times(v[2], 8), null), .. Best(i => Times(i, 8), i => i).Skip(1)]).Place is null, "反例：初值不在元素的开头、后来的在，也不成立");
        check.True(At(v => Plus(v[0], a), 64, Best(i => Times(i, 8), i => i)).Place is null, "反例：初值落在数组头里时不是数组元素");

        // 同一件事写成按条件选（cmov、csel），或者记下的是指针走过的字节数。
        Expr Kept(Expr taken, Expr old) => new Select(new Compare(Cond.Eq, n, Expr.C(7, 32)), taken, old, old.Width);
        Walker[] Selected(ulong size, Func<Expr, Expr> index) =>
        [
            new(64, Expr.C(0, 64), null, v => Kept(Times(v[2], size), v[0])), new(32, Expr.C(0, 32), null, v => Kept(index(v[3]), v[1])),
            new(64, Expr.C(1, 64), null, v => Plus(v[2], 1)), new(32, Expr.C(1, 32), null, v => Plus(v[3], 1)),
        ];
        check.True(Indexed(At(Offset, 64, Selected(8, i => i)), 1, a), "按条件选新旧两个偏移：下标是同样选出来的那个");
        check.True(Separate(At(Offset, 64, Selected(8, i => Plus(i, 1)))), "反例：选出来的下标不同时不当作同一个");
        check.True(At(Offset, 64, Selected(12, i => i)).Place is null, "反例：选出来的偏移除不尽时不是数组元素");
        Walker[] Walked(Func<Expr[], Expr> distance) => [new(64, Plus(a, Data), null, v => Plus(v[0], 8)), new(32, Expr.C(0, 32), null, v => Plus(v[1], 1)), new(64, Expr.C(0, 64), distance, null), new(32, Expr.C(0, 32), v => v[1], null)];
        check.True(Indexed(At(v => Plus(Plus(v[2], a), Data), 64, Walked(v => Plus(Minus(v[0], a), -Data))), 3, a), "偏移是移动的指针减去它自己的基址");
        check.True(At(v => Plus(Plus(v[2], a), Data), 64, Walked(v => Plus(Minus(v[0], b), -Data))).Place is null, "反例：减去的是别的数组");
        Expr Conditional(ulong first, ulong second) => Plus(a, new Select(new Compare(Cond.Eq, n, Expr.C(0, 32)), Expr.C(first, 64), Expr.C(second, 64), 64));
        check.True(At(_ => Conditional(Data + 8, Data), 64).Place is { Kind: LocationKind.Element, Index: { } }, "按条件取第一或第二个元素");
        check.True(At(_ => Conditional(Data + 4, Data), 64).Place is null && At(_ => Conditional(Data, Data + 4), 64).Place is null && At(_ => Conditional(Data, Data - 8), 64).Place is null, "反例：有一路不在元素的开头，或者落在数组头里");

        // 检查用一个计数器、寻址用另一个：每一步都相等才算检查过。
        bool Tested(long first, long step)
        {
            var found = At(v => Plus(v[0], v[1]), 64, new(64, Expr.C(0, 64), null, v => Plus(v[0], 1)), new(32, Expr.C((ulong)first, 32), null, v => Plus(v[1], step)));
            return TypeOracle.SameIndex(found.Syms, found.Heads[0], found.Heads[1]);
        }
        check.True(Tested(0, 1), "64 位的下标与 32 位的检查各用一个计数器，步步相等");
        check.True(!Tested(1, 1) && !Tested(0, 2), "反例：两个计数器差一个常数，或者步长不同");

        // 移动的指针，旁边有一个 32 位的计数器。
        Walker[] Pointer(Expr seed, long step, long first = 0) => [new(64, seed, null, v => Plus(v[0], step)), new(32, Expr.C((ulong)first, 32), null, v => Plus(v[1], step / 8))];
        check.True(Indexed(At(v => v[0], 64, Pointer(Plus(a, Data), 8)), 1, a), "移动的指针：下标就是同步的计数器");
        check.True(Indexed(At(v => v[0], 64, Pointer(Plus(a, Data), 8, 1)), 1, a, -1), "计数器从 1 起时，下标是它减一");
        check.True(Indexed(At(v => v[0], 64, new(64, Plus(a, Data), null, v => Plus(v[0], 8)), new(64, new Compare(Cond.Eq, n, Expr.C(0, 32)), _ => Expr.C(1, 64), null), new(32, Expr.C(0, 32), null, v => Plus(v[2], 1))), 2, a), "同一处合流的条件值只有一位宽，不参与比较");
        check.True(Indexed(At(v => Plus(v[0], 8), 64, Pointer(Plus(a, Data - 8), 8)), 1, a), "指针停在前一个元素上，先加后取");
        check.True(Indexed(At(v => v[0], 64, Pointer(Plus(a, Data - 8), 8)), 1, a, -1), "源码写的是 a[i - 1]，第一圈不访问");
        check.True(At(v => v[0], 64, Pointer(Plus(a, Data - 16), 8)).Place is null, "反例：从数组头里起步时不是数组元素");
        check.True(At(v => Plus(Minus(v[0], a), -Data), 64, Pointer(Plus(a, Data), 8)) is { Distance: { } passed } far && ReferenceEquals(passed, far.Syms.Binary(BinOp.Mul, far.Syms.Convert(ConvKind.SignExtend, far.Heads[1], 64), far.Syms.Const(8, 64), 64)),
            "指针减去自己的基址再减去头：走过的元素个数乘以大小");
        check.True(At(v => Plus(Minus(v[0], b), -Data), 64, Pointer(Plus(a, Data), 8)).Distance is null, "反例：减去的不是自己的基址时不能换算");
        check.True(At(v => v[0], 64, Pointer(Plus(a, Data), 12)).Place is null, "反例：指针的步长不是元素大小的倍数");
        check.True(Indexed(At(v => Plus(v[0], Minus(b, a)), 64, Pointer(Plus(a, Data), 8)), 1, b), "两个数组共用一个指针：另一个数组写成两基址之差加这个指针");
        check.True(Indexed(At(v => Minus(Plus(v[0], b), a), 64, Pointer(Plus(a, Data), 8)), 1, b), "先加目标基址再减原基址也一样");
        check.True(At(v => Plus(v[0], Minus(a, b)), 64, Pointer(Plus(a, Data), 8)).Place is null, "反例：差减反了，原来的基址消不掉");
        Walker[] recomputed = [new(64, Plus(a, Data), null, v => Plus(Plus(a, Times(v[1], 8)), Data + 8)), new(64, Expr.C(0, 64), null, v => Plus(v[1], 1))];
        check.True(Indexed(At(v => Plus(v[0], Minus(b, a)), 64, recomputed), 1, b), "指针每圈由计数器重新算出来时也一样");
        check.True(At(v => Plus(v[0], Minus(narrow, a)), 64, Pointer(Plus(a, Data), 8)).Place is null, "反例：另一个数组的元素大小不同");
        check.True(At(v => Minus(v[0], a), 64, Pointer(Plus(a, Data), 8)).Place is null, "反例：指针减去自己的基址只剩距离，不是地址");
        check.True(At(v => v[0], 64, new Walker(64, Plus(a, Data), v => Plus(b, Data), v => Plus(v[0], 8))).Place is not { Kind: LocationKind.Element }, "反例：两条入边的基址不同时不当成其中一个数组");

        // 初值是变量：不知道落在哪里，按源码写的下标走。
        check.True(Indexed(At(v => v[0], 64, new(64, Plus(Plus(a, Times(Wide(n), 8)), Data), null, v => Plus(v[0], 8)), new(32, n, null, v => Plus(v[1], 1))), 1, a), "指针从第 n 个元素起");
        check.True(Indexed(At(Offset, 64, new(64, Times(Wide(n), 8), null, v => Plus(v[0], 8)), new(32, n, null, v => Plus(v[1], 1))), 1, a), "偏移从第 n 个元素起");
        check.True(Indexed(At(v => v[0], 64, new(64, Plus(Plus(a, Times(Wide(n), 8)), Data), null, v => Plus(v[0], -8)), new(32, n, null, v => Plus(v[1], -1))), 1, a), "倒着走的指针");

        // 引用和指针没有长度，下标按 64 位算准。
        var walked = At(v => Plus(v[0], place), 64, new(64, Times(x, 8), null, v => Plus(v[0], 8)), new(64, x, null, v => Plus(v[1], 1)));
        check.True(Indexed(walked, 1, place), "引用上移动的偏移：初值也对得上的 64 位计数器就是下标");
        // fixed 语句在空引用上给出空指针：两条路径合到一起的引用当基址。经它访问 b 时，两个基址相消。
        Location? Pinned(long step)
        {
            var (first, present, before, head, exit) = (new Block(0) { End = 0x10 }, new Block(0x10) { End = 0x20 }, new Block(0x20) { End = 0x30 }, new Block(0x30) { End = 0x50 }, new Block(0x50) { End = 0x60 });
            var (none, data, start, pointer, next) = (new Variable(Storage.Temp(1), 1), new Variable(Storage.Temp(1), 2), new Variable(Storage.Temp(1), 3), new Variable(Storage.Temp(2), 1), new Variable(Storage.Temp(2), 2));
            var access = new Store(0x34, Plus(new Use(pointer, 64), Minus(b, new Use(start, 64))), Expr.C(0, 64));
            first.Statements = [new Define(0, none, Expr.C(0, 64)), new Branch(8, new Compare(Cond.Eq, a, Expr.C(0, 64)), 0x20, 0x10)];
            present.Statements = [new Define(0x10, data, Plus(a, Data)), new Jump(0x18, 0x20)];
            before.Statements = [new Phi(0x20, start, [none, data]), new Jump(0x28, 0x30)];
            head.Statements = [new Phi(0x30, pointer, [start, next]), access, new Define(0x38, next, Plus(new Use(pointer, 64), step)), new Branch(0x40, new Compare(Cond.Ne, n, Expr.C(3, 32)), 0x30, 0x50)];
            exit.Statements = [new Return(0x50)];
            foreach (var (from, to) in new[] { (first, before), (first, present), (present, before), (before, head), (head, head), (head, exit) }) MachineFunction.AddEdge(from, to);
            var (values, oracle, _, _) = LocationChecks.Analyze(f, caller, [first, present, before, head, exit]);
            return oracle.Locate(Plus2(values.Syms, values.Operands(access)[0]), 64);
        }
        static Sym Plus2(SymTable syms, Sym address) => syms.Binary(BinOp.Add, address, syms.Const(Data, 64), 64);
        check.True(Pinned(8) is { Kind: LocationKind.Element, Base: ArgSym { Index: 1 }, Index: PhiSym }, "可能是空指针的 fixed 指针当基址，另一个数组照样写成下标");
        check.True(Pinned(12) is null, "反例：步长除不尽时不成立");
        // 循环外选出来的数组，在循环里经两层合流传下去：取它的长度。
        Location? Carried()
        {
            var blocks = new ulong[] { 0, 0x10, 0x20, 0x30, 0x40, 0x50, 0x60 }.Select(s => new Block(s) { End = s + 0x10 }).ToArray();
            var (one, two, chosen, carried, next) = (new Variable(Storage.Temp(1), 1), new Variable(Storage.Temp(1), 2), new Variable(Storage.Temp(1), 3), new Variable(Storage.Temp(2), 1), new Variable(Storage.Temp(2), 2));
            var access = new Store(0x34, Plus(new Use(carried, 64), 0x18), Expr.C(0, 32));
            blocks[0].Statements = [new Define(0, one, a), new Branch(8, new Compare(Cond.Eq, n, Expr.C(0, 32)), 0x20, 0x10)];
            blocks[1].Statements = [new Define(0x10, two, b), new Jump(0x18, 0x20)];
            blocks[2].Statements = [new Phi(0x20, chosen, [one, two]), new Jump(0x28, 0x30)];
            blocks[3].Statements = [new Phi(0x30, carried, [chosen, next]), access, new Branch(0x38, new Compare(Cond.Ne, n, Expr.C(3, 32)), 0x50, 0x40)];
            blocks[4].Statements = [new Jump(0x48, 0x50)];
            blocks[5].Statements = [new Phi(0x50, next, [carried, chosen]), new Branch(0x58, new Compare(Cond.Ne, n, Expr.C(4, 32)), 0x30, 0x60)];
            blocks[6].Statements = [new Return(0x60)];
            foreach (var (from, to) in new[] { (0, 2), (0, 1), (1, 2), (2, 3), (3, 5), (3, 4), (4, 5), (5, 3), (5, 6) }) MachineFunction.AddEdge(blocks[from], blocks[to]);
            var (values, oracle, _, _) = LocationChecks.Analyze(f, caller, blocks);
            return oracle.Locate(values.Operands(access)[0], 32);
        }
        check.True(Carried() is { Kind: LocationKind.Length }, "反例：在循环里转来转去的数组引用本身不是移动的指针");
        check.True(At(v => Plus(v[1], Minus(b, v[0])), 64, new(64, Plus(a, Data), _ => Expr.C(0, 64), null), new(64, Plus(a, Data), null, v => Plus(v[1], 8))).Place is null, "反例：基址在循环里还会变时，不能当成同一个");
        var truncated = At(v => Plus(v[0], place), 64, new(64, Times(x, 8), null, v => Plus(v[0], 8)), new(32, new Ir.Convert(ConvKind.Truncate, x, 32), null, v => Plus(v[1], 1)));
        check.True(Separate(truncated) && truncated.Place!.Index!.Width == 64, "反例：32 位的计数器可能回绕，不能代替引用上的 64 位下标");
        check.True(At(v => Plus(v[0], place), 64, new Walker(64, Times(x, 8), null, v => Plus(v[0], 6))).Place is null, "反例：引用上步长除不尽时没有位置");
    }
}
