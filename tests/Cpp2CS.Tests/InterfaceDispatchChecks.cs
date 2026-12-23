using System.Reflection;
using Cpp2CS.Facts;
using Cpp2CS.Idioms;
using Cpp2CS.Image;
using Cpp2CS.Ir;
using Cpp2CS.Machine.Flow;
using Cpp2CS.Machine.Ssa;

namespace Cpp2CS.Tests;

/// <summary>
/// 接口分派只留完整查找：沿接口表扫描、命中取虚表项、没命中调用查找函数。命中的边都以“这一项就是要找的接口”为条件时删去，
/// 命中一臂怎样算地址不影响结果；扫描的不是这次查找的那张表、那个接口，或到查找之前另有出口时必须保持原样。
/// </summary>
internal static class InterfaceDispatchChecks
{
    private const ulong Lookup = 0x44a6d4;

    private sealed class Layouts : ITypeLayouts
    {
        public TypeLayout? Of(DefinitionRef type) => null;
        public (int Size, int Alignment) SizeAndAlignment(TypeRef type) => (8, 8);
        public (int Size, int Alignment)? TrySizeAndAlignment(TypeRef type) => (8, 8);
    }

    private sealed class EmptyCodeMap(ImageDocument image) : ICodeMap
    {
        public ImageDocument Image => image;
        public IReadOnlyList<CodeFunction> Functions => [];
        public IReadOnlyList<(ImageSection Section, ReadOnlyMemory<byte> Bytes)> CodeSections => [];
        public IReadOnlyDictionary<ulong, ErratumPatch> Patches => new Dictionary<ulong, ErratumPatch>();
        public IReadOnlyList<CodeGap> Gaps => [];
        public IReadOnlyList<string> FdeSkipped => [];
        public IReadOnlyDictionary<ulong, string> ReferencedWithoutFde => new Dictionary<ulong, string>();
        public int IndexOf(ulong address) => -1;
        public CodeFunction? At(ulong address) => null;
        public bool IsEntry(ulong address) => false;
        public int EntryIndex(ulong address) => -1;
        public uint? Word(ulong pc) => null;
        public CodeRegion RegionOf(ulong address) => CodeRegion.Other;
    }

    private static ProgramFacts Facts(bool win64)
    {
        var model = RuleCheckModel.Build(false).Model;
        var map = new EmptyCodeMap(model.Image);
        var layout = RuntimeLayoutTable.Get(win64 ? TargetAbi.Msvc : TargetAbi.Itanium);
        return new ProgramFacts(new BaseFacts
        {
            Model = model, Code = map, Machine = new Arm64Machine(map), RuntimeLayout = layout,
            Abi = win64 ? new Cpp2CS.Front.X64.Win64ManagedAbi(new Layouts()) : new ManagedAbi(new Layouts(), layout),
            Helpers = new HelperDirectory(new Dictionary<ulong, RuntimeHelper> { [Lookup] = new(Lookup, HelperKind.InterfaceLookup, null, "test", 1) }),
            Registrations = new Registrations
            {
                CodeRegistration = 0, MetadataRegistration = 0, Entries = [], ByAddress = new Dictionary<ulong, CodeEntry[]>(),
                Rgctx = new Dictionary<(string, uint), RgctxEntry[]>(), MetadataUsageSlots = [],
                TypePointers = new Dictionary<ulong, int>(), InvokerOf = new Dictionary<MethodDef, int>(),
            },
        });
    }

    private static DefinitionRef Interface(string name) => new(new TypeDef
    {
        Index = 0, Assembly = "Tests.dll", Namespace = "Tests", Name = name, Token = 0,
        Attributes = TypeAttributes.Public | TypeAttributes.Interface | TypeAttributes.Abstract, IsValueType = false, IsEnum = false,
    }, []);

    private static readonly DefinitionRef Wanted = Interface("IWanted"), Unrelated = Interface("IUnrelated");

    private static Expr Add(Expr a, Expr b) => new Binary(BinOp.Add, a, b, 64);
    private static Expr Word(Expr address) => new Load(address, 64);

    private static readonly Variable Receiver = new(Storage.Gpr(20), 0), Other = new(Storage.Gpr(21), 0), Index = new(Storage.Gpr(22), 0), OtherIndex = new(Storage.Gpr(23), 0);

    /// <summary>offset × 16 的几种写法。</summary>
    private static Expr Times16(string form, Expr x) => form switch
    {
        "shift" => new Binary(BinOp.Shl, x, Expr.C(4, 64), 64),
        "double-by-8" => new Binary(BinOp.Mul, Add(x, x), Expr.C(8, 64), 64),
        "double-shift-3" => new Binary(BinOp.Shl, Add(x, x), Expr.C(3, 64), 64),
        "by-8-twice" => Add(new Binary(BinOp.Mul, x, Expr.C(8, 64), 64), new Binary(BinOp.Mul, x, Expr.C(8, 64), 64)),
        "by-16" => new Binary(BinOp.Mul, x, Expr.C(16, 64), 64),
        "double-by-4" => new Binary(BinOp.Mul, Add(x, x), Expr.C(4, 64), 64),
        _ => throw new ArgumentOutOfRangeException(nameof(form)),
    };

    private sealed record Shape
    {
        public string Scale { get; init; } = "shift";
        /// <summary>块末的 call 之后直接跟着跳转，还是跳转另成一块。</summary>
        public bool HitJump { get; init; } = true;
        public bool SlowJump { get; init; }
        public ulong Slot { get; init; }
        public ulong HitSlot { get; init; }
        /// <summary>槽号不是常量时放在哪个变量里，命中臂加的又是哪个；Chosen 是两条路径各自带来的槽号，Equal 是进入扫描之前比较过相等的常量。</summary>
        public Variable? SlotIn { get; init; }
        public Variable? HitSlotIn { get; init; }
        public (Expr First, Expr Second)? Chosen { get; init; }
        public ulong? Equal { get; init; }
        /// <summary>槽号先加到 32 位的接口偏移上，再扩展、乘 16。</summary>
        public bool SlotInOffset { get; init; }
        /// <summary>命中臂用的是哪个对象的类与接收者。</summary>
        public Variable HitReceiver { get; init; } = Receiver;
        /// <summary>命中臂另外给出的类。</summary>
        public Expr? HitClass { get; init; }
        public Expr HitIndex { get; init; } = new Use(Index, 64);
        public Expr SlowIndex { get; init; } = new Use(Index, 64);
        public DefinitionRef Compared { get; init; } = Wanted;
        public Stmt? BeforeHit { get; init; }
        public Stmt? AfterHit { get; init; }
        public Stmt? AfterSlow { get; init; }
        /// <summary>合流处另一个 φ 在两臂上的来源。</summary>
        public (Variable Hit, Variable Slow)? Extra { get; init; }
        public bool Tail { get; init; }
        /// <summary>慢臂第四个寄存器里是从查找结果的这个偏移处读出的值，而不是被查找破坏的残值。</summary>
        public Stmt[] Entry { get; init; } = [];
        /// <summary>接口写在比较的左边；条件写成不相等，命中在落空一侧；进入命中臂之前另经过一个块。</summary>
        public bool InterfaceFirst { get; init; }
        public bool Inverted { get; init; }
        public bool Bridged { get; init; }
        /// <summary>两臂先合流虚表项的地址，合流之后只调用一次。</summary>
        public bool Merged { get; init; }
        /// <summary>接口表的地址经过几次复制才用到。</summary>
        public int Copies { get; init; }
        /// <summary>接口表所属的对象；用逐项前移的指针扫描，指针从这个对象的表出发，或另有一条边给出别的表。</summary>
        public Variable TableOwner { get; init; } = Receiver;
        public bool Pointer { get; init; }
        public Variable? Restart { get; init; }
        /// <summary>合流处的另一个 φ 不返回，只作之后一次间接调用的实参；Residue 表示那个寄存器只是残值。</summary>
        public bool WrongSide { get; init; }
        /// <summary>走整张规则表，而不是单独这一条。</summary>
        public bool WholeTable { get; init; }
        /// <summary>扫描块与查找之后都用到的值：扫描块里的合流值；开头就是循环头时的下标。</summary>
        public bool Reused { get; init; }
        public bool Headless { get; init; }
        /// <summary>整个分派在一层循环里，回跳块只有一条跳转，直接回到扫描的开头；循环变量在查找之后用到。</summary>
        public bool Looped { get; init; }
        /// <summary>开头就是循环头，外层回边把这一次的下标带给开头的另一个合流值，它在查找之后用到。</summary>
        public bool Carried { get; init; }
        /// <summary>合流之后还有另一次独立的分派。</summary>
        public bool Followed { get; init; }
        public bool Unchecked { get; init; }
        /// <summary>合流块除两臂之外的入边；分派之前先有一次无关的调用；命中臂之后另有一条不到合流块的分支。</summary>
        public Entrance Outside { get; init; }
        public bool CalledBefore { get; init; }
        public bool Diverted { get; init; }
    }

    /// <summary>合流块的第三条入边：来自分派之前的分支；来自两臂之间；从合流块绕回来的回边；进入循环的边，两臂都回到循环头；分派之前的调用抛出异常时进入。</summary>
    private enum Entrance { None, Before, Inside, Loop, Enclosing, Handler }

    /// <summary>第三条入边带给合流处两个 φ 的值。</summary>
    private static readonly Variable ForeignResult = new(Storage.Gpr(28), 1), ForeignExtra = new(Storage.Gpr(28), 2);

    private sealed class Folded(MachineFunction function, bool changed, Variable extra)
    {
        /// <summary>合流处的 φ 在一条入边上的来源；块按地址指定。</summary>
        public Variable? Incoming(Phi phi, ulong from)
        {
            var merge = function.Blocks.Single(b => b.Statements.Contains(phi));
            return merge.Predecessors.FindIndex(b => b.Start == from) is >= 0 and var i && phi.Sources.Length == merge.Predecessors.Count ? phi.Sources[i] : null;
        }
        public bool Changed => changed;
        /// <summary>接口查找拒绝的原因。</summary>
        public string Rejected { get; init; } = "";
        public IReadOnlyList<string> Errors { get; init; } = [];
        /// <summary>合流处另一个 φ 最后返回的值；只剩一条入边时 φ 已由清理并掉。</summary>
        public Expr Returned => live.SelectMany(b => b.Statements).OfType<Return>().Single(r => r.Pieces.Length > 1).Pieces[1].Value;
        /// <summary>从入口沿仍在的边走得到的块；命中一臂只是不再可达，由之后的清理删除。</summary>
        private readonly Block[] live = Live(function);
        private static Block[] Live(MachineFunction function)
        {
            var seen = new HashSet<Block>();
            for (var pending = new Stack<Block>([function.EntryBlock]); pending.TryPop(out var block);)
                if (seen.Add(block)) foreach (var next in block.Successors) pending.Push(next);
            return [.. function.Blocks.Where(seen.Contains)];
        }
        public bool Reaches(ulong start) => live.Any(b => b.Start == start);
        public Variable Extra => extra;
        public Call[] Calls => live.SelectMany(b => b.Statements).OfType<Call>().ToArray();
        public Phi[] Phis => live.SelectMany(b => b.Statements).OfType<Phi>().ToArray();
        public Call? Dispatch => Calls.Where(c => c.Kind is CallKind.Indirect or CallKind.TailIndirect).ToArray() is [var one] ? one : null;
    }

    private static Folded Run(ProgramFacts facts, Shape shape)
    {
        var layout = facts.RuntimeLayout;
        var convention = facts.Abi.Convention;
        var registers = convention.IntegerArguments;
        var result = convention.IntegerResults[0];
        var iface = new Symbol(SymbolKind.Class, Wanted);
        var next = 0;
        Variable Fresh() => new(Storage.Temp(500 + next++), 1);
        Block Make(ulong start) => new(start) { End = start + 0x10 };
        var (entry, head, scan, step, hit, bridge, slow, merge) = (Make(0), Make(0x10), Make(0x20), Make(0x30), Make(0x40), Make(0x50), Make(0x60), Make(0x70));

        entry.Statements.AddRange(shape.Entry);
        // 第三条入边的块；它与分派之间另有一次调用时，分派头不再支配合流块，直接支配者远在这次调用之前。
        var (outside, before, away) = (Make(0xa0), Make(0xb0), Make(0xc0));
        var far = shape.Outside is Entrance.Before or Entrance.Handler;
        entry.Statements.Add(shape.Outside == Entrance.Enclosing ? new Jump(0xc, outside.Start) : far ? new Branch(0xc, new Compare(Cond.Eq, new Use(Other, 64), Expr.C(0, 64)), outside.Start, before.Start) : new Jump(0xc, before.Start));
        if (shape.CalledBefore) before.Statements.Add(new Call(0xb0, CallKind.Direct, Expr.C(0x7000, 64)));
        // 只差槽号的两次调用：各自带着槽号走到同一段扫描。
        var (one, two) = (Make(0xe0), Make(0xf0));
        if (shape.Chosen is var (firstSlot, secondSlot))
        {
            var (own, another) = (Fresh(), Fresh());
            before.Statements.Add(new Branch(0xb8, new Compare(Cond.Eq, new Use(Other, 64), Expr.C(0, 64)), one.Start, two.Start));
            one.Statements.AddRange([new Define(0xe0, own, firstSlot), new Jump(0xe4, head.Start)]);
            two.Statements.AddRange([new Define(0xf0, another, secondSlot), new Jump(0xf4, head.Start)]);
            head.Statements.Add(new Phi(0x10, shape.SlotIn!, [own, another]));
        }
        else if (shape.Equal is { } equal) before.Statements.Add(new Branch(0xb8, new Compare(Cond.Eq, new Use(shape.SlotIn!, 32), Expr.C(equal, 32)), head.Start, away.Start));
        else before.Statements.Add(new Jump(0xb8, head.Start));
        away.Statements.Add(new Return(0xc0));
        var (klass, count, table) = (Fresh(), Fresh(), Fresh());
        head.Statements.AddRange([new Define(0x10, klass, Word(new Use(Receiver, 64))), new Define(0x12, count, new Ir.Convert(ConvKind.ZeroExtend, new Load(Add(new Use(klass, 64), Expr.C(0x12a, 64)), 16), 64)),
            new Define(0x14, table, Word(Add(shape.TableOwner == Receiver ? new Use(klass, 64) : Word(new Use(shape.TableOwner, 64)), Expr.C((ulong)layout.ClassInterfaceOffsets, 64)))),
            new Branch(0x18, new Compare(Cond.Eq, new Use(count, 64), Expr.C(0, 64)), shape.Unchecked ? hit.Start : slow.Start, scan.Start)]);
        for (var copy = 0; copy < shape.Copies; copy++)
        {
            var copied = Fresh();
            head.Statements.Insert(head.Statements.Count - 1, new Define(0x15, copied, new Use(table, 64)));
            table = copied;
        }
        // for (i = 0; i < count; i++) if (table[i].interfaceType == wanted) 命中
        var (i, following, entryAt) = (Fresh(), Fresh(), Fresh());
        var into = shape.Bridged ? Make(0x90) : hit;
        var (moving, moved) = (Fresh(), Fresh());
        if (shape.Pointer) scan.Statements.Add(new Phi(0x20, moving, [table, shape.Restart is null ? moved : shape.Restart]));
        scan.Statements.AddRange([new Phi(0x20, i, [new Variable(Storage.Temp(499), 0), following]),
            new Define(0x22, entryAt, shape.Pointer ? new Use(moving, 64) : Add(new Use(table, 64), Times16("shift", new Use(i, 64)))),
            shape.Inverted || shape.WrongSide ? new Branch(0x28, Found(shape.WrongSide ? Cond.Eq : Cond.Ne), step.Start, into.Start) : new Branch(0x28, Found(Cond.Eq), into.Start, step.Start)]);
        Expr Found(Cond cond)
        {
            Expr listed = Word(new Use(entryAt, 64)), compared = new Symbol(SymbolKind.Class, shape.Compared);
            return shape.InterfaceFirst ? new Compare(cond, compared, listed) : new Compare(cond, listed, compared);
        }
        if (shape.Pointer) step.Statements.Add(new Define(0x30, moved, Add(new Use(moving, 64), Expr.C(16, 64))));
        step.Statements.AddRange([new Define(0x30, following, Add(new Use(i, 64), Expr.C(1, 64))),
            new Branch(0x38, new Compare(Cond.Ult, new Use(following, 64), new Use(count, 64)), scan.Start, shape.Outside == Entrance.Inside ? 0xd0 : slow.Start)]);

        var kind = shape.Tail ? CallKind.TailIndirect : CallKind.Indirect;
        Storage[] sources = [registers[0], registers[1], registers[2], registers[3]];
        Storage[] results = shape.Tail ? [] : [result];

        var offset = Fresh();
        Expr raw = new Load(Add(new Use(entryAt, 64), Expr.C(8, 64)), 32);
        if (shape.SlotInOffset) raw = new Binary(BinOp.Add, raw, (shape.HitSlotIn ?? shape.SlotIn) is { } added ? new Use(added, 32) : Expr.C(shape.HitSlot, 32), 32);
        Expr Data(int extra) => Add(Add(shape.HitClass ?? (shape.HitReceiver == Receiver ? new Use(klass, 64) : Word(new Use(shape.HitReceiver, 64))), Times16(shape.Scale, new Use(offset, 64))),
            Expr.C((ulong)(shape.SlotInOffset ? layout.ClassVtable : layout.VtableMethodPointer((int)shape.HitSlot)) + (ulong)extra, 64));
        if (shape.BeforeHit is not null) hit.Statements.Add(shape.BeforeHit);
        hit.Statements.Add(new Define(0x42, offset, new Ir.Convert(ConvKind.SignExtend, raw, 64)));
        var fast = new Call(0x44, kind, Word(Data(0)))
        {
            // 第四个寄存器是计算接口偏移留下的残值。
            Arguments = [new Use(shape.HitReceiver, 64), shape.HitIndex, Word(Data(layout.VirtualInvokeDataMethod)), new Use(offset, 64)],
            Sources = sources, Results = results, Defines = results.Select(r => new Variable(r, 31)).ToArray(),
        };
        hit.Statements.Add(fast);
        if (shape.AfterHit is not null) hit.Statements.Add(shape.AfterHit);

        var data = new Variable(result, 21);
        slow.Statements.Add(new Call(0x60, CallKind.Direct, Expr.C(Lookup, 64))
        {
            Arguments = [new Use(Receiver, 64), iface, shape.SlotIn is { } held ? new Use(held, 32) : Expr.C(shape.Slot, 32)], Sources = sources[..3], Results = [result], Defines = [data],
        });
        var fallback = new Call(0x64, kind, Word(new Use(data, 64)))
        {
            Arguments = [new Use(Receiver, 64), shape.SlowIndex, Word(Add(new Use(data, 64), Expr.C((ulong)layout.VirtualInvokeDataMethod, 64))), new Unknown("被调用破坏", 64)],
            Sources = sources, Results = results, Defines = results.Select(r => new Variable(r, 22)).ToArray(),
        };
        slow.Statements.Add(fallback);
        if (shape.AfterSlow is not null) slow.Statements.Add(shape.AfterSlow);

        var (joined, extra) = (new Variable(result, 41), new Variable(Storage.Gpr(24), 41));
        var blocks = new List<Block> { entry, before, head, scan, step, hit };
        if (far || shape.Outside == Entrance.Enclosing) MachineFunction.AddEdge(entry, outside);
        if (shape.Outside != Entrance.Enclosing) MachineFunction.AddEdge(entry, before);
        if (shape.Chosen is null) MachineFunction.AddEdge(before, head);
        else
        {
            blocks.AddRange([one, two]);
            MachineFunction.AddEdge(before, one);
            MachineFunction.AddEdge(before, two);
            MachineFunction.AddEdge(one, head);
            MachineFunction.AddEdge(two, head);
        }
        if (shape.Equal is not null) MachineFunction.AddEdge(before, away);
        MachineFunction.AddEdge(head, shape.Unchecked ? hit : slow);
        MachineFunction.AddEdge(head, scan);
        MachineFunction.AddEdge(step, scan);
        if (shape.Bridged)
        {
            into.Statements.Add(new Jump(0x90, hit.Start));
            MachineFunction.AddEdge(into, hit);
            blocks.Add(into);
        }
        var last = shape.Inverted || shape.WrongSide;
        if (last) MachineFunction.AddEdge(scan, step);
        MachineFunction.AddEdge(scan, into);
        if (!last) MachineFunction.AddEdge(scan, step);
        if (shape.Outside == Entrance.Inside)
        {
            var gate = Make(0xd0);
            gate.Statements.Add(new Branch(0xd0, new Compare(Cond.Eq, new Use(Other, 64), Expr.C(0, 64)), outside.Start, slow.Start));
            blocks.Add(gate);
            MachineFunction.AddEdge(step, gate);
            MachineFunction.AddEdge(gate, outside);
            MachineFunction.AddEdge(gate, slow);
        }
        else MachineFunction.AddEdge(step, slow);
        if (!shape.Tail)
        {
            var hitEnd = hit;
            if (shape.Diverted) hit.Statements.Add(new Branch(0x48, new Compare(Cond.Eq, new Use(Other, 64), Expr.C(0, 64)), merge.Start, away.Start));
            else if (shape.HitJump) hit.Statements.Add(new Jump(0x48, merge.Start));
            else
            {
                bridge.Statements.Add(new Jump(0x50, merge.Start));
                MachineFunction.AddEdge(hit, bridge);
                blocks.Add(bridge);
                hitEnd = bridge;
            }
            if (shape.SlowJump) slow.Statements.Add(new Jump(0x68, merge.Start));
            // 第三条入边在两臂之前或之后，使 φ 的操作数次序与两臂无关。
            if (shape.Outside is Entrance.Before or Entrance.Inside or Entrance.Enclosing)
            {
                outside.Statements.Add(new Jump(0xa0, merge.Start));
                MachineFunction.AddEdge(outside, merge);
            }
            if (shape.Outside == Entrance.Enclosing)
            {
                MachineFunction.AddEdge(merge, before);
                MachineFunction.AddEdge(merge, away);
            }
            MachineFunction.AddEdge(slow, merge);
            MachineFunction.AddEdge(hitEnd, merge);
            if (shape.Diverted) MachineFunction.AddEdge(hit, away);
            if (shape.Outside == Entrance.Handler)
            {
                outside.Statements.AddRange([new Call(0xa0, CallKind.Direct, Expr.C(0x7000, 64)), new Jump(0xa8, away.Start)]);
                MachineFunction.AddEdge(outside, away);
                MachineFunction.AttachHandler(outside, merge);
            }
            if (shape.Outside == Entrance.Loop)
            {
                outside.Statements.Add(new Jump(0xa0, merge.Start));
                MachineFunction.AddEdge(merge, outside);
                MachineFunction.AddEdge(merge, away);
                MachineFunction.AddEdge(outside, merge);
            }
            merge.Statements.Add(new Phi(0x70, joined, Incoming(fallback.Defines[0], fast.Defines[0], ForeignResult)));
            if (shape.Extra is var (fromHit, fromSlow)) merge.Statements.Add(new Phi(0x70, extra, Incoming(fromSlow, fromHit, ForeignExtra)));
            merge.Statements.Add(new Return(0x74) { Pieces = [new(0, new Use(joined, 64)), .. shape.Extra is null ? Array.Empty<ReturnPiece>() : [new(8, new Use(extra, 64))]] });
        }
        if (shape.Headless || shape.Carried)
        {
            // 不先判断接口表是否为空：循环头支配查找，扫描的开头就是它。
            head.Statements[^1] = new Jump(0x18, scan.Start);
            MachineFunction.RemoveEdge(head, slow);
        }
        if (shape.Reused)
        {
            // 命中与没命中时的下标都经合流带到最后。
            merge.Statements.Insert(0, new Phi(0x70, extra, Incoming(shape.Headless ? i : following, i, ForeignExtra)));
            if (!shape.Headless)
            {
                // 接口表为空时没有下标可用：扫描结束另经过一个合流块再到查找。
                var (gathered, carried, none) = (Make(0xe0), Fresh(), Fresh());
                head.Statements.Insert(0, new Define(0x10, none, Expr.C(0, 64)));
                gathered.Statements.AddRange([new Phi(0xe0, carried, [none, following]), new Jump(0xe8, slow.Start)]);
                foreach (var from in new[] { head, step })
                {
                    var leaving = (Branch)from.Statements[^1];
                    from.Statements[^1] = leaving with { Target = leaving.Target == slow.Start ? gathered.Start : leaving.Target, Fallthrough = leaving.Fallthrough == slow.Start ? gathered.Start : leaving.Fallthrough };
                    MachineFunction.RemoveEdge(from, slow);
                    MachineFunction.AddEdge(from, gathered);
                }
                MachineFunction.AddEdge(gathered, slow);
                blocks.Add(gathered);
                merge.Statements[0] = new Phi(0x70, extra, Incoming(carried, i, ForeignExtra));
            }
            merge.Statements[^1] = (Return)merge.Statements[^1] with { Pieces = [.. ((Return)merge.Statements[^1]).Pieces, new(8, new Use(extra, 64))] };
        }
        if (shape.Merged)
        {
            // 去掉两臂各自的调用，合流后按虚表项的地址调用一次。
            var (near, pointer) = (Fresh(), Fresh());
            hit.Statements[hit.Statements.IndexOf(fast)] = new Define(0x44, near, Data(0));
            slow.Statements.Remove(fallback);
            merge.Statements[merge.Statements.FindIndex(s => s is Phi p && p.Target == joined)] = new Phi(0x70, pointer, Incoming(data, near, ForeignResult));
            merge.Statements.Insert(shape.Extra is null && !shape.Reused ? 1 : 2, new Call(0x72, CallKind.Indirect, Word(new Use(pointer, 64)))
            {
                Arguments = [new Use(Receiver, 64), new Use(Index, 64), Word(Add(new Use(pointer, 64), Expr.C((ulong)layout.VirtualInvokeDataMethod, 64)))],
                Sources = sources[..3], Results = results, Defines = [joined],
            });
        }
        Variable[] Incoming(Variable fromSlow, Variable fromHit, Variable foreign) => [.. merge.Predecessors.Select(b => b == slow ? fromSlow : b == outside ? foreign : fromHit)];
        blocks.Add(slow);
        if (!shape.Tail) blocks.Add(merge);
        if (shape.Looped)
        {
            var (latch, turn, advanced) = (Make(0x80), Fresh(), Fresh());
            var leaving = (Return)merge.Statements[^1];
            merge.Statements[^1] = new Define(0x74, advanced, Add(new Use(turn, 64), Expr.C(1, 64)));
            merge.Statements.Add(new Branch(0x76, new Compare(Cond.Eq, new Use(advanced, 64), Expr.C(9, 64)), away.Start, latch.Start));
            latch.Statements.Add(new Jump(0x80, head.Start));
            away.Statements[^1] = leaving with { Pieces = [.. leaving.Pieces, new(8, new Use(turn, 64))] };
            MachineFunction.AddEdge(merge, away);
            MachineFunction.AddEdge(merge, latch);
            MachineFunction.AddEdge(latch, head);
            head.Statements.Insert(0, new Phi(0x10, turn, [new Variable(Storage.Temp(498), 0), advanced]));
            blocks.AddRange([latch, away]);
        }
        if (shape.Carried)
        {
            var (latch, brought) = (Make(0x80), Fresh());
            var leaving = (Return)merge.Statements[^1];
            merge.Statements[^1] = new Branch(0x76, new Compare(Cond.Eq, new Use(Other, 64), Expr.C(9, 64)), away.Start, latch.Start);
            latch.Statements.Add(new Jump(0x80, scan.Start));
            away.Statements[^1] = leaving with { Pieces = [.. leaving.Pieces, new(8, new Use(brought, 64))] };
            MachineFunction.AddEdge(merge, away);
            MachineFunction.AddEdge(merge, latch);
            MachineFunction.AddEdge(latch, scan);
            var start = new Variable(Storage.Temp(498), 0);
            for (var at = 0; at < scan.Statements.Count; at++)
                if (scan.Statements[at] is Phi phi) scan.Statements[at] = phi with { Sources = [.. phi.Sources, phi.Sources[0]] };
            scan.Statements.Insert(0, new Phi(0x20, brought, [start, brought, i]));
            blocks.AddRange([latch, away]);
        }
        if (shape.Followed)
        {
            // 接收者的接口表里只看一项的分派：不带扫描循环。
            var (check, direct, find, ending) = (Make(0x100), Make(0x110), Make(0x120), Make(0x130));
            var leaving = merge.Statements[^1];
            merge.Statements[^1] = new Jump(0x78, check.Start);
            var (tables, resolved, second) = (Fresh(), Fresh(), Fresh());
            check.Statements.AddRange([new Define(0x100, tables, Word(Add(Word(new Use(Other, 64)), Expr.C((ulong)layout.ClassInterfaceOffsets, 64)))),
                new Branch(0x104, new Compare(Cond.Eq, Word(new Use(tables, 64)), iface), direct.Start, find.Start)]);
            direct.Statements.AddRange([new Define(0x110, second, Add(Add(Word(new Use(Other, 64)), Times16("shift", new Ir.Convert(ConvKind.SignExtend, new Load(Add(new Use(tables, 64), Expr.C(8, 64)), 32), 64))), Expr.C((ulong)layout.VtableMethodPointer(0), 64))), new Jump(0x118, ending.Start)]);
            find.Statements.AddRange([new Call(0x120, CallKind.Direct, Expr.C(Lookup, 64)) { Arguments = [new Use(Other, 64), iface, Expr.C(0, 32)], Sources = sources[..3], Results = [result], Defines = [new Variable(result, 51)] }, new Jump(0x128, ending.Start)]);
            ending.Statements.AddRange([new Phi(0x130, resolved, [second, new Variable(result, 51)]),
                new Call(0x134, CallKind.Indirect, Word(new Use(resolved, 64))) { Arguments = [new Use(Other, 64)], Sources = sources[..1], Results = [result], Defines = [new Variable(result, 52)] }, leaving]);
            MachineFunction.AddEdge(merge, check);
            MachineFunction.AddEdge(check, direct);
            MachineFunction.AddEdge(check, find);
            MachineFunction.AddEdge(direct, ending);
            MachineFunction.AddEdge(find, ending);
            blocks.AddRange([check, direct, find, ending]);
        }
        if (shape.Outside != Entrance.None) blocks.Add(outside);
        if (shape.Outside is Entrance.Loop or Entrance.Enclosing or Entrance.Handler || shape.Diverted) blocks.Add(away);
        if (shape.Outside is Entrance.Loop or Entrance.Enclosing)
        {
            // 合流之后绕回合流块（或再分派一次），或者离开。
            var returned = (Return)merge.Statements[^1];
            merge.Statements[^1] = new Branch(0x74, new Compare(Cond.Eq, new Use(joined, 64), Expr.C(0, 64)), shape.Outside == Entrance.Loop ? outside.Start : before.Start, away.Start);
            away.Statements[^1] = returned;
        }
        var function = new MachineFunction { Entry = 0, Range = new(0, 0x140, CodeRegion.Managed, default), Blocks = blocks };
        function.Renumber();
        if (shape.WholeTable)
        {
            var whole = new IdiomRewriter(facts).Run(function);
            return new(function, function.Blocks.SelectMany(b => b.Statements).OfType<Call>().Any(c => c.Op?.Kind == OpKind.InterfaceInvokeData), extra) { Rejected = string.Join("；", whole.Rejections.Where(r => r.Rule == "interface.lookup").Select(r => r.Reason).Distinct()), Errors = whole.Errors };
        }
        var state = new IdiomState(new IdiomRewriter(facts), function);
        var changed = state.InterfaceDispatch();
        return new(function, changed, extra);
    }

    /// <summary>
    /// 接连两次分派，返回折叠了几次。前一次之后合流一个寄存器：命中一臂是读出来的值，查找一臂是入参 <see cref="Index"/>；
    /// 后一次的命中一臂把它当实参，查找一臂传 second。
    /// </summary>
    private static int Twice(ProgramFacts facts, Variable second)
    {
        var (layout, registers, result) = (facts.RuntimeLayout, facts.Abi.Convention.IntegerArguments, facts.Abi.Convention.IntegerResults[0]);
        var next = 0;
        var blocks = new List<Block>();
        Variable Fresh() => new(Storage.Temp(500 + next++), 1);
        Block Make(ulong start)
        {
            var block = new Block(start) { End = start + 0x10 };
            blocks.Add(block);
            return block;
        }
        // 从 head 起分派一次，两臂合流到返回的块。
        Block Dispatch(Block head, ulong at, Variable fastIndex, Variable slowIndex, Variable? merged)
        {
            var (scan, step, hit, slow, merge) = (Make(at + 0x10), Make(at + 0x20), Make(at + 0x30), Make(at + 0x40), Make(at + 0x50));
            var (klass, count, table, i, following, entry, offset, near) = (Fresh(), Fresh(), Fresh(), Fresh(), Fresh(), Fresh(), Fresh(), Fresh());
            head.Statements.AddRange([new Define(at, klass, Word(new Use(Receiver, 64))), new Define(at, count, new Ir.Convert(ConvKind.ZeroExtend, new Load(Add(new Use(klass, 64), Expr.C(0x12a, 64)), 16), 64)),
                new Define(at, table, Word(Add(new Use(klass, 64), Expr.C((ulong)layout.ClassInterfaceOffsets, 64)))), new Branch(at + 8, new Compare(Cond.Eq, new Use(count, 64), Expr.C(0, 64)), slow.Start, scan.Start)]);
            scan.Statements.AddRange([new Phi(scan.Start, i, [new Variable(Storage.Temp(499), 0), following]), new Define(scan.Start, entry, Add(new Use(table, 64), Times16("shift", new Use(i, 64)))),
                new Branch(scan.Start + 8, new Compare(Cond.Eq, Word(new Use(entry, 64)), new Symbol(SymbolKind.Class, Wanted)), hit.Start, step.Start)]);
            step.Statements.AddRange([new Define(step.Start, following, Add(new Use(i, 64), Expr.C(1, 64))), new Branch(step.Start + 8, new Compare(Cond.Ult, new Use(following, 64), new Use(count, 64)), scan.Start, slow.Start)]);
            Expr Data(int extra) => Add(Add(new Use(klass, 64), Times16("shift", new Use(offset, 64))), Expr.C((ulong)(layout.VtableMethodPointer(0) + extra), 64));
            Call Through(ulong address, Expr target, Variable index, Expr info, int version) => new(address, CallKind.Indirect, target)
            {
                Arguments = [new Use(Receiver, 64), new Use(index, 64), info], Sources = [registers[0], registers[1], registers[2]], Results = [result], Defines = [new Variable(result, version)],
            };
            hit.Statements.AddRange([new Define(hit.Start, offset, new Ir.Convert(ConvKind.SignExtend, new Load(Add(new Use(entry, 64), Expr.C(8, 64)), 32), 64)),
                Through(hit.Start + 4, Word(Data(0)), fastIndex, Word(Data(layout.VirtualInvokeDataMethod)), next + 100), new Define(hit.Start + 6, near, Word(Add(new Use(Other, 64), Expr.C(8, 64)))), new Jump(hit.Start + 8, merge.Start)]);
            var data = new Variable(result, next + 200);
            slow.Statements.AddRange([new Call(slow.Start, CallKind.Direct, Expr.C(Lookup, 64))
            {
                Arguments = [new Use(Receiver, 64), new Symbol(SymbolKind.Class, Wanted), Expr.C(0, 32)], Sources = [registers[0], registers[1], registers[2]], Results = [result], Defines = [data],
            }, Through(slow.Start + 4, Word(new Use(data, 64)), slowIndex, Word(Add(new Use(data, 64), Expr.C((ulong)layout.VirtualInvokeDataMethod, 64))), next + 300), new Jump(slow.Start + 8, merge.Start)]);
            foreach (var (from, to) in new[] { (head, slow), (head, scan), (scan, hit), (scan, step), (step, scan), (step, slow), (slow, merge), (hit, merge) }) MachineFunction.AddEdge(from, to);
            if (merged is not null) merge.Statements.Add(new Phi(merge.Start, merged, [Index, near]));
            return merge;
        }
        var carried = new Variable(Storage.Gpr(24), 41);
        var first = Make(0);
        var last = Dispatch(Dispatch(first, 0, Index, Index, carried), 0x100, carried, second, null);
        last.Statements.Add(new Return(last.Start));
        var function = new MachineFunction { Entry = 0, Range = new(0, 0x200, CodeRegion.Managed, default), Blocks = blocks };
        function.Renumber();
        new IdiomState(new IdiomRewriter(facts), function).InterfaceDispatch();
        return function.Blocks.SelectMany(b => b.Statements).OfType<Call>().Count(c => c.Op?.Kind == OpKind.InterfaceInvokeData);
    }

    public static void Run(Assertions check)
    {
        foreach (var win64 in new[] { false, true })
        {
            var facts = Facts(win64);
            var platform = win64 ? "Win64" : "ARM64";
            void Joined(Shape shape, string name)
            {
                var folded = Run(facts, shape);
                var dispatch = folded.Dispatch;
                check.True(folded.Changed && folded.Calls.Count(c => c.Op?.Kind == OpKind.InterfaceInvokeData) == 1
                    && dispatch?.Target is Load { Address: Use { Variable: var data } } && folded.Calls.Any(c => c.Defines.Contains(data))
                    && dispatch.Arguments[1] == new Use(Index, 64) && dispatch.Arguments[3] is Unknown,
                    $"快慢两臂折成一次接口分派：{name} {platform}");
            }
            void Kept(Shape shape, string name)
            {
                var folded = Run(facts, shape);
                check.True(!folded.Changed && folded.Calls.All(c => c.Op is null), $"反例：{name}时不折叠 {platform}");
            }

            foreach (var scale in new[] { "shift", "double-by-8", "double-shift-3", "by-8-twice", "by-16" })
                Joined(new() { Scale = scale }, $"偏移乘 16 的写法 {scale}");
            // 前一次分派折掉之后，合流值只剩一个来源；后一次的实参对不对得上，要按化简之后的值判断。
            check.True(Twice(facts, second: Index) == 2, $"接连两次分派都折叠 {platform}");
            check.True(Twice(facts, second: OtherIndex) == 1, $"反例：后一次分派的实参经前一次的合流值传来，化简后与查找一臂不同 {platform}");
            Joined(new() { HitJump = false }, "命中臂的跳转另成一块");
            Joined(new() { SlowJump = true }, "慢臂的调用之后跟着跳转");
            Joined(new() { Slot = 3, HitSlot = 3 }, "非零槽号加在常量里");
            Joined(new() { Slot = 3, HitSlot = 3, SlotInOffset = true, Scale = "double-by-8" }, "非零槽号先加到接口偏移上");
            Joined(new() { Tail = true, Scale = "double-by-8" }, "两臂都是尾调用");
            // 槽号不是常量：几次调用的尾部合在一起时由各条路径带来；刚比较过相等的寄存器也可以拿来传。
            var (slot, stranger) = (new Variable(Storage.Gpr(25), 1), new Variable(Storage.Gpr(26), 1));
            object? Number(Folded folded) => folded.Calls.SingleOrDefault(c => c.Op?.Kind == OpKind.InterfaceInvokeData)?.Op!.Operand is ValueTuple<object?, int> { Item2: var number } ? number : null;
            var gathered = new Shape { SlotIn = slot, SlotInOffset = true, Chosen = (Expr.C(2, 32), Expr.C(5, 32)) };
            Joined(gathered, "槽号由两条路径带来");
            check.True(Number(Run(facts, gathered)) is InterfaceLookups.ChosenSlot, $"槽号由两条路径带来时先记成待定 {platform}");
            Kept(gathered with { Chosen = (Expr.C(2, 32), new Load(new Use(Other, 64), 32)) }, "有一条路径带来的槽号不是常量");
            Kept(gathered with { HitSlotIn = stranger }, "命中臂加的是另一个变量");
            var tested = new Shape { SlotIn = slot, SlotInOffset = true, Equal = 3 };
            Joined(tested, "传的是刚比较过相等的寄存器");
            check.True(Number(Run(facts, tested)) is 3, $"刚比较过相等的寄存器按那个常量取槽号 {platform}");
            Kept(tested with { Equal = null }, "槽号没有比较过");
            // 展开有深度上限：条件与偏移嵌套的深度不同，仍须认出是同一项。
            for (var copies = 1; copies <= 7; copies++) Joined(new() { Copies = copies }, $"接口表的地址经过 {copies} 次复制");

            // 走整张规则表：命中一臂算出的是别的槽、别的接收者，或传的是别的实参时，不是同一次分派，两次调用都原样留下。
            foreach (var (form, name) in new[]
            {
                (new Shape(), "两臂各自调用"), (new Shape { Tail = true }, "两臂都是尾调用"), (new Shape { Merged = true }, "两臂先合流虚表项地址"), (new Shape { Pointer = true }, "用逐项前移的指针扫描"),
                (new Shape { Diverted = true }, "命中臂之后还有别的分支"),
                (new Shape { Pointer = true, Merged = true }, "用逐项前移的指针扫描，两臂先合流虚表项地址"),
            })
            {
                Shape Whole(Shape shape) => shape with { WholeTable = true };
                foreach (var (same, what) in new[] { (form, "零号槽"), (form with { Slot = 3, HitSlot = 3 }, "三号槽"), (form with { Slot = 3, HitSlot = 3, SlotInOffset = true }, "槽号先加到偏移上") })
                    check.True(Run(facts, Whole(same)) is { Changed: true, Errors.Count: 0 } folded && folded.Calls.Count(c => c.Kind is CallKind.Indirect or CallKind.TailIndirect) == 1, $"整张规则表，{name}：{what}折成一次分派 {platform}");
                foreach (var (differing, what, reason) in new[]
                {
                    (form with { Slot = 3, HitSlot = 2 }, "槽号不同", "命中一臂取的是 2 号槽，查找的是 3 号槽"), (form with { Slot = 0, HitSlot = 2 }, "查找的是零号槽、命中的是二号槽", "命中一臂取的是 2 号槽，查找的是 0 号槽"),
                    (form with { Slot = 3, HitSlot = 2, SlotInOffset = true }, "加在偏移上的槽号不同", "命中一臂取的是 2 号槽，查找的是 3 号槽"),
                    (form with { HitReceiver = Other }, "接收者不同", "命中一臂用的是另一个对象的虚表"),
                    (form with { HitIndex = new Use(OtherIndex, 64) }, "实参不同", "命中一臂与查找一臂的写入、调用或常量不同"), (form with { HitIndex = Expr.C(1, 64), SlowIndex = Expr.C(2, 64) }, "常量实参不同", "命中一臂与查找一臂的写入、调用或常量不同"),
                })
                {
                    // 合流之后才调用时，实参只有一份；命中臂之后另有分支时，两臂没有直线走到同一处，不比实参。
                    if ((form.Merged || form.Diverted) && differing.HitIndex != form.HitIndex) continue;
                    var kept = Run(facts, Whole(differing));
                    // 接口表里的一项等于某个接口，不说明哪个对象是什么类：命中一臂不补类型转换。
                    check.True(!kept.Changed && kept.Rejected == reason && kept.Calls.All(c => c.Op?.Kind != OpKind.IsInst) && kept.Reaches(0x40) && (form.Merged || kept.Calls.Count(c => c.Kind is CallKind.Indirect or CallKind.TailIndirect) == 2),
                        $"反例：整张规则表，{name}：{what}时不折叠 {platform}：{kept.Rejected}");
                }
            }
            // 命中一臂的对象是合流值或从栈上读回，算不出来：不据此拒绝。
            foreach (var merged in new[] { false, true })
                check.True(Run(facts, new() { Merged = merged, Slot = 3, HitSlot = 3, HitClass = Word(Word(new FrameAddress(-0x20))) }).Changed, $"命中一臂的类从栈上读回时照常折叠 {platform}");

            // 实参取自 16 字节一个的结构体数组，下标数组又恰好在接口表的那个偏移处：不是虚表项。
            var picked = Word(Add(Add(new Use(OtherIndex, 64), Times16("shift", new Ir.Convert(ConvKind.SignExtend, new Load(Add(Word(Add(new Use(Other, 64), Expr.C((ulong)facts.RuntimeLayout.ClassInterfaceOffsets, 64))), Expr.C(0x20, 64)), 32), 64))), Expr.C(0x28, 64)));
            check.True(Run(facts, new() { HitIndex = picked, SlowIndex = picked }).Changed, $"实参取自结构体数组时照常折叠 {platform}");
            // 同一函数里另一处查找折叠成功之后，先前拒绝的原因仍在。
            foreach (var merged in new[] { false, true })
            {
                var both = Run(facts, new() { Merged = merged, Slot = 3, HitSlot = 2, Followed = true, WholeTable = true });
                check.True(both.Changed && both.Rejected == "命中一臂取的是 2 号槽，查找的是 3 号槽" && both.Calls.Count(c => c.Op?.Kind == OpKind.InterfaceInvokeData) == 1, $"另一处查找折叠之后，先前拒绝的原因仍在：{both.Rejected} {platform}");
                Kept(new() { Merged = merged, Carried = true }, "外层回边把扫描的下标带给开头的合流值");
            }

            foreach (var merged in new[] { false, true })
            {
                var enclosed = Run(facts, new() { Merged = merged, Looped = true });
                check.True(enclosed.Changed && !enclosed.Reaches(0x40) && enclosed.Phis.Any(p => p.Sources.Contains(new Variable(Storage.Temp(498), 0))), $"外层循环的回跳块直接回到扫描的开头时照常折叠，循环变量不变 {platform}");
                Kept(new() { Merged = merged, Reused = true }, "扫描块里的合流值在查找之后还要用");
                check.True(Run(facts, new() { Merged = merged, Headless = true }).Changed, $"扫描的开头就是循环头时照常折叠 {platform}");
                check.True(Run(facts, new() { Merged = merged, Headless = true, Outside = Entrance.Enclosing }).Changed, $"扫描的开头就是循环头，外面还有一层循环时照常折叠 {platform}");
                Kept(new() { Merged = merged, Headless = true, Reused = true }, "扫描的开头就是循环头，下标在查找之后还要用");
            }

            Kept(new() { Compared = Unrelated }, "扫描的接口与查找的接口不同");
            foreach (var (form, name) in new[]
            {
                (new Shape { InterfaceFirst = true }, "接口写在比较的左边"), (new Shape { Inverted = true }, "命中在不相等的落空一侧"), (new Shape { Bridged = true }, "进入命中臂之前另经过一个块"),
            })
            {
                Joined(form, name);
                Kept(form with { Compared = Unrelated }, $"{name}而扫描的接口不同");
            }
            var store = new Store(0x46, Add(new Use(Other, 64), Expr.C(16, 64)), Expr.C(1, 32));
            Kept(new() { BeforeHit = store }, "命中臂调用之前有写入");
            Kept(new() { AfterHit = store }, "命中臂调用之后还有写入");
            Kept(new() { AfterSlow = store }, "慢臂调用之后还有写入");
            foreach (var merged in new[] { false, true })
            {
                var name = merged ? "两臂先合流虚表项地址" : "两臂各自调用";
                Kept(new() { Merged = merged, WrongSide = true }, $"{name}：命中臂在接口不相同的一侧");
                // 没有比较接口就进入命中臂的那条边不能删。
                check.True(Run(facts, new() { Merged = merged, Unchecked = true }).Reaches(0x40), $"{name}：命中臂另有一条没有比较接口的入边时，那条路原样保留 {platform}");
                Kept(new() { Merged = merged, Compared = Unrelated }, $"{name}：扫描的是另一个接口");
            }
            foreach (var form in new[] { new Shape(), new() { InterfaceFirst = true }, new() { Inverted = true }, new() { Bridged = true }, new() { Slot = 3, HitSlot = 3, SlotInOffset = true } })
            {
                var once = Run(facts, form with { Merged = true });
                check.True(once.Changed && once.Calls.Count(c => c.Op?.Kind == OpKind.InterfaceInvokeData) == 1 && once.Dispatch is not null && once.Calls.Length == 2,
                    $"两臂先合流虚表项地址时折成一次接口查找 {platform}");
            }

            // 接口表须是接收者的类的那一张；逐项前移的指针从那张表出发同样成立。
            foreach (var merged in new[] { false, true })
            {
                var name = merged ? "两臂先合流虚表项地址" : "两臂各自调用";
                check.True(Run(facts, new() { Merged = merged, Pointer = true }).Changed, $"{name}：用逐项前移的指针扫描接口表 {platform}");
                Kept(new() { Merged = merged, TableOwner = Other }, $"{name}：接口表属于另一个对象的类");
                Kept(new() { Merged = merged, Pointer = true, TableOwner = Other }, $"{name}：扫描指针从另一个对象的接口表出发");
                Kept(new() { Merged = merged, Pointer = true, Restart = Other }, $"{name}：扫描指针在一条边上换成别的地址");
            }
            // 每步用两次前值的长链：展开不能按 2 的次方增长，超出上限的变量当作认不出来。
            Variable Step(int k) => new(Storage.Temp(900 + k), 1);
            Expansion Chain(int steps) => new(v => v.Storage.Index - 900 is >= 0 and var k && k <= steps && v.Storage.Bank == Bank.Temp
                ? k == 0 ? new Use(Other, 64) : new Binary(BinOp.Xor, new Use(Step(k - 1), 64), new Binary(BinOp.Shl, new Use(Step(k - 1), 64), Expr.C(13, 64), 64), 64) : null);
            check.True(!ExprMap.Walk(Chain(3).Of(new Use(Step(3), 64))).OfType<Use>().Any(u => u.Variable != Other), $"短链展开到底 {platform}");
            check.True(ExprMap.Walk(Chain(40).Of(new Use(Step(40), 64))).Count() <= 4 * Expansion.Limit, $"长链展开到上限为止，其余保留变量 {platform}");
            var looped = new Expansion(v => v == Step(0) ? new Use(Step(1), 64) : v == Step(1) ? new Use(Step(0), 64) : null);
            check.True(looped.Of(new Use(Step(0), 64)) is Use, $"定义成环时停下 {platform}");
            var clock = System.Diagnostics.Stopwatch.StartNew();
            Stmt[] Doubling(Expr seed) => [new Define(1, Step(0), seed), .. Enumerable.Range(1, 40).Select(k => new Define(1, Step(k),
                new Binary(BinOp.Xor, new Use(Step(k - 1), 64), new Binary(BinOp.Shl, new Use(Step(k - 1), 64), Expr.C(13, 64), 64), 64)))];
            var hashed = Run(facts, new() { Entry = Doubling(new Use(Other, 64)), HitIndex = new Use(Step(40), 64), SlowIndex = new Use(Step(40), 64) });
            check.True(hashed.Changed && hashed.Dispatch!.Arguments[1] == new Use(Step(40), 64), $"实参由四十步双用链算出时照常折叠 {platform}");
            check.True(Run(facts, new() { Merged = true, Entry = Doubling(new Use(Other, 64)), Extra = (Step(40), Step(39)) }).Changed && clock.Elapsed.TotalSeconds < 5, $"四十步双用链很快返回 {platform}");

            // 合流处取查找一臂的值；那里被破坏的寄存器不会有人读。
            var (left, right) = (new Variable(Storage.Gpr(24), 1), new Variable(Storage.Gpr(24), 2));
            foreach (var merged in new[] { false, true })
                foreach (var slowSide in new[] { left, right, new Variable(Storage.Gpr(24), -1) })
                {
                    var beside = Run(facts, new() { Merged = merged, Extra = (left, slowSide) });
                    check.True(beside.Changed && (slowSide.Version < 0 ? beside.Returned is Unknown : beside.Returned == new Use(slowSide, 64)) && !beside.Reaches(0x40), $"合流处另一个值取查找一臂的 {slowSide} {platform}");
                }

            // 合流块另有入边：这条入边带来的值原样保留。
            foreach (var merged in new[] { false, true })
            {
                var name = merged ? "两臂先合流虚表项地址" : "两臂各自调用";
                foreach (var (entrance, called, from) in new[]
                {
                    (Entrance.Before, false, "分派之前的分支"), (Entrance.Before, true, "分派之前的分支，中间另有一次调用"), (Entrance.Loop, true, "从合流块绕回来的回边"), (Entrance.Enclosing, true, "进入循环的边"),
                })
                {
                    var entered = Run(facts, new() { Merged = merged, Outside = entrance, CalledBefore = called, Extra = (left, left) });
                    var result = entered.Phis.SingleOrDefault(p => p.Sources.Contains(ForeignResult));
                    var beside = entered.Phis.SingleOrDefault(p => p.Target == entered.Extra);
                    var found = entered.Calls.SingleOrDefault(c => c.Op?.Kind == OpKind.InterfaceInvokeData)?.Defines[0];
                    check.True(entered.Changed && found is not null && result is not null && beside is not null && entered.Incoming(result, 0xa0) == ForeignResult && entered.Incoming(beside, 0xa0) == ForeignExtra
                        && entered.Incoming(result, 0x60) == (merged ? found : entered.Dispatch?.Defines[0]) && entered.Incoming(beside, 0x60) == left,
                        $"{name}：合流块另有入边来自{from}时照常折叠，各 φ 按入边保留 {platform}");
                }
                Kept(new() { Merged = merged, Outside = Entrance.Inside }, $"{name}：合流块的第三条入边来自两臂之间");
                check.True(Run(facts, new() { Merged = merged, Outside = Entrance.Handler }).Changed, $"{name}：合流块也由异常边进入 {platform}");
                check.True(Run(facts, new() { Merged = merged, Diverted = true }) is { Changed: true } diverted && !diverted.Reaches(0x40), $"{name}：命中臂之后还有别的分支 {platform}");
            }

            TailProof(check, facts, platform);
        }
    }

    /// <summary>两臂先合流虚表项的地址再尾跳转：倍数的几种写法同样成立，接收者与槽号仍须对上。</summary>
    private static void TailProof(Assertions check, ProgramFacts facts, string platform)
    {
        var layout = facts.RuntimeLayout;
        var convention = facts.Abi.Convention;
        bool Proven(string scale, ulong slot = 0, ulong hitSlot = 0, bool slotInOffset = false, Variable? receiver = null, bool twice = false, bool classLast = false)
        {
            var (head, slow, fast, merge) = (new Block(0) { End = 0x10 }, new Block(0x10) { End = 0x20 }, new Block(0x20) { End = 0x30 }, new Block(0x30) { End = 0x40 });
            var (found, near, data, offset) = (new Variable(convention.IntegerResults[0], 1), new Variable(Storage.Temp(1), 1), new Variable(Storage.Temp(2), 1), new Variable(Storage.Temp(3), 1));
            head.Statements.Add(new Branch(8, new Compare(Cond.Eq, new Use(Index, 64), Expr.C(0, 64)), slow.Start, fast.Start));
            slow.Statements.AddRange([new Call(0x10, CallKind.Direct, Expr.C(Lookup, 64))
            {
                Arguments = [new Use(Receiver, 64), new Symbol(SymbolKind.Class, Wanted), Expr.C(slot, 32)],
                Results = [convention.IntegerResults[0]], Defines = [found],
            }, new Jump(0x18, merge.Start)]);
            Expr raw = new Load(new Use(Other, 64), 32);
            if (slotInOffset) raw = new Binary(BinOp.Add, raw, Expr.C(hitSlot, 32), 32);
            var klass = Word(new Use(receiver ?? Receiver, 64));
            fast.Statements.AddRange([new Define(0x20, offset, new Ir.Convert(ConvKind.SignExtend, raw, 64)),
                new Define(0x24, near, classLast
                    ? Add(Add(Times16(scale, new Use(offset, 64)), Expr.C((ulong)(slotInOffset ? layout.ClassVtable : layout.VtableMethodPointer((int)hitSlot)), 64)), klass)
                    : Add(Add(twice ? Add(klass, klass) : klass, Times16(scale, new Use(offset, 64))),
                        Expr.C((ulong)(slotInOffset ? layout.ClassVtable : layout.VtableMethodPointer((int)hitSlot)), 64))),
                new Jump(0x28, merge.Start)]);
            merge.Statements.AddRange([new Phi(0x30, data, [found, near]), new Call(0x34, CallKind.TailIndirect, Word(new Use(data, 64)))
            {
                Arguments = [new Use(Receiver, 64), Word(Add(new Use(data, 64), Expr.C((ulong)layout.VirtualInvokeDataMethod, 64)))],
            }]);
            MachineFunction.AddEdge(head, slow);
            MachineFunction.AddEdge(head, fast);
            MachineFunction.AddEdge(slow, merge);
            MachineFunction.AddEdge(fast, merge);
            var function = new MachineFunction { Entry = 0, Range = new(0, 0x40, CodeRegion.Managed, default), Blocks = [head, slow, fast, merge] };
            function.Renumber();
            return InterfaceTailProof.Find(function, c => c.Target is Const { Value: Lookup }, layout, convention).Count == 1;
        }
        foreach (var scale in new[] { "shift", "double-by-8", "double-shift-3", "by-8-twice", "by-16" })
            check.True(Proven(scale) && Proven(scale, 3, 3) && Proven(scale, 3, 3, slotInOffset: true), $"接口尾跳转按同一倍数求值 {scale} {platform}");
        check.True(Proven("shift", classLast: true) && Proven("shift", 3, 3, classLast: true) && !Proven("shift", 3, 2, classLast: true), $"接口尾跳转的类指针排在最后同样成立，槽号仍须对上 {platform}");
        check.True(!Proven("double-by-4"), $"反例：接口尾跳转的倍数不是 16 {platform}");
        check.True(!Proven("double-by-8", 3, 2) && !Proven("double-by-8", 3, 2, slotInOffset: true) && !Proven("double-by-8", 0, 2, slotInOffset: true), $"反例：接口尾跳转的槽号不同 {platform}");
        check.True(!Proven("double-by-8", receiver: Other), $"反例：接口尾跳转的接收者不同 {platform}");
        check.True(!Proven("double-by-8", twice: true), $"反例：类指针加了两次 {platform}");
    }
}
