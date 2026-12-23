using System.Reflection;
using Cpp2CS.Facts;
using Cpp2CS.Idioms;
using Cpp2CS.Image;
using Cpp2CS.Ir;
using Cpp2CS.Machine.Flow;
using Cpp2CS.Machine.Ssa;

namespace Cpp2CS.Tests;

/// <summary>
/// 接口分派的快慢两臂各自做间接调用时折成一次：沿接口表扫描、命中取虚表项、没命中调用查找函数。
/// 只差一处就不是同一次分派的写法必须保持原样。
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
        /// <summary>槽号先加到 32 位的接口偏移上，再扩展、乘 16。</summary>
        public bool SlotInOffset { get; init; }
        public Variable HitReceiver { get; init; } = Receiver;
        public Expr HitIndex { get; init; } = new Use(Index, 64);
        public Expr SlowIndex { get; init; } = new Use(Index, 64);
        public ulong HitMethod { get; init; }
        public DefinitionRef Compared { get; init; } = Wanted;
        public Stmt? BeforeHit { get; init; }
        public Stmt? AfterHit { get; init; }
        public Stmt? AfterSlow { get; init; }
        /// <summary>合流处另一个 φ 在两臂上的来源。</summary>
        public (Variable Hit, Variable Slow)? Extra { get; init; }
        public bool Tail { get; init; }
        /// <summary>慢臂第四个寄存器里是从查找结果的这个偏移处读出的值，而不是被查找破坏的残值。</summary>
        public ulong? SlowResidue { get; init; }
        public Stmt[] Entry { get; init; } = [];
        /// <summary>命中臂的地址里多加的一项。</summary>
        public Expr? HitExtra { get; init; }
        /// <summary>命中臂第四个寄存器里是从虚表项的这个偏移处读出的值。</summary>
        public ulong? HitResidue { get; init; }
        /// <summary>命中臂的 MethodInfo 取自这个对象的类。</summary>
        public Variable? HitMethodOwner { get; init; }
        /// <summary>慢臂的 MethodInfo 不取自查找结果，而取自这个地址。</summary>
        public Variable? SlowMethodOwner { get; init; }
        /// <summary>命中臂的第四个实参放在另一个寄存器里。</summary>
        public bool OtherSource { get; init; }
        /// <summary>命中臂多带一个没有来源寄存器的实参。</summary>
        public bool MoreArguments { get; init; }
        /// <summary>接口写在比较的左边；条件写成不相等，命中在落空一侧；进入命中臂之前另经过一个块。</summary>
        public bool InterfaceFirst { get; init; }
        public bool Inverted { get; init; }
        public bool Bridged { get; init; }
        /// <summary>两臂先合流虚表项的地址，合流之后只调用一次。</summary>
        public bool Merged { get; init; }
        /// <summary>偏移离接口表项的距离；偏移取自另一张表；命中在条件不成立的一侧；接口表为空时也进入命中臂。</summary>
        public ulong OffsetAt { get; init; } = 8;
        public bool OtherTable { get; init; }
        /// <summary>偏移的读取地址里多加的一项；偏移按 64 位读取。</summary>
        public Expr? OffsetExtra { get; init; }
        public bool WideOffset { get; init; }
        /// <summary>接口表的地址经过几次复制才用到。</summary>
        public int Copies { get; init; }
        /// <summary>接口表所属的对象；用逐项前移的指针扫描，指针从这个对象的表出发，或另有一条边给出别的表。</summary>
        public Variable TableOwner { get; init; } = Receiver;
        public bool Pointer { get; init; }
        public Variable? Restart { get; init; }
        /// <summary>两臂调用时的栈指针。</summary>
        public (long Hit, long Slow)? Stack { get; init; }
        /// <summary>合流处的另一个 φ 不返回，只作之后一次间接调用的实参；Residue 表示那个寄存器只是残值。</summary>
        public bool ExtraPassed { get; init; }
        public bool Residue { get; init; }
        public bool WrongSide { get; init; }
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

    private sealed class Folded(MachineFunction function, HashSet<Block> removed, bool changed, Variable extra)
    {
        /// <summary>合流处的 φ 在一条入边上的来源；块按地址指定。</summary>
        public Variable? Incoming(Phi phi, ulong from)
        {
            var merge = function.Blocks.Single(b => b.Statements.Contains(phi));
            return merge.Predecessors.FindIndex(b => b.Start == from) is >= 0 and var i && phi.Sources.Length == merge.Predecessors.Count ? phi.Sources[i] : null;
        }
        public bool Changed => changed;
        public Variable Extra => extra;
        public Call[] Calls => function.Blocks.Where(b => !removed.Contains(b)).SelectMany(b => b.Statements).OfType<Call>().ToArray();
        public Phi[] Phis => function.Blocks.Where(b => !removed.Contains(b)).SelectMany(b => b.Statements).OfType<Phi>().ToArray();
        public Call? Dispatch => Calls.Where(c => c.Kind is CallKind.Indirect or CallKind.TailIndirect && c.Address != 0x73).ToArray() is [var one] ? one : null;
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
        before.Statements.Add(new Jump(0xb8, head.Start));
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
        var hitClass = shape.HitReceiver == Receiver ? new Use(klass, 64) : Word(new Use(shape.HitReceiver, 64));
        var offsetAt = Add(shape.OtherTable ? Add(new Use(Other, 64), Times16("shift", new Use(i, 64))) : new Use(entryAt, 64), Expr.C(shape.OffsetAt, 64));
        Expr raw = new Load(shape.OffsetExtra is { } beside ? Add(offsetAt, beside) : offsetAt, shape.WideOffset ? 64 : 32);
        if (shape.SlotInOffset) raw = new Binary(BinOp.Add, raw, Expr.C(shape.HitSlot, 32), 32);
        if (shape.HitExtra is { } more) hitClass = Add(hitClass, more);
        Expr Data(int extra, Expr? owner = null) => Add(Add(owner ?? hitClass, Times16(shape.Scale, new Use(offset, 64))),
            Expr.C((ulong)(shape.SlotInOffset ? layout.ClassVtable : layout.VtableMethodPointer((int)shape.HitSlot)) + (ulong)extra, 64));
        if (shape.BeforeHit is not null) hit.Statements.Add(shape.BeforeHit);
        hit.Statements.Add(new Define(0x42, offset, shape.WideOffset ? raw : new Ir.Convert(ConvKind.SignExtend, raw, 64)));
        var fast = new Call(0x44, kind, Word(Data(0)))
        {
            // 第四个寄存器是计算接口偏移留下的残值。
            Arguments = [new Use(shape.HitReceiver, 64), shape.HitIndex, Word(Data(layout.VirtualInvokeDataMethod + (int)shape.HitMethod, shape.HitMethodOwner is { } from ? Word(new Use(from, 64)) : null)),
                shape.HitResidue is { } field ? Word(Data((int)field)) : new Use(offset, 64)],
            Sources = shape.OtherSource ? [.. sources[..3], Storage.Gpr(27)] : sources, Results = results, Defines = results.Select(r => new Variable(r, 31)).ToArray(),
        };
        if (shape.Stack is var (hitStack, _)) fast = fast with { StackPointer = new FrameAddress(hitStack) };
        if (shape.MoreArguments) fast = fast with { Arguments = [.. fast.Arguments, Expr.C(0, 64)] };
        hit.Statements.Add(fast);
        if (shape.AfterHit is not null) hit.Statements.Add(shape.AfterHit);

        var data = new Variable(result, 21);
        slow.Statements.Add(new Call(0x60, CallKind.Direct, Expr.C(Lookup, 64))
        {
            Arguments = [new Use(Receiver, 64), iface, Expr.C(shape.Slot, 32)], Sources = sources[..3], Results = [result], Defines = [data],
        });
        var fallback = new Call(0x64, kind, Word(new Use(data, 64)))
        {
            Arguments = [new Use(Receiver, 64), shape.SlowIndex, Word(Add(new Use(shape.SlowMethodOwner ?? data, 64), Expr.C((ulong)layout.VirtualInvokeDataMethod, 64))),
                shape.SlowResidue is { } residue ? Word(residue == 0 ? new Use(data, 64) : Add(new Use(data, 64), Expr.C(residue, 64))) : new Unknown("被调用破坏", 64)],
            Sources = sources, Results = results, Defines = results.Select(r => new Variable(r, 22)).ToArray(),
        };
        if (shape.Stack is var (_, slowStack)) fallback = fallback with { StackPointer = new FrameAddress(slowStack) };
        slow.Statements.Add(fallback);
        if (shape.AfterSlow is not null) slow.Statements.Add(shape.AfterSlow);

        var (joined, extra) = (new Variable(result, 41), new Variable(Storage.Gpr(24), 41));
        var blocks = new List<Block> { entry, before, head, scan, step, hit };
        if (far || shape.Outside == Entrance.Enclosing) MachineFunction.AddEdge(entry, outside);
        if (shape.Outside != Entrance.Enclosing) MachineFunction.AddEdge(entry, before);
        MachineFunction.AddEdge(before, head);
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
            merge.Statements.Add(new Return(0x74) { Pieces = [new(0, new Use(joined, 64)), .. shape.Extra is null || shape.ExtraPassed ? Array.Empty<ReturnPiece>() : [new(8, new Use(extra, 64))]] });
            if (shape.ExtraPassed)
                merge.Statements.Insert(merge.Statements.Count - 1, new Call(0x73, CallKind.Indirect, Word(new Use(Other, 64)))
                {
                    Arguments = [new Use(Other, 64), new Use(extra, 64)], Sources = sources[..2], Residual = shape.Residue ? [sources[1]] : [],
                });
        }
        if (shape.Merged)
        {
            // 去掉两臂各自的调用，合流后按虚表项的地址调用一次。
            var (near, pointer) = (Fresh(), Fresh());
            hit.Statements[hit.Statements.IndexOf(fast)] = new Define(0x44, near, Data(0));
            slow.Statements.Remove(fallback);
            merge.Statements[0] = new Phi(0x70, pointer, Incoming(data, near, ForeignResult));
            merge.Statements.Insert(shape.Extra is null ? 1 : 2, new Call(0x72, CallKind.Indirect, Word(new Use(pointer, 64)))
            {
                Arguments = [new Use(Receiver, 64), new Use(Index, 64), Word(Add(new Use(pointer, 64), Expr.C((ulong)layout.VirtualInvokeDataMethod, 64)))],
                Sources = sources[..3], Results = results, Defines = [joined],
            });
        }
        Variable[] Incoming(Variable fromSlow, Variable fromHit, Variable foreign) => [.. merge.Predecessors.Select(b => b == slow ? fromSlow : b == outside ? foreign : fromHit)];
        blocks.Add(slow);
        if (!shape.Tail) blocks.Add(merge);
        if (shape.Outside != Entrance.None) blocks.Add(outside);
        if (shape.Outside is Entrance.Loop or Entrance.Enclosing or Entrance.Handler || shape.Diverted) blocks.Add(away);
        if (shape.Outside is Entrance.Loop or Entrance.Enclosing)
        {
            // 合流之后绕回合流块（或再分派一次），或者离开。
            var returned = (Return)merge.Statements[^1];
            merge.Statements[^1] = new Branch(0x74, new Compare(Cond.Eq, new Use(joined, 64), Expr.C(0, 64)), shape.Outside == Entrance.Loop ? outside.Start : before.Start, away.Start);
            away.Statements[^1] = returned;
        }
        var function = new MachineFunction { Entry = 0, Range = new(0, 0xe0, CodeRegion.Managed, default), Blocks = blocks };
        function.Renumber();
        var state = new IdiomState(new IdiomRewriter(facts), function);
        var changed = state.InterfaceDispatch();
        return new(function, state.removed, changed, extra);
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
            Joined(new() { HitJump = false }, "命中臂的跳转另成一块");
            Joined(new() { SlowJump = true }, "慢臂的调用之后跟着跳转");
            Joined(new() { Slot = 3, HitSlot = 3 }, "非零槽号加在常量里");
            Joined(new() { Slot = 3, HitSlot = 3, SlotInOffset = true, Scale = "double-by-8" }, "非零槽号先加到接口偏移上");
            Joined(new() { Tail = true, Scale = "double-by-8" }, "两臂都是尾调用");
            // 展开有深度上限：条件与偏移嵌套的深度不同，仍须认出是同一项。
            for (var copies = 1; copies <= 7; copies++) Joined(new() { Copies = copies }, $"接口表的地址经过 {copies} 次复制");

            Kept(new() { Scale = "double-by-4" }, "接口偏移的倍数不是 16");
            Kept(new() { Slot = 3, HitSlot = 2 }, "槽号不同");
            Kept(new() { Slot = 3, HitSlot = 2, SlotInOffset = true }, "加在接口偏移上的槽号不同");
            Kept(new() { Slot = 0, HitSlot = 2, SlotInOffset = true }, "慢臂是零号槽、快臂在接口偏移上加了槽号");
            Kept(new() { HitReceiver = Other }, "接收者不同");
            Kept(new() { HitIndex = new Use(OtherIndex, 64) }, "实参不同");
            Kept(new() { Tail = true, HitIndex = new Use(OtherIndex, 64) }, "尾调用的实参不同");
            Kept(new() { HitMethod = 16 }, "MethodInfo 取自另一个虚表项");
            // 慢臂把方法指针读进寄存器再跳转，之后它只是残留，快臂在同一寄存器里可以是别的值；MethodInfo 是真正的实参。
            foreach (var tail in new[] { false, true })
            {
                var leftover = Run(facts, new() { SlowResidue = 0, Tail = tail });
                check.True(leftover.Changed && leftover.Dispatch?.Arguments.Length == 4, $"慢臂里残留的方法指针不是实参{(tail ? "（尾调用）" : "")} {platform}");
                Kept(new() { SlowResidue = (ulong)facts.RuntimeLayout.VirtualInvokeDataMethod, Tail = tail }, $"两臂的 MethodInfo 不同{(tail ? "（尾调用）" : "")}");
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
            Kept(new() { HitExtra = new Use(Other, 64) }, "命中臂的地址多加了一项");
            Kept(new() { HitExtra = Word(new Use(Receiver, 64)) }, "命中臂的地址里类指针加了两次");
            Kept(new() { HitMethodOwner = Other }, "MethodInfo 取自另一个对象的类");
            Kept(new() { SlowMethodOwner = Other }, "慢臂的 MethodInfo 不取自查找结果");
            Kept(new() { SlowResidue = 16, HitResidue = 16 }, "两臂都读到虚表项之外");
            Kept(new() { OtherSource = true }, "两臂的实参放在不同的寄存器里");
            Kept(new() { MoreArguments = true }, "两臂的实参个数不同");
            var store = new Store(0x46, Add(new Use(Other, 64), Expr.C(16, 64)), Expr.C(1, 32));
            Kept(new() { BeforeHit = store }, "命中臂调用之前有写入");
            Kept(new() { AfterHit = store }, "命中臂调用之后还有写入");
            Kept(new() { AfterSlow = store }, "慢臂调用之后还有写入");
            Kept(new() { AfterHit = new Define(0x46, new(Storage.Gpr(25), 1), Expr.C(1, 64)) }, "命中臂调用之后还有别的计算");
            Kept(new() { AfterSlow = new Define(0x46, new(Storage.Gpr(25), 1), Expr.C(1, 64)) }, "慢臂调用之后还有别的计算");

            foreach (var merged in new[] { false, true })
            {
                var name = merged ? "两臂先合流虚表项地址" : "两臂各自调用";
                Kept(new() { Merged = merged, OffsetAt = 24 }, $"{name}：偏移取自接口表的下一项");
                Kept(new() { Merged = merged, OtherTable = true }, $"{name}：偏移取自另一张表的同一下标");
                Kept(new() { Merged = merged, OffsetExtra = new Use(Other, 64) }, $"{name}：偏移的读取地址多加了一项");
                Kept(new() { Merged = merged, WideOffset = true }, $"{name}：偏移按 64 位读取");
                Kept(new() { Merged = merged, WrongSide = true }, $"{name}：命中臂在接口不相同的一侧");
                Kept(new() { Merged = merged, Unchecked = true }, $"{name}：命中臂另有一条没有比较接口的入边");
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
            check.True(Run(facts, new() { Stack = (-0x40, -0x40) }).Dispatch is { StackPointer: FrameAddress { Offset: -0x40 } }, $"两臂的栈指针相同时照常折叠 {platform}");
            Kept(new() { Stack = (-0x40, -0x50) }, "两臂的栈指针不同");
            Kept(new() { Tail = true, Stack = (-0x40, -0x50) }, "尾调用的栈指针不同");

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
            check.True(!Run(facts, new() { Merged = true, Entry = Doubling(new Use(Other, 64)), Extra = (Step(40), Step(39)) }).Changed && clock.Elapsed.TotalSeconds < 5, $"四十步双用链很快返回 {platform}");

            var (left, right) = (new Variable(Storage.Gpr(24), 1), new Variable(Storage.Gpr(24), 2));
            foreach (var merged in new[] { false, true })
            {
                Kept(new() { Merged = merged, Extra = (left, right), ExtraPassed = true }, "合流处两臂不同的值只作之后一次间接调用的实参");
                check.True(Run(facts, new() { Merged = merged, Extra = (left, right), ExtraPassed = true, Residue = true }).Changed, $"之后那次调用的寄存器只是残值时不算使用 {platform}");
            }
            Kept(new() { Merged = true, Extra = (left, right) }, "先合流虚表项地址时，合流处另一个值在两臂上不同");
            foreach (var slowSide in new[] { left, new Variable(Storage.Gpr(24), -1) })
            {
                var beside = Run(facts, new() { Merged = true, Extra = (left, slowSide) });
                check.True(beside.Changed && beside.Phis.Single(p => p.Target == beside.Extra).Sources.Last() == left, $"先合流虚表项地址时，两臂上相同或被破坏的值照常合流 {platform}");
            }
            Kept(new() { Extra = (left, right) }, "合流处另一个值在两臂上不同");
            var same = Run(facts, new() { Extra = (left, left) });
            check.True(same.Changed && same.Phis.Single(p => p.Target == same.Extra).Sources.Last() == left, $"两臂上相同的值照常合流 {platform}");
            var clobbered = Run(facts, new() { Extra = (left, new(Storage.Gpr(24), -1)) });
            check.True(clobbered.Changed && clobbered.Phis.Single(p => p.Target == clobbered.Extra).Sources.Last() == left, $"慢臂上被破坏的寄存器取快臂的值 {platform}");

            // 合流块另有入边：分派头取两臂的共同支配者，不是合流块的直接支配者；这条入边带来的值原样保留。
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
                        && entered.Incoming(result, 0x10) == (merged ? found : entered.Dispatch?.Defines[0]) && entered.Incoming(beside, 0x10) == left,
                        $"{name}：合流块另有入边来自{from}时照常折叠，各 φ 按入边保留 {platform}");
                    Kept(new() { Merged = merged, Outside = entrance, CalledBefore = called, Extra = (left, right) }, $"{name}：合流块另有入边来自{from}，另一个值在两臂上不同");
                    Kept(new() { Merged = merged, Outside = entrance, CalledBefore = called, Diverted = true }, $"{name}：合流块另有入边来自{from}，命中臂之后还有别的分支");
                }
                Kept(new() { Merged = merged, Outside = Entrance.Inside }, $"{name}：合流块的第三条入边来自两臂之间");
                Kept(new() { Merged = merged, Outside = Entrance.Handler }, $"{name}：合流块也由异常边进入");
                Kept(new() { Merged = merged, Diverted = true }, $"{name}：命中臂之后还有别的分支");
            }

            // 实参在区域之外读出，之后那个字段又被改写：分派处仍用读出的值，不重新读取。
            var saved = new Variable(Storage.Gpr(26), 1);
            var field = Add(new Use(Other, 64), Expr.C(0x20, 64));
            var early = Run(facts, new()
            {
                Entry = [new Define(1, saved, Word(field)), new Store(2, field, Expr.C(0, 64))], HitIndex = new Use(saved, 64), SlowIndex = new Use(saved, 64),
            });
            check.True(early.Changed && early.Dispatch!.Arguments[1] == new Use(saved, 64), $"区域之外读出的实参不在分派处重新读取 {platform}");
            var reread = new Variable(Storage.Gpr(26), 2);
            Kept(new()
            {
                Entry = [new Define(1, saved, Word(field)), new Store(2, field, Expr.C(0, 64)), new Define(3, reread, Word(field))],
                HitIndex = new Use(saved, 64), SlowIndex = new Use(reread, 64),
            }, "实参是同一字段在改写前后的两次读取");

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
