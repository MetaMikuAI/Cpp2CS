using System.Numerics;
using Cpp2CS.Ir;
using Cpp2CS.Machine.Flow;
using Cpp2CS.Machine.Ssa;
using Cpp2CS.Recovery.Calls;
using Cpp2CS.Recovery.Memory;

namespace Cpp2CS.Tests;

/// <summary>
/// 内存提升前后各执行一遍，比较写到帧外的内容、各次调用读到的内容与返回值。程序随机生成：几个局部先后共用同一段栈，有分支、循环、
/// 异常处理块、经 ref 与结果缓冲区的读写、交了出去的地址，以及经合流得到的地址。原来读到的是没有写过的字节时不比较。
/// </summary>
internal static class PromotionEquivalence
{
    private const long Heap = 1L << 40, Buffer = 1L << 41, Incoming = 96;
    private static readonly Storage Out = Storage.Gpr(9), Result = Storage.Gpr(8);

    /// <summary>值与其中没有定义的位；Holes 是提升之后明说不知道的那些，会留成洞。</summary>
    private readonly record struct Value(BigInteger Bits, BigInteger Undefined, int Width)
    {
        public BigInteger Holes { get; init; }
        public static BigInteger Mask(int width) => (BigInteger.One << width) - 1;
        public static Value Of(BigInteger bits, int width) => new(bits & Mask(width), 0, width);
        public static Value None(int width) => new(0, Mask(width), width);
        public static Value Hole(int width) => None(width) with { Holes = Mask(width) };
        public Value Slice(int low, int width) => new(Bits >> low & Mask(width), low >= Width ? Mask(width) : Undefined >> low & Mask(width), width) { Holes = Holes >> low & Mask(width) };
        public Value With(Value part, int low)
        {
            var hole = ~(Mask(part.Width) << low);
            return new((Bits & hole | part.Bits << low) & Mask(Width), (Undefined & hole | part.Undefined << low) & Mask(Width), Width) { Holes = (Holes & hole | part.Holes << low) & Mask(Width) };
        }
        public long Address => (long)(ulong)Bits;
        public override string ToString() => Undefined.IsZero ? $"{Bits:x}" : $"{Bits:x}?{Undefined:x}";
    }

    private sealed record Observation(string What, Value Value);

    /// <summary>Signature 为空表示目标不明：各个实参都可能是地址，调用之后也可能还留着。</summary>
    private sealed record Callee(MachineSignature? Signature, bool Keeps);

    /// <summary>调用做什么只取决于它是哪一处的第几次执行，两边相同。</summary>
    private static ulong Roll(ulong seed, params ulong[] parts)
    {
        var z = seed;
        foreach (var part in parts)
        {
            z = (z ^ part) + 0x9E3779B97F4A7C15UL;
            z = (z ^ (z >> 30)) * 0xBF58476D1CE4E5B9UL;
            z = (z ^ (z >> 27)) * 0x94D049BB133111EBUL;
            z ^= z >> 31;
        }
        return z;
    }

    private sealed class Execution(MachineFunction function, Func<Call, Callee> callees, Func<long, int> extent, MemoryLayout? layout, IManagedAbi abi, ulong seed, bool buffered)
    {
        private readonly Dictionary<long, Value> memory = [];
        private readonly Dictionary<Variable, Value> variables = [];
        private readonly Dictionary<ulong, ulong> counts = [];
        private readonly List<(long Start, int Size, bool Vague)> kept = [];
        public List<Observation> Seen { get; } = [];
        public string? Stuck { get; private set; }

        /// <summary>进入时已经有内容：帧外的内存，调用方放在返回地址之上的实参。</summary>
        private static bool Entering(long address) => address is >= 0 and < Incoming or >= Heap / 2 and < Buffer / 2;

        private Value Read(long address, int bytes)
        {
            var value = Value.None(bytes * 8);
            for (var i = 0; i < bytes; i++)
                if (memory.TryGetValue(address + i, out var known)) value = value.With(known, i * 8);
                else if (Entering(address + i)) value = value.With(Value.Of((byte)Roll(seed, (ulong)(address + i)), 8), i * 8);
            return value;
        }

        private void Write(long address, Value value)
        {
            for (var i = 0; i < value.Width / 8; i++) memory[address + i] = value.Slice(i * 8, 8);
        }

        private Value Eval(Expr expression)
        {
            switch (expression)
            {
                case Const c: return Value.Of(c.Value, c.Width);
                case FrameAddress f: return Value.Of((ulong)f.Offset, 64);
                case Entry e: return Known(e.Storage, e.Width);
                case Use { Variable: { Version: 0, Storage.Bank: not Bank.Local } } u: return Known(u.Variable.Storage, u.Width);
                case Use { Variable.Version: 0 } u when layout?.Of(u.Variable.Storage) is { } cell:
                    {
                        var entered = Value.None(cell.Size * 8);
                        for (var i = 0; i < cell.Size; i++) if (cell.Space == LocalSpace.Frame && Entering(cell.Start + i)) entered = entered.With(Value.Of((byte)Roll(seed, (ulong)(cell.Start + i)), 8), i * 8);
                        return entered.Slice(0, u.Width);
                    }
                case Use u: return variables.TryGetValue(u.Variable, out var held) ? held.Slice(0, u.Width) : Value.None(u.Width);
                case Unknown: return Value.Hole(expression.Width);
                case Load l: return Read(Eval(l.Address).Address, l.Width / 8);
                case Extract x: return Eval(x.Operand).Slice(x.Low, x.Width);
                case Insert i: return Eval(i.Base).With(Eval(i.Value), i.Low);
                case Ir.Convert { Kind: ConvKind.ZeroExtend } z: return Value.Of(0, z.Width).With(Eval(z.Operand), 0);
                case Ir.Convert { Kind: ConvKind.Truncate or ConvKind.Bitcast } t: return Eval(t.Operand).Slice(0, t.Width);
                case Select s: return Eval(s.Condition).Bits.IsZero ? Eval(s.False) : Eval(s.True);
                case Compare { Cond: Cond.Eq or Cond.Ne } c: return Value.Of(Eval(c.Left).Bits == Eval(c.Right).Bits == (c.Cond == Cond.Eq) ? 1 : 0, 1);
                case Binary b:
                    {
                        var (left, right) = (Eval(b.Left), Eval(b.Right));
                        if (b.Op == BinOp.Shl && b.Right is Const by) return Value.Of(0, b.Width).With(left.Slice(0, Math.Max(0, b.Width - (int)by.Value)), (int)by.Value);
                        if (b.Op == BinOp.LShr && b.Right is Const down) return Value.Of(0, b.Width).With(left.Slice((int)down.Value, Math.Max(0, b.Width - (int)down.Value)), 0);
                        if (b.Op == BinOp.Or) return new(left.Bits | right.Bits, left.Undefined | right.Undefined, b.Width) { Holes = left.Holes | right.Holes };
                        if (b.Op == BinOp.And && b.Right is Const mask) return new(left.Bits & mask.Value, left.Undefined & mask.Value, b.Width) { Holes = left.Holes & mask.Value };
                        if (!left.Undefined.IsZero || !right.Undefined.IsZero) return (left.Holes | right.Holes).IsZero ? Value.None(b.Width) : Value.Hole(b.Width);
                        if (b.Op == BinOp.Add) return Value.Of(left.Bits + right.Bits, b.Width);
                        if (b.Op == BinOp.Sub) return Value.Of(left.Bits + (BigInteger.One << b.Width) - right.Bits, b.Width);
                        break;
                    }
            }
            Stuck ??= $"不会求值 {expression}";
            return Value.None(expression.Width);
        }

        private Value Known(Storage storage, int width) => storage == Out ? Value.Of(Heap, width) : storage == Result ? Value.Of(Buffer, width) : Value.Of(Roll(seed, 77, (ulong)storage.Index), 64).Slice(0, Math.Min(width, 64)) is var low && width <= 64 ? low : Value.Of(Roll(seed, 78, (ulong)storage.Index), width);

        public void Go()
        {
            var (block, from) = (function.EntryBlock, (Block?)null);
            for (var steps = 0; steps < 120; steps++)
            {
                var edge = from is null ? 0 : block.Predecessors.IndexOf(from);
                var merged = block.Statements.OfType<Phi>().Select(p => (p.Target, Value: p.Sources[edge] is { Version: >= 0 } source ? Eval(new Use(source, source.Width)) : Value.Hole(p.Target.Width))).ToArray();
                foreach (var (target, value) in merged) variables[target] = value;
                var thrown = false;
                Block? next = null;
                foreach (var statement in block.Statements)
                {
                    if (Stuck is not null) return;
                    switch (statement)
                    {
                        case Phi or Nop: break;
                        case Define d: variables[d.Target] = Eval(d.Value); break;
                        case Store s:
                            {
                                var (address, value) = (Eval(s.Target).Address, Eval(s.Value));
                                if (address >= Heap / 2 && address < Buffer / 2) Seen.Add(new($"写 {address - Heap:x}", value));
                                Write(address, value);
                                // 帧地址存进了帧外：之后谁都可能经它访问那个局部。
                                if (address >= Heap / 2 && s.Value.Width == 64 && value.Undefined.IsZero && extent(value.Address) is > 0 and var reached) kept.Add((value.Address, reached, true));
                                break;
                            }
                        case Call c: thrown = Invoke(c, block.Handler is not null && ReferenceEquals(c, block.Statements[^1])); break;
                        case Jump j: next = block.NormalSuccessors.Single(b => b.Start == j.Target); break;
                        case Branch b: next = block.NormalSuccessors.First(n => n.Start == (Eval(b.Condition).Bits.IsZero ? b.Fallthrough : b.Target)); break;
                        case Return r:
                            if (!buffered) return;
                            if (r.Pieces.Length == 0) Seen.Add(new("返回", Read(Buffer, 16)));
                            else
                            {
                                var whole = Value.None(128);
                                foreach (var piece in r.Pieces) whole = whole.With(Eval(piece.Value), piece.Offset * 8);
                                Seen.Add(new("返回", whole));
                            }
                            return;
                        default: Stuck ??= $"不会执行 {statement}"; return;
                    }
                }
                if (block.Statements.Count == 0 && block.Successors.Count == 0) return;
                next ??= thrown ? block.Handler! : block.NormalSuccessors.Single();
                if (thrown) next = block.Handler!;
                (from, block) = (block, next);
            }
        }

        /// <summary>执行一次调用；返回真表示它抛出了。</summary>
        private bool Invoke(Call call, bool protectedCall)
        {
            var count = counts[call.Address] = counts.GetValueOrDefault(call.Address) + 1;
            ulong Dice(params ulong[] parts) => Roll(seed, [call.Address, count, .. parts]);
            var callee = callees(call);
            var values = callee.Signature?.Indirections.ToArray() ?? [];
            var arguments = call.Arguments.Select(Eval).ToArray();
            Value Argument(Storage source) => arguments[call.ArgumentIndex(source)];
            if (callee.Signature is null) kept.AddRange(arguments.Select(a => (a.Address, extent(a.Address), true)).Where(a => a.Item2 > 0));
            if (callee.Signature?.MethodInfo is { } hidden) Seen.Add(new($"调用 {call.Address:x} 的隐藏实参", Argument(hidden.Register)));
            var throws = protectedCall && Dice(1) % 3 == 0;
            var content = call.Memory.Select(m => m.Cell).Distinct().ToDictionary(c => c, c => call.ArgumentIndex(c) is >= 0 and var at ? arguments[at] : Value.None(c.Width));
            foreach (var value in values)
            {
                if ((value.Access & MemoryAccess.Read) == 0) continue;
                var read = Read(Argument(value.Pieces[0].Register).Address, value.Size);
                foreach (var access in call.Memory.Where(m => !m.Write && m.Value == value.Index)) read = read.With(content[access.Cell].Slice(access.CellBit, access.Width), access.ValueBit);
                Seen.Add(new($"调用 {call.Address:x} 读第 {value.Index} 个", read));
            }
            // 早先交出去的地址，这次调用也可能经它读写。
            foreach (var (start, size, vague) in kept)
            {
                Seen.Add(new($"调用 {call.Address:x} 经留着的地址读{(vague ? "，说不清范围" : "")}", Read(start, size)));
                for (var i = 0; i < size; i += 4) if (Dice(5, (ulong)i) % 3 == 0) Write(start + i, Value.Of((uint)Dice(6, (ulong)i), 32));
            }
            foreach (var value in values)
            {
                if ((value.Access & MemoryAccess.Write) == 0) continue;
                var pointer = Argument(value.Pieces[0].Register).Address;
                for (var i = 0; i < value.Size; i += 4)
                {
                    // 只写的一定写满；又读又写的不一定都写；抛出时写到哪里都有可能。
                    if ((throws || (value.Access & MemoryAccess.Read) != 0) && Dice(2, (ulong)value.Index, (ulong)i) % 3 == 0) continue;
                    var part = Value.Of((uint)Dice(3, (ulong)value.Index, (ulong)i), 32);
                    if (call.Memory.FirstOrDefault(m => m.Write && m.Value == value.Index && m.ValueBit <= i * 8 && i * 8 < m.ValueBit + m.Width) is { } access) content[access.Cell] = content[access.Cell].With(part, access.CellBit + i * 8 - access.ValueBit);
                    else Write(pointer + i, part);
                }
                // 抛出时没有返回，地址也就没有带出来。
                if (callee.Keeps && !throws) kept.Add((pointer, value.Size, false));
            }
            for (var i = 0; i < call.Defines.Length; i++)
            {
                if (call.Defines[i] is not { } target) continue;
                // 单元写成 ref 传出去的那个局部，抛出时里面是被调方留下的内容；寄存器里的结果没有定义。
                if (content.TryGetValue(target.Storage, out var cell)) variables[target] = cell;
                else if (throws) variables[target] = Value.None(target.Width);
                else if (callee.Signature?.Return is { Transfer: Transfer.ResultBuffer } returned && abi.Convention.ResultBufferReturnedInIntegerResult) variables[target] = Argument(returned.Pieces[0].Register);
                else if (callee.Signature?.Return is { Type: ByRefRef }) variables[target] = Argument(callee.Signature.Arguments[0].Pieces[0].Register);
                else variables[target] = Value.Of(Dice(4), 64);
            }
            return throws;
        }
    }

    private sealed class Maker(int seed, IManagedAbi abi, ManagedTypes types)
    {
        private readonly Random random = new(seed);
        private readonly List<(long Start, int Size)> places = [];
        private readonly Dictionary<ulong, Callee> callees = [];
        private ulong address = 0x1000;
        private int temporaries, sinks;
        private bool escapes;
        public bool Buffered { get; private set; }
        /// <summary>从这个地址开始的局部有多大；不是局部的起点时为 0。</summary>
        public int Extent(long at) => places.Where(p => p.Start == at).Select(p => p.Size).DefaultIfEmpty(0).Max();
        public Callee Of(Call call) => callees[((Const)call.Target).Value];
        private ulong Next() => address += 4;
        private bool Chance(int percent) => random.Next(100) < percent;
        private Expr At(long at) => at >= Buffer / 2 ? at == Buffer ? new Entry(Result) : new Binary(BinOp.Add, new Entry(Result), Expr.C((ulong)(at - Buffer), 64), 64) : new FrameAddress(at);

        /// <summary>一次直接读写的位置与字节数：整个局部，或其中对齐的一段，偶尔连着后面的一起。</summary>
        private (long At, int Bytes) Spot()
        {
            var (start, size) = places[random.Next(places.Count)];
            var bytes = new[] { 4, 8, 16 }[random.Next(3)];
            while (bytes > size && !(bytes <= 16 && Chance(10) && start < 0)) bytes /= 2;
            var at = start + (size > bytes ? random.Next((size - bytes) / 4 + 1) * 4 : 0);
            return at < 0 && at + bytes > 0 ? (at, 4) : (at, bytes);
        }

        private Expr Fresh(int width) => Chance(20) ? new Const(0, width) : width == 128 ? new Entry(Storage.Vec(random.Next(8))) : Fold.Convert(ConvKind.Truncate, new Entry(Storage.Gpr(12 + random.Next(6))), width);

        private void Emit(List<Stmt> into, int count)
        {
            Stmt Sink(Expr value) => new Store(Next(), new Binary(BinOp.Add, new Entry(Out), Expr.C((ulong)sinks++ * 16, 64), 64), value);
            for (var i = 0; i < count; i++)
                switch (random.Next(10))
                {
                    case <= 3:
                        {
                            var (at, bytes) = Spot();
                            into.Add(new Store(Next(), At(at), Fresh(bytes * 8)));
                            break;
                        }
                    case 4:
                        {
                            var ((from, bytes), (to, room)) = (Spot(), Spot());
                            bytes = Math.Min(bytes, room);
                            into.Add(new Store(Next(), At(to), new Load(At(from), bytes * 8)));
                            break;
                        }
                    case <= 7:
                        {
                            var (at, bytes) = Spot();
                            if (Chance(50)) into.Add(Sink(new Load(At(at), bytes * 8)));
                            else
                            {
                                var held = new Variable(new Storage(Bank.Temp, temporaries++, bytes * 8), 1);
                                into.Add(new Define(Next(), held, new Load(At(at), bytes * 8)));
                                Emit(into, 1);
                                into.Add(Sink(new Use(held, bytes * 8)));
                            }
                            break;
                        }
                    case 8 when escapes && Chance(20):
                        // 地址存进帧外，或交给目标不明的调用。
                        var lent = At(places[random.Next(places.Count)].Start);
                        if (Chance(50)) into.Add(Sink(lent));
                        else
                        {
                            var target = 0x100000 + Next();
                            callees[target] = new(null, true);
                            into.Add(new Call(Next(), CallKind.Direct, Expr.C(target, 64)) { Sources = [abi.Convention.IntegerArguments[0]], Arguments = [lent] });
                        }
                        break;
                    default: into.Add(Lend(into)); break;
                }
        }

        private static readonly MemoryAccess[] Accesses = [MemoryAccess.Read, MemoryAccess.Write, MemoryAccess.ReadWrite];

        /// <summary>把一两个局部的地址交给一次调用；有时由它写结果缓冲区，有时它把地址留下。</summary>
        private Call Lend(List<Stmt> into)
        {
            var target = 0x100000 + Next();
            var convention = abi.Convention;
            var (sources, arguments, values) = (new List<Storage>(), new List<Expr>(), new List<MachineValue>());
            MachineValue? result = null;
            var defines = new List<Variable>();
            var used = random.Next(1, 3);
            for (var k = 0; k < used; k++)
            {
                var (start, size) = places[random.Next(places.Count)];
                var register = convention.IntegerArguments[k];
                sources.Add(register);
                Expr place = At(start);
                if (Chance(15))
                {
                    var held = new Variable(new Storage(Bank.Temp, temporaries++, 64), 1);
                    into.Add(new Define(Next(), held, place));
                    place = new Use(held, 64);
                }
                arguments.Add(place);
                if (k == 0 && Chance(30)) result = new(MachineSignature.ReturnIndex, types.Int64, Transfer.ResultBuffer, [new(register, 64, 0)], size, MemoryAccess.Write);
                else values.Add(new(k, new ByRefRef(types.Int64), Transfer.Reference, [new(register, 64, 0)], size, Accesses[random.Next(3)]));
            }
            // 返回 ref 的调用可能把收到的地址带出去；机器签名里读写都算，才会留在内存里。
            var keeps = result is null && values.All(v => (v.Access & MemoryAccess.Write) != 0) && Chance(15);
            if (keeps) result = new(MachineSignature.ReturnIndex, new ByRefRef(types.Int64), Transfer.Value, [new(convention.IntegerResults[0], 64, 0)], 8, MemoryAccess.None);
            AbiPiece? hidden = null;
            if (Chance(15))
            {
                // 隐藏的 MethodInfo 经栈传递：先存进某个槽，再列为操作数。
                var at = -random.Next(1, 9) * 8;
                if (Chance(80)) into.Add(new Store(Next(), new FrameAddress(at), new Entry(Storage.Gpr(12 + random.Next(6)))));
                if (Chance(30)) Emit(into, 1);
                hidden = new(Storage.Slot(0), 64, 0);
                sources.Add(hidden.Register);
                arguments.Add(new Load(new FrameAddress(at), 64));
            }
            callees[target] = new(new([.. values], result, hidden, 0), keeps);
            var pointed = result?.Transfer == Transfer.ResultBuffer && convention.ResultBufferReturnedInIntegerResult || keeps;
            if (pointed) defines.Add(new(new Storage(Bank.Gpr, 200 + temporaries++, 64), 1));
            var call = new Call(Next(), CallKind.Direct, Expr.C(target, 64)) { Sources = [.. sources], Arguments = [.. arguments], Results = [.. defines.Select(_ => convention.IntegerResults[0])], Defines = [.. defines] };
            return call;
        }

        public MachineFunction Make()
        {
            Buffered = Chance(25);
            // 地址说不清交出去多少时，划分只知道直接访问连成的那一段：每一段都整个写过一次，段与段不交叠。
            escapes = Chance(50);
            var chunks = new List<(long Start, int Size)>();
            if (escapes)
            {
                for (long at = -64; at < 0;)
                {
                    var size = Chance(50) && at % 16 == 0 ? 16 : 8;
                    chunks.Add((at, size));
                    at += size;
                }
                for (var k = random.Next(2, 6); k > 0; k--) places.Add(chunks[random.Next(chunks.Count)]);
            }
            else for (var k = random.Next(2, 6); k > 0; k--)
            {
                var size = new[] { 4, 8, 8, 12, 16, 16, 24, 32 }[random.Next(8)];
                var align = size >= 16 ? 8 : size == 12 ? 4 : size;
                places.Add((-(random.Next(size / align, 64 / align + 1) * align), size));
                // 用完的实参槽也会拿来放局部。
                if (Chance(25)) places[^1] = (40 + random.Next(3) * 8, Math.Min(size, 24));
            }
            if (Buffered) places.AddRange([(Buffer, 16), (Buffer + 8, 8)]);
            var count = random.Next(1, 8);
            var pad = count > 2 && Chance(60) ? random.Next(1, count - 1) : -1;
            var blocks = Enumerable.Range(0, count + 1).Select(i => new Block(0x100000000 + (ulong)i * 0x100) { End = 0x100000000 + (ulong)i * 0x100 + 0xf0, IsLandingPad = i == pad }).ToArray();
            int Later(int i)
            {
                int to;
                do to = Chance(20) ? random.Next(1, count + 1) : random.Next(i + 1, count + 1); while (to == pad);
                return to;
            }
            var first = new List<Stmt>();
            foreach (var (at, size) in chunks) first.Add(new Store(Next(), new FrameAddress(at), size == 16 ? new Entry(Storage.Vec(random.Next(8))) : new Entry(Storage.Gpr(12 + random.Next(6)))));
            if (!escapes && Chance(70)) for (long at = -64; at < 0; at += 16) first.Add(new Store(Next(), new FrameAddress(at), new Entry(Storage.Vec(random.Next(8)))));
            for (var i = 0; i < count; i++)
            {
                var statements = new List<Stmt>();
                if (i == 0) statements.AddRange(first);
                Emit(statements, random.Next(1, 6));
                var guarded = pad >= 0 && i != pad && Chance(55);
                if (guarded) statements.Add(Lend(statements));
                else
                {
                    var (a, b) = (Later(i), Later(i));
                    if (a == b || Chance(40)) { statements.Add(new Jump(Next(), blocks[a].Start)); MachineFunction.AddEdge(blocks[i], blocks[a]); }
                    else
                    {
                        var chosen = new Variable(new Storage(Bank.Gpr, 200 + temporaries++, 64), 1);
                        var target = 0x100000 + Next();
                        callees[target] = new(new([], new(MachineSignature.ReturnIndex, types.Int64, Transfer.Value, [new(abi.Convention.IntegerResults[0], 64, 0)], 8, MemoryAccess.None), null, 0), false);
                        statements.Add(new Call(Next(), CallKind.Direct, Expr.C(target, 64)) { Results = [abi.Convention.IntegerResults[0]], Defines = [chosen] });
                        statements.Add(new Branch(Next(), new Compare(Cond.Ne, new Binary(BinOp.And, new Use(chosen, 64), Expr.C(1, 64), 64), Expr.C(0, 64)), blocks[a].Start, blocks[b].Start));
                        MachineFunction.AddEdge(blocks[i], blocks[a]);
                        MachineFunction.AddEdge(blocks[i], blocks[b]);
                    }
                }
                blocks[i].Statements = [.. statements];
                if (!guarded) continue;
                MachineFunction.AddEdge(blocks[i], blocks[Later(i)]);
                MachineFunction.AttachHandler(blocks[i], blocks[pad]);
            }
            var last = new List<Stmt>();
            Emit(last, 2);
            blocks[count].Statements = [.. last, new Return(Next())];
            var function = new MachineFunction { Entry = 0x100000000, Range = new(0x100000000, 0x100001000, CodeRegion.Managed, default), Blocks = [.. blocks] };
            function.Renumber();
            Merge(function);
            return function;
        }

        /// <summary>有的合流块从几条路径各得到一个局部的地址，经它读一次、写一次。</summary>
        private void Merge(MachineFunction function)
        {
            foreach (var join in function.Blocks.Where(b => !b.IsLandingPad && b.Predecessors.Count >= 2 && b.Predecessors.All(p => p.Handler is null) && Chance(35)).ToArray())
            {
                var same = Chance(50);
                var (at, _) = places[random.Next(places.Count)];
                var sources = join.Predecessors.Select(p =>
                {
                    var held = new Variable(new Storage(Bank.Temp, temporaries++, 64), 1);
                    p.Statements.Insert(p.Statements.Count - 1, new Define(Next(), held, At(same ? at : places[random.Next(places.Count)].Start)));
                    return held;
                }).ToArray();
                var merged = new Variable(new Storage(Bank.Temp, temporaries++, 64), 1);
                var place = random.Next(1 + join.Statements.Count - 1);
                join.Statements.Insert(place, new Store(Next(), new Use(merged, 64), Fresh(32)));
                join.Statements.Insert(random.Next(place + 1), new Store(Next(), new Binary(BinOp.Add, new Entry(Out), Expr.C((ulong)sinks++ * 16, 64), 64), new Load(new Use(merged, 64), 32)));
                join.Statements.Insert(0, new Phi(join.Start, merged, sources));
            }
        }
    }

    /// <summary>两种调用约定各跑 count 个：调用是否交还结果缓冲区的地址不同。</summary>
    public static void Run(Assertions check, int first, int count)
    {
        var (types, layouts) = (RuleCheckModel.Build(false).Types, new FoldedCallChecks.TestLayouts());
        foreach (var abi in new IManagedAbi[] { new Facts.ManagedAbi(layouts, RuntimeLayoutTable.Get(TargetAbi.Itanium)), new Front.X64.Win64ManagedAbi(layouts) })
        {
            var (failure, compared, moved) = Compare(first, count, abi, types);
            check.True(failure is null && compared > count * 4 / 5 && moved > count / 6, $"内存提升前后执行的结果相同（比较 {compared} 个，其中 {moved} 个分开了生存期）：{failure}");
        }
    }

    /// <summary>从 first 起逐个种子执行；返回第一处不同的说明与提升成功的个数。</summary>
    private static (string? Failure, int Compared, int Moved) Compare(int first, int count, IManagedAbi abi, ManagedTypes types)
    {
        var (compared, moved) = (0, 0);
        for (var seed = first; seed < first + count; seed++)
        {
            var maker = new Maker(seed, abi, types);
            var function = maker.Make();
            var original = function.Copy();
            var signature = new MachineSignature([], maker.Buffered ? new(MachineSignature.ReturnIndex, types.Int64, Transfer.ResultBuffer, [new(Result, 64, 0)], 16, MemoryAccess.Write) : null, null, 0);
            if (!MemoryPromotion.Run(function, signature, c => new(c, [], maker.Of(c).Signature), abi, new ConservativeCallModel(abi.Convention), abi.Convention.StackPointer).TryGet(out var layout, out _)) continue;
            compared++;
            if (layout.Cells.Any(c => Machine.Storage.FrameModel.Region(c.Start) > 0 && c.Space == LocalSpace.Frame)) moved++;
            for (ulong oracle = 0; oracle < 6; oracle++)
            {
                Execution Execute(MachineFunction body, MemoryLayout? cells)
                {
                    var run = new Execution(body, maker.Of, maker.Extent, cells, abi, Roll((ulong)seed, oracle), maker.Buffered);
                    run.Go();
                    return run;
                }
                var (before, after) = (Execute(original, null), Execute(function, layout));
                if ((before.Stuck ?? after.Stuck) is { } stuck) return ($"种子 {seed}：{stuck}", compared, moved);
                for (var i = 0; i < Math.Max(before.Seen.Count, after.Seen.Count); i++)
                {
                    var (expected, actual) = (before.Seen.ElementAtOrDefault(i), after.Seen.ElementAtOrDefault(i));
                    // 隐藏实参里残留的旧值不算实参，地址说不清范围的那一段有旁边的单元时写不出来：提升之后可以没有内容，不能是别的内容。
                    var defined = expected is null ? 0 : (expected.What.EndsWith("隐藏实参") || expected.What.EndsWith("范围")) ? ~(expected.Value.Undefined | (actual?.Value.Undefined ?? 0)) & Value.Mask(expected.Value.Width) : ~(expected.Value.Undefined | (actual?.Value.Holes ?? 0)) & Value.Mask(expected.Value.Width);
                    if (expected is not null && actual is not null && expected.What == actual.What && ((expected.Value.Bits ^ actual.Value.Bits) & defined).IsZero && (actual.Value.Undefined & defined).IsZero) continue;
                    return ($"种子 {seed}.{oracle} 第 {i} 处：原来 {expected}，提升之后 {actual}\n单元 {string.Join("；", layout.Cells)}\n{original}\n==>\n{function}", compared, moved);
                }
            }
        }
        return (null, compared, moved);
    }
}
