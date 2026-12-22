using Cpp2CS.Contracts;
using Cpp2CS.Facts;
using Cpp2CS.Ir;
using Cpp2CS.Machine.Flow;
using Cpp2CS.Machine.Storage;

namespace Cpp2CS.Tests;

/// <summary>帧内存的可见范围：谁能读到存进栈槽的地址，大小未知的访问最远到哪里；以及共用地址的调用签名。</summary>
internal static class FrameModelChecks
{
    private sealed class Effects(Func<Call, ArgumentUse> argument, int? stackRead) : IFrameCallEffects
    {
        public ArgumentUse Argument(Call call, int index) => argument(call);
        public bool WritesEscaped(Call call) => true;
        public int? StackRead(Call call) => stackRead;
    }

    public static void Run(Assertions check)
    {
        Observers(check);
        Ceilings(check);
        WideCopies(check);
        Indexed(check);
        Signatures(check);
    }

    private static Call Passing(ulong address, long offset, long? stack = null) => new(address, CallKind.Direct, Expr.C(0x40, 64))
    {
        Arguments = [new FrameAddress(offset)], Sources = [Storage.Gpr(0)], StackPointer = stack is { } sp ? new FrameAddress(sp) : null,
    };

    private static FrameModel Model(IFrameCallEffects effects, params Stmt[] statements) => new(new()
    {
        Entry = 0, Range = new(0, 64, CodeRegion.Managed, default), Blocks = [new(0) { Statements = [.. statements, new Return(60)] }],
    }, effects);

    /// <summary>栈位先作结果缓冲区交给调用写入，后来存放局部变量的地址：只写的调用读不到这个地址。</summary>
    private static void Observers(Assertions check)
    {
        bool Escaped(MemoryAccess access) => Model(new Effects(_ => new(16, access, false), 0),
            Passing(0, -48), new Store(4, new FrameAddress(-40), new FrameAddress(-80))).Escaped(-80, 8);
        check.True(!Escaped(MemoryAccess.Write), "槽只被调用写入：其中的地址不逃逸");
        check.True(Escaped(MemoryAccess.Read) && Escaped(MemoryAccess.ReadWrite), "反例：调用读取这个槽时，其中的地址逃逸");
    }

    /// <summary>入口 SP 以下是本函数的帧，以上是返回地址、实参回存区与调用方的内存，局部对象不跨过它。</summary>
    private static void Ceilings(Assertions check)
    {
        var local = Model(new Effects(_ => ArgumentUse.Unknown, 0), Passing(0, -48));
        check.True(local.Escaped(-48, 8) && local.Escaped(-8, 8), "逃逸的局部地址可访问其上方直到入口 SP 的帧");
        check.True(!local.Escaped(8, 8) && !local.Escaped(0, 8) && !local.Escaped(-56, 8), "逃逸的局部地址不能访问入口 SP 以上的回存区，也不能访问它下方的帧");
        var home = Model(new Effects(_ => ArgumentUse.Unknown, 0), Passing(0, 8));
        check.True(home.Escaped(16, 8) && !home.Escaped(-8, 8), "反例：逃逸的回存区地址仍覆盖其上方");

        // 读取范围未知的调用能看到它的栈实参区以上、入口 SP 以下的槽。
        FrameModel Saved(long slot, long stack) => Model(new Effects(_ => ArgumentUse.None, null),
            new Store(0, new FrameAddress(slot), new Use(new(Storage.Gpr(3), 0), 64)), Passing(4, -200, stack));
        check.True(Saved(8, -64).Unobserved(8, 8), "栈读取范围未知的调用读不到回存区里的保存");
        check.True(!Saved(-16, -64).Unobserved(-16, 8) && !Saved(16, 8).Unobserved(16, 8), "反例：同一帧内的槽、尾调用的传入实参区仍可能被读取");
        check.True(Saved(-72, -64).Unobserved(-72, 8), "栈实参区以下的槽不会被读取");
    }

    private static Variable Temp(int id, int width = 64) => new(width == 128 ? Storage.Vec(id) : new(Bank.Temp, 700 + id, width), 1);

    /// <summary>闭包先在一处建好，再按 128 位成对拷到另一处传给调用：其中的地址不能在途中丢失。</summary>
    private static void WideCopies(Assertions check)
    {
        var wide = Temp(1, 128);
        FrameModel Closure(int lane, bool copied, bool passed) => Model(new Effects(_ => passed ? ArgumentUse.Unknown : ArgumentUse.None, 0),
            new Store(0, new FrameAddress(-64 + lane), new FrameAddress(8)),
            new Define(4, wide, new Load(new FrameAddress(-64), 128)),
            new Store(8, new FrameAddress(copied ? -32 : -96), new Use(wide, 128)),
            Passing(12, -32));
        check.True(Closure(0, true, true).Escaped(8, 8) && Closure(8, true, true).Escaped(8, 8), "经 128 位搬运的两个分道里的地址都随副本逃逸");
        check.True(!Closure(0, true, false).Escaped(8, 8), "反例：副本没有传出时不逃逸");
        check.True(!Closure(0, false, true).Escaped(8, 8), "反例：搬到传出对象之下的副本不逃逸");
        // 同一段栈先作结果缓冲区被整体拷走，之后才存放地址：拷走的内容里没有这个地址。
        FrameModel Reused(bool before) => Model(new Effects(c => c.Address == 0 ? new(16, MemoryAccess.Write, false) : ArgumentUse.Unknown, 0), before
            ? [new Store(2, new FrameAddress(-64), new FrameAddress(8)), Passing(0, -64), new Define(4, wide, new Load(new FrameAddress(-64), 128)), new Store(8, new FrameAddress(-32), new Use(wide, 128)), Passing(12, -32)]
            : [Passing(0, -64), new Define(4, wide, new Load(new FrameAddress(-64), 128)), new Store(8, new FrameAddress(-32), new Use(wide, 128)), new Store(10, new FrameAddress(-64), new FrameAddress(8)), Passing(12, -32)]);
        check.True(!Reused(before: false).Escaped(8, 8) && !Reused(before: true).Escaped(8, 8), "地址在拷走之后才存入、或存入后又被结果缓冲区覆盖：副本里没有它");
        // 取出一个分道再作地址用：写入落在它指向的槽。
        var slot = Temp(2);
        FrameModel Through(int low) => Model(new Effects(_ => ArgumentUse.None, 0),
            new Store(0, new FrameAddress(-56), new FrameAddress(-16)), new Define(4, wide, new Load(new FrameAddress(-64), 128)),
            new Define(8, slot, new Extract(new Use(wide, 128), low, 64)));
        check.True(Through(64).Slot(new Use(slot, 64)) == -16 && Through(0).Slot(new Use(slot, 64)) is null, "从高分道取出的地址仍指向原来的槽，低分道没有地址");
    }

    /// <summary>帧地址加变量下标、再加常量位移：访问从移动后的位置开始，可以落在入口 SP 以上。</summary>
    private static void Indexed(Assertions check)
    {
        var index = new Use(Temp(3), 64);
        Expr At(long root, long moved) => new Binary(BinOp.Add, new Binary(BinOp.Add, new FrameAddress(root), index, 64), Expr.C((ulong)moved, 64), 64);
        FrameModel Read(Expr address) => Model(new Effects(_ => ArgumentUse.None, 0), new Store(0, new FrameAddress(8), new Use(Temp(4), 64)), new Define(4, Temp(5, 8), new Load(address, 8)));
        check.True(!Read(At(-40, 48)).Unobserved(8, 8), "[rsp+下标+位移] 读到回存区：那里的保存仍被观察");
        check.True(Read(At(-40, 64)).Unobserved(8, 8), "反例：移动后的起点在它上方时不读它");
        check.True(!Read(At(-40, 32)).Unobserved(8, 8), "起点在入口 SP 以下的下标访问也可能到达回存区：下标的偏置会并进基址");
        // 写入同理：循环逐字节写入之后整体读取，不能取循环之前的值。
        var write = new Block(0) { Statements = [new Store(0, new FrameAddress(8), Expr.C(0, 64)), new Store(4, At(-40, 48), new Use(Temp(6, 8), 8)), new Return(60)] };
        FrameModel written = new(new() { Entry = 0, Range = new(0, 64, CodeRegion.Managed, default), Blocks = [write] }, new Effects(_ => ArgumentUse.None, 0));
        check.True(!written.Reach(write, 2, 8, 8).Complete, "[rsp+下标+位移] 可能改写回存区里的值");
        // 下标地址经合流传递。
        var (first, second, merged) = (Temp(7), Temp(8), Temp(9));
        var phi = Model(new Effects(_ => ArgumentUse.None, 0), new Store(0, new FrameAddress(-24), new Use(Temp(4), 64)),
            new Define(4, first, new Binary(BinOp.Add, new FrameAddress(-32), index, 64)), new Define(4, second, new Binary(BinOp.Add, new FrameAddress(-32), index, 64)),
            new Phi(8, merged, [first, second]), new Define(12, Temp(10), new Load(new Use(merged, 64), 64)));
        check.True(!phi.Unobserved(-24, 8), "带下标的帧地址经 φ 之后的读取仍被看到");
        // 带下标的帧地址存进内存、参与更大的算式后不再追踪；它不一定是对象的起点，可以落在入口 SP 以上。
        var stored = Model(new Effects(_ => ArgumentUse.None, 0), new Store(0, new Use(Temp(11), 64), new Binary(BinOp.Add, new FrameAddress(-32), index, 64)));
        check.True(stored.Escaped(-24, 8) && stored.Escaped(8, 8) && !stored.Escaped(-40, 8), "带下标的帧地址存入内存：基址以上都可能被访问");
        var kept = Model(new Effects(_ => ArgumentUse.None, 0), new Store(0, new FrameAddress(-64), new Binary(BinOp.Add, new FrameAddress(-32), index, 64)));
        check.True(kept.Escaped(-24, 8), "带下标的帧地址存进私有槽后，从槽里读回时不知道它的基址：同样按逃逸处理");
        var masked = Model(new Effects(_ => ArgumentUse.None, 0), new Define(0, Temp(12), new Binary(BinOp.And, new FrameAddress(-32), index, 64)));
        check.True(masked.Escaped(8, 8), "参与算式的帧地址不是完整地址，不按入口 SP 限定");
        // 带下标或窄的读取会把槽里的地址读走，之后不再追踪。
        FrameModel Taken(Expr address, int width) => Model(new Effects(_ => ArgumentUse.None, 0), new Store(0, new FrameAddress(-32), new FrameAddress(8)), new Define(4, Temp(13, width), new Load(address, width)));
        check.True(Taken(new Binary(BinOp.Add, new FrameAddress(-48), index, 64), 64).Escaped(8, 8) && Taken(new FrameAddress(-32), 32).Escaped(8, 8), "带下标的读取、窄读取读到存有地址的槽：地址逃逸");
        check.True(!Taken(new FrameAddress(-32), 64).Escaped(8, 8), "反例：按 64 位取出的地址仍可追踪");
    }

    /// <summary>机器码相同的方法共用地址：读取与写出取并集，隐藏 MethodInfo 的位置不一致时不指定。</summary>
    private static void Signatures(Assertions check)
    {
        var (a, b, c, f) = (Storage.Gpr(0), Storage.Gpr(1), Storage.Gpr(2), Storage.Vec(0));
        CallSignature Form(Storage[] reads, Storage[] results, Storage? hidden) =>
            new(reads, results, "metadata") { MethodInfo = hidden, MethodInfos = hidden is { } register ? [register] : [] };
        var empty = Form([a, b], [], b);
        var returning = Form([a, b, c], [a], c);
        check.True(FactCallSignatures.Merge([]) is null && ReferenceEquals(FactCallSignatures.Merge([empty]), empty), "没有登记的方法时没有签名，只有一种签名时原样使用");
        var merged = FactCallSignatures.Merge([empty, returning, Form([a, b], [f], b)])!;
        check.True(merged.Reads.SequenceEqual([a, b, c]) && merged.Results.SequenceEqual([a, f]), "无返回值的方法与有返回值的方法共用地址时保留返回位置与全部实参");
        check.True(merged.MethodInfo is null && merged.MethodInfos.SequenceEqual([b, c]), "隐藏 MethodInfo 的位置不一致时不指定，只列出可能的寄存器");
        check.True(FactCallSignatures.Merge([empty, Form([a, b], [a], b)])!.MethodInfo == b, "位置一致时仍然指定");
    }
}
