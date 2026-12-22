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
