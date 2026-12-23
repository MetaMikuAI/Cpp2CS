using Cpp2CS.Contracts;
using Cpp2CS.Facts;
using Cpp2CS.Front.X64;
using Cpp2CS.Ir;
using Cpp2CS.Machine.Flow;
using Cpp2CS.Machine.Ssa;
using Cpp2CS.Machine.Storage;
using Cpp2CS.Recovery.Calls;

namespace Cpp2CS.Tests;

/// <summary>
/// 传出实参区的同一个槽先后给几次调用用。目标已知的调用把它列成操作数，这不说明它是本函数的私有保存：
/// 目标未定的调用仍可能读它，存进去的局部地址由那次调用使用。
/// </summary>
internal static class OutgoingSlotChecks
{
    private sealed class Mixed(CallingConvention convention, CallSignature known) : ICallModel
    {
        private readonly ConservativeCallModel unknown = new(convention);
        public CallingConvention Convention => convention;
        public IReadOnlyList<CallInput> Inputs(Call call) => call.Kind == CallKind.Direct ? known.Inputs : unknown.Inputs(call);
        public bool Known(Call call) => call.Kind == CallKind.Direct;
        public IReadOnlyList<Storage> Results(Call call) => [];
        public IReadOnlyList<Storage> Clobbers(Call call) => [];
    }

    public static void Run(Assertions check)
    {
        var fixture = RuleCheckModel.Build(false);
        (string Name, IManagedAbi Abi)[] platforms =
        [
            ("ARM64", new ManagedAbi(fixture.Types.Layouts, RuntimeLayoutTable.Get(TargetAbi.Itanium))),
            ("SysV", new SysVManagedAbi(fixture.Types.Layouts)),
            ("Win64", new Win64ManagedAbi(fixture.Types.Layouts)),
        ];
        foreach (var (name, abi) in platforms) Platform(check, name, abi);
    }

    private static void Platform(Assertions check, string name, IManagedAbi abi)
    {
        const long bottom = -0x80, local = -0x20;
        var convention = abi.Convention;
        var registers = convention.IntegerArguments.Length;
        // 寄存器用完之后的第一个实参。
        var slot = bottom + convention.IntegerArgument(registers).Index;
        var count = new Entry(convention.IntegerArguments[1]);
        CallSignature Signature(int width) => convention.PrototypeSignature(new(null, registers + 1, false, "test")) is var full
            ? full with { Inputs = [.. full.Inputs[..registers], new CallInput(convention.IntegerArgument(registers), width)] } : null!;

        Store Local(ulong address, uint value) => new(address, new FrameAddress(local), Expr.C(value, 32));
        Store Count() => new(4, new FrameAddress(slot), new Extract(count, 0, 32));
        Call Known() => new(8, CallKind.Direct, Expr.C(0x1000, 64)) { StackPointer = new FrameAddress(bottom) };
        Store Address() => new(12, new FrameAddress(slot), new FrameAddress(local));
        Call Unknown() => new(16, CallKind.Indirect, new Entry(convention.IntegerArguments[2])) { StackPointer = new FrameAddress(bottom) };
        var result = new Variable(Storage.Temp(1), 1);
        Stmt[] Result() => [new Define(20, result, new Load(new FrameAddress(local), 32)), new Return(24) { Value = new Use(result, 32) }];

        MachineFunction Prepared(params Stmt[] statements) => Sized(32, statements);
        MachineFunction Sized(int width, params Stmt[] statements)
        {
            var function = new MachineFunction { Entry = 0, Range = new(0, 32, CodeRegion.Managed, default), Blocks = [new(0) { End = 32, Statements = [.. statements] }] };
            function.Renumber();
            SsaBuilder.PrepareCalls(function, new Mixed(convention, Signature(width)), null, convention.StackPointer);
            return function;
        }
        CallMemoryEffects Effects() => new(c => new(c, [], null), abi);
        bool Kept(MachineFunction function) => function.Blocks[0].Statements.OfType<Define>().Single(d => d.Target == result).Value is Load;

        var shared = Prepared([Local(0, 0), Count(), Known(), Address(), Unknown(), .. Result()]);
        check.True(((Call)shared.Blocks[0].Statements[2]).Integer(registers, convention) == new Load(new FrameAddress(slot), 32) && new FrameModel(shared, Effects()).Escaped(local, 4),
            $"目标未定的调用经同一个传出槽收到局部的地址，局部就此逃逸 {name}");
        var pointers = Sized(64, [Local(0, 0), new Store(4, new FrameAddress(slot), count), Known(), Address(), Unknown(), new Return(24)]);
        check.True(FrameSlotPromotion.Run(pointers) == 0 && pointers.Blocks[0].Statements.OfType<Store>().Count() == 3, $"只由调用的操作数读取的槽不提升，写入留给目标未定的调用 {name}");
        FrameForwarding.Run(shared, Effects());
        check.True(Kept(shared) && shared.Blocks[0].Statements.OfType<Store>().Any(s => s.Value is FrameAddress { Offset: local }),
            $"调用之后对局部的读取不换成调用之前的值，存进传出槽的地址也不删 {name}");

        // 经方法指针的调用认出了形态、还没有认出方法：不是登记过的运行时操作，同样可能读栈上的实参。
        MachineFunction Operation(OpKind kind) => Prepared([Local(0, 0), Count(), Known(), Address(), Unknown() with { Op = new(kind, null) }, .. Result()]);
        bool Observed(OpKind kind)
        {
            var function = Operation(kind);
            FrameForwarding.Run(function, Effects());
            return Kept(function) && function.Blocks[0].Statements.OfType<Store>().Any(s => s.Value is FrameAddress { Offset: local });
        }
        check.True(Observed(OpKind.CallMethodPointer), $"没有认出方法的方法指针调用按目标未定处理 {name}");
        check.True(!Observed(OpKind.InitClass), $"反例：登记过的运行时操作的输入都在操作数里，不读传出区 {name}");

        // 块外的观察同样算上目标未定的调用。
        var outside = Prepared(Count(), Known(), Count(), Unknown(), new Return(24));
        var body = new Block(0x40) { Statements = [] };
        check.True(!new FrameModel(outside, Effects()).UnobservedOutside([body], slot, 4), $"传出槽仍可能由目标未定的调用读取 {name}");

        // 函数自己取回的槽是私有保存，目标未定的调用不读它。
        var saved = new Variable(Storage.Temp(2), 1);
        Stmt[] spill = [new Store(4, new FrameAddress(slot), new FrameAddress(local)), Unknown(), new Define(18, saved, new Load(new FrameAddress(slot), 64)), new Store(19, new Use(saved, 64), Expr.C(1, 32))];
        check.True(!new FrameModel(Prepared([Local(0, 0), .. spill, .. Result()]), Effects()).Escaped(local, 4), $"反例：函数自己取回的槽是私有保存，其中的地址不逃逸 {name}");
        // 两次调用的目标都已知时，各自读到的就是列出的操作数。
        var settled = Prepared([Local(0, 5), Count(), Known(), Count(), Known(), .. Result()]);
        FrameForwarding.Run(settled, Effects());
        check.True(!Kept(settled) && settled.Blocks[0].Statements.OfType<Call>().All(c => c.Integer(registers, convention) is not Load), $"反例：目标都已知时照常转发 {name}");
    }
}
