using Cpp2CS.Contracts;
using Cpp2CS.Facts;
using Cpp2CS.Front.X64;
using Cpp2CS.Idioms;
using Cpp2CS.Ir;
using Cpp2CS.Machine.Flow;
using Cpp2CS.Machine.Ssa;

namespace Cpp2CS.Tests;

/// <summary>同一个原型、同一次调用，实参经寄存器还是经栈传入由平台约定决定；按序号取到的实参和据此得出的结论与平台无关。</summary>
internal static class CallOperandChecks
{
    private sealed class Prototypes(CallingConvention convention, CallSignature? signature) : ICallModel
    {
        public CallingConvention Convention => convention;
        public IReadOnlyList<CallInput> Inputs(Call call) => signature?.Inputs ?? [.. convention.IntegerArguments];
        public bool Known(Call call) => signature is { Complete: true };
        public IReadOnlyList<Storage> Results(Call call) => [];
        public IReadOnlyList<Storage> Clobbers(Call call) => [];
    }

    public static void Run(Assertions check)
    {
        var fixture = RuleCheckModel.Build(false);
        (string Name, IManagedAbi Abi, int Spilled, int Shadow)[] platforms =
        [
            ("ARM64", new ManagedAbi(fixture.Types.Layouts, RuntimeLayoutTable.Get(TargetAbi.Itanium)), 8, 0),
            ("SysV", new SysVManagedAbi(fixture.Types.Layouts), 6, 0),
            ("Win64", new Win64ManagedAbi(fixture.Types.Layouts), 4, 32),
        ];
        foreach (var (name, abi, spilled, shadow) in platforms)
        {
            var convention = abi.Convention;
            var signature = convention.PrototypeSignature(new(null, 10, false, "test"));
            check.True(signature.Reads.SequenceEqual(Enumerable.Range(0, 10).Select(convention.IntegerArgument)) && signature.Reads.Distinct().Count() == 10
                && signature.Reads[spilled..].SequenceEqual(Enumerable.Range(0, 10 - spilled).Select(i => Storage.Slot(shadow + 8 * i))),
                $"原型的每个实参都有位置，寄存器用完之后依次在栈上 {name}");

            // 栈顶在 -0x80；第 k 个实参的值是 100 + k。
            Call Prepare(CallSignature? known, CallKind kind = CallKind.Direct)
            {
                var block = new Block(0) { Statements = [new Call(4, kind, Expr.C(0x1000, 64)) { StackPointer = new FrameAddress(-0x80) }, new Return(8)] };
                SsaBuilder.PrepareCalls(new() { Entry = 0, Range = new(0, 12, CodeRegion.Managed, default), Blocks = [block] }, new Prototypes(convention, known), null, convention.StackPointer);
                return (Call)block.Statements[0];
            }
            Expr Expected(int ordinal, long skipped = 0) => ordinal < spilled ? new Read(convention.IntegerArguments[ordinal], 64) : new Load(new FrameAddress(-0x80 + skipped + shadow + 8 * (ordinal - spilled)), 64);
            var call = Prepare(signature);
            check.True(call.StackPointer is null && call.Arguments.Length == 10 && Enumerable.Range(0, 10).All(k => call.Integer(k, convention) == Expected(k)),
                $"签名已知的调用列出全部实参，不再依赖 SP {name}");
            var unknown = Prepare(null);
            check.True(unknown.StackPointer is not null && unknown.Arguments.Length == spilled && Enumerable.Range(0, 10).All(k => unknown.Integer(k, convention) == Expected(k)),
                $"签名未知的调用只列寄存器，按序号仍取得到栈上的实参 {name}");
            var completed = unknown.WithInputs(signature.Inputs, convention);
            check.True(completed.StackPointer is null && completed.Arguments.SequenceEqual(call.Arguments) && completed.Sources.SequenceEqual(call.Sources),
                $"目标确定后补齐，与一开始就知道签名时相同 {name}");
            var tail = Prepare(signature, CallKind.Tail);
            check.True(tail.Integer(9, convention) == Expected(9, convention.ReturnAddressOnStack ? 8 : 0), $"尾调用时栈顶还留着返回地址，栈上的实参在它之后 {name}");

            Invoker(check, fixture, abi, name);
        }

        // 导入函数的实参按 C 原型的序号排列，与各占哪个寄存器无关。
        foreach (var (name, abi, _, _) in platforms)
        {
            var modf = NativeImports.Signature("modf", abi.Convention)!;
            check.True(modf.Reads is [{ Bank: Bank.Vec }, { Bank: Bank.Gpr }] && modf.Results is [{ Bank: Bank.Vec }], $"modf 先传数值、后传整数部分的地址 {name}");
            check.True(NativeImports.Signature("__cxa_end_catch", abi.Convention) is { Inputs.Length: 0, Results.Length: 0 }, $"结束 catch 没有实参也没有返回值 {name}");
        }
    }

    /// <summary>调用器的五个实参是方法指针、MethodInfo、接收者、实参数组、返回存储；只有四个整数寄存器的平台上最后一个在栈上。</summary>
    private static void Invoker(Assertions check, RuleCheckModel.Fixture fixture, IManagedAbi abi, string name)
    {
        var facts = ContractChecks.GuardFacts(fixture);
        var method = new MethodRef(fixture.Callers.Values.First(m => m.IsStatic && m.GenericParameters.Count == 0), [], []);
        facts = new ProgramFacts(new BaseFacts
        {
            Model = fixture.Model, Code = facts.Code, Machine = new ContractChecks.ConventionMachine(Architecture.X64, abi.Convention), Abi = abi,
            Helpers = HelperDirectory.Empty, Registrations = facts.Registrations, RuntimeLayout = facts.RuntimeLayout,
        });
        var entity = new Symbol(SymbolKind.Method, method);
        bool Recognized(Expr pointer)
        {
            Expr[] actual = [pointer, entity, Expr.C(0, 64), new FrameAddress(-0x20), new FrameAddress(-0x8)];
            var call = new Call(8, CallKind.Indirect, new Load(new Binary(BinOp.Add, entity, Expr.C((ulong)facts.RuntimeLayout.MethodInvoker, 64), 64), 64)) { StackPointer = new FrameAddress(-0x80) };
            var statements = new List<Stmt>();
            for (var k = 0; k < actual.Length; k++)
                if (abi.Convention.IntegerArgument(k) is { Bank: Bank.Stack } slot) statements.Add(new Store(4, new FrameAddress(-0x80 + slot.Index), actual[k]));
                else call = call with { Arguments = [.. call.Arguments, actual[k]], Sources = [.. call.Sources, abi.Convention.IntegerArgument(k)] };
            var block = new Block(0) { End = 12, Statements = [.. statements, call, new Return(12)] };
            var state = new IdiomState(new IdiomRewriter(facts), new() { Entry = 0, Range = new(0, 16, CodeRegion.Managed, default), Blocks = [block] });
            return state.InvokerCalls() && block.Statements.OfType<Call>().Single().Op is { Kind: OpKind.InvokeGeneric, Operand: MethodRef named } && named == method;
        }
        check.True(Recognized(new Load(entity, 64)), $"经调用器的泛型调用按原型的序号认出方法与返回存储 {name}");
        check.True(!Recognized(Expr.C(16, 64)), $"反例：第一个实参不是这个 MethodInfo 的方法指针 {name}");
    }
}
