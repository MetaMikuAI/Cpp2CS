using Cpp2CS.Facts;
using Cpp2CS.Ir;
using Cpp2CS.Machine.Flow;
using Cpp2CS.Recovery.Shape;
using Cpp2CS.Recovery.Typing;
using Cpp2CS.Recovery.Values;

namespace Cpp2CS.Tests;

internal static class ArrayAddressChecks
{
    private sealed class EmptyEnvironment : IValueEnvironment
    {
        public Sym? Entry(SymTable syms, Storage storage) => null;
        public Sym? CallResult(SymTable syms, Call call, int index, IReadOnlyList<Sym> arguments) => null;
        public Sym? MetadataRead(SymTable syms, Sym address, int width) => null;
    }

    internal static void Run(Assertions check)
    {
        var fixture = RuleCheckModel.Build(false);
        var method = fixture.Callers["Store"];
        method.Parameters =
        [
            new("a", new ArrayRef(fixture.Types.Object, 1), 0, null, false),
            new("b", new ArrayRef(fixture.Types.String, 1), 0, null, false),
            new("i", fixture.Types.Int32, 0, null, false),
        ];
        var facts = new ProgramFacts { Model = fixture.Model, RuntimeLayout = RuntimeLayoutTable.Get(TargetAbi.Itanium) };
        var function = new MachineFunction { Entry = 0, Range = new(0, 4, CodeRegion.Managed, default), Blocks = [new(0)] };
        var values = ValueModel.Build(function, new EmptyEnvironment());
        var oracle = new TypeOracle(fixture.Types, facts, new MethodRef(method, [], []), c => new(c, [], null), values);
        var syms = values.Syms;
        var merge = new Block(8);
        MachineFunction.AddEdge(new Block(0), merge);
        MachineFunction.AddEdge(new Block(4), merge);
        var a = syms.Arg(0, 64);
        var b = syms.Arg(1, 64);
        var data = syms.Const((ulong)oracle.Layout.ArrayData, 64);
        Sym Add(Sym x, Sym y) => syms.Binary(BinOp.Add, x, y, 64);

        var root = syms.Phi(merge, "array", 64);
        syms.SetSource(root, 0, a);
        syms.SetSource(root, 1, b);
        var index = syms.Convert(ConvKind.SignExtend, syms.Arg(2, 32), 64);
        var scaled = syms.Concat(syms.Zero(3), syms.Slice(index, 0, 61));
        var address = Add(Add(root, data), scaled);
        check.True(PathSplitting.IndexedArrays(address, 64, merge, oracle), "不同引用数组合流后按移位下标拆分");
        check.True(!PathSplitting.IndexedArrays(address, 32, merge, oracle), "不足整元素宽度不拆分");
        check.True(!PathSplitting.IndexedArrays(Add(Add(root, data), index), 64, merge, oracle), "下标步长与元素宽度不符不拆分");
        check.True(!PathSplitting.IndexedArrays(address, 64, new Block(12), oracle), "不在基址合流处拆分无关分支");
    }
}
