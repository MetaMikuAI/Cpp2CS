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
            new("c", new ArrayRef(fixture.Types.Byte, 1), 0, null, false),
            new("grid", new ArrayRef(fixture.Types.Int64, 2), 0, null, false),
            new("x", fixture.Types.Int32, 0, null, false),
        ];
        var facts = new ProgramFacts { Model = fixture.Model, RuntimeLayout = RuntimeLayoutTable.Get(TargetAbi.Itanium) };
        var function = new MachineFunction { Entry = 0, Range = new(0, 4, CodeRegion.Managed, default), Blocks = [new(0)] };
        var values = ValueModel.Build(function, new EmptyEnvironment());
        var types = new ManagedTypes(fixture.Model, new FieldLayouts(fixture.Model));
        var oracle = new TypeOracle(types, facts, new MethodRef(method, [], []), c => new(c, [], null), values);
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

        var cursor = syms.Phi(merge, "pointer", 64);
        syms.SetSource(cursor, 0, Add(a, data));
        syms.SetSource(cursor, 1, Add(cursor, syms.Const(8, 64)));
        Sym Difference(Sym target, Sym source) => syms.Binary(BinOp.Sub, target, source, 64);
        var first = oracle.Locate(cursor, 64);
        var second = oracle.Locate(Add(Difference(b, a), cursor), 64);
        check.True(first is { Kind: LocationKind.Element, Index: PhiSym }
            && second is { Kind: LocationKind.Element } && second.Base == b && second.Index == first.Index,
            "等宽数组按基址差共用游标下标");
        check.True(oracle.Locate(Add(cursor, Difference(b, a)), 64) is { Kind: LocationKind.Element } grouped
            && grouped.Base == b && grouped.Index == first?.Index, "游标加两基址之差沿用原下标");
        check.True(oracle.Locate(Difference(Add(cursor, b), a), 64) is { Kind: LocationKind.Element } reassociated
            && reassociated.Base == b && reassociated.Index == first?.Index, "游标先加目标基址再减原基址沿用原下标");
        check.True(oracle.Locate(Difference(Add(cursor, a), b), 64) is null && oracle.Locate(Add(cursor, Difference(a, b)), 64) is null,
            "反向作差有几个地址项、没有唯一的基址，不管加减怎样结合都不定位");
        check.True(oracle.Locate(Add(cursor, Difference(a, b)), 64) is null, "减去其他数组的基址不抵消");
        check.True(oracle.Locate(Add(cursor, Difference(syms.Arg(3, 64), a)), 8) is { Kind: LocationKind.Element, Index: { } eighth } && eighth != first?.Index
            && eighth == syms.Binary(BinOp.Mul, syms.Convert(ConvKind.SignExtend, first!.Index!, 64), syms.Const(8, 64), 64), "元素宽度不同不能沿用同一个下标，要乘上宽度之比");

        Sym Walk(Sym seed, long stride)
        {
            var bytes = syms.Phi(merge, (seed, stride), 64);
            syms.SetSource(bytes, 0, seed);
            syms.SetSource(bytes, 1, Add(bytes, syms.Const(unchecked((ulong)stride), 64)));
            return Add(a, bytes);
        }
        var forward = Walk(syms.Zero(64), 8);
        check.True(oracle.Locate(Add(forward, data), 64) is { Kind: LocationKind.Element, Index: PhiSym count }
            && count.Sources[0] is ConstSym { Value: 0 }, "数组头在游标外时从零开始递推");
        check.True(oracle.Locate(forward, 64) is null, "初值落在数组头内不能直接当作元素");
        check.True(oracle.Locate(Add(Add(a, scaled), syms.Const((ulong)oracle.Layout.ArrayData - 24, 64)), 64) is { Kind: LocationKind.Element, Index: { } back }
            && back == syms.Binary(BinOp.Add, index, syms.Const(unchecked((ulong)-3), 64), 64), "有变量下标时，常量部分落在数组头之前就是下标减几");
        check.True(oracle.Locate(Add(a, syms.Const((ulong)oracle.Layout.ArrayData - 24, 64)), 64) is not { Kind: LocationKind.Element }, "反例：没有变量下标时，数组头里不是元素");
        var last = Add(scaled, syms.Const((ulong)oracle.Layout.ArrayData - 8, 64));
        check.True(oracle.Locate(Walk(last, -8), 64) is { Kind: LocationKind.Element, Index: PhiSym reverse }
            && reverse.Sources[0] == syms.Binary(BinOp.Add, syms.Arg(2, 32), syms.Const(uint.MaxValue, 32), 32),
            "比例初值含负元素偏移时还原逆向下标");
        check.True(oracle.Locate(Walk(last, -4), 64) is null, "非整元素步长不能还原游标");
        check.True(oracle.Locate(Add(Walk(index, 8), data), 64) is null, "未缩放的可变初值不能丢弃");

        // 每次加 2 的下标、2 * i + 2 这样的下标低位恒为零：下标仍是原来那个 int，不拆成倍数乘一段。
        var even = syms.Phi(merge, "even", 32);
        syms.SetSource(even, 0, syms.Zero(32));
        syms.SetSource(even, 1, syms.Binary(BinOp.Add, even, syms.Const(2, 32), 32));
        Sym Twice(Sym value) => syms.Binary(BinOp.Add, syms.Binary(BinOp.Shl, value, syms.Const(1, 32), 32), syms.Const(2, 32), 32);
        Sym Element(Sym from, Sym at) => Add(Add(from, data), syms.Binary(BinOp.Shl, at, syms.Const(3, 64), 64));
        Sym Wide(Sym narrow) => syms.Convert(ConvKind.SignExtend, narrow, 64);
        Sym? Whole(Sym at) => oracle.Locate(Element(a, Wide(at)), 64) is { Kind: LocationKind.Element, Index: { } found } ? TypeOracle.ArrayIndex(syms, found) : null;
        check.True(ReferenceEquals(Whole(even), even), "每次加 2 的下标保持为原来的 int");
        check.True(ReferenceEquals(Whole(Twice(syms.Arg(2, 32))), SymTable.Resolve(Twice(syms.Arg(2, 32)))), "2 * i + 2 保持为原来的 int");
        var site = new Nop(0, "维长");
        var grid = syms.Arg(4, 64);
        Sym bounds = new ReadSym(site, 0, Add(grid, syms.Const((ulong)oracle.Layout.ArrayBounds, 64)), 64);
        Sym columns = new ReadSym(site, 1, Add(bounds, syms.Const((ulong)(oracle.Layout.ArrayBoundSize + oracle.Layout.ArrayBoundLength), 64)), 64);
        var inner = Twice(syms.Arg(5, 32));
        check.True(oracle.Locate(Element(grid, Add(syms.Binary(BinOp.Mul, index, columns, 64), Wide(inner))), 64) is { Kind: LocationKind.MultiElement, Indices: [var row, var column] }
            && ReferenceEquals(row, syms.Arg(2, 32)) && ReferenceEquals(column, SymTable.Resolve(inner)), "多维数组某一维是 2 * x + 2 时照常拆出各维下标");

        // 只访问元素的几个字节：不是这个元素的读写，但仍落在它里面。
        var cell = Element(grid, Add(syms.Binary(BinOp.Mul, index, columns, 64), Wide(inner)));
        foreach (var (address8, kind) in new[] { (cell, LocationKind.MultiElement), (Element(a, index), LocationKind.Element) })
        {
            check.True(oracle.Locate(address8, 32) is null && oracle.Locate(address8, 8) is null, $"{kind}：比元素窄的访问不是整个元素");
            check.True(oracle.Enclosing(address8, 64) is ({ } entire, 0) && entire.Kind == kind, $"{kind}：整个元素");
        }
        check.True(oracle.Enclosing(cell, 32) is ({ Kind: LocationKind.MultiElement }, 0) && oracle.Enclosing(Add(cell, syms.Const(4, 64)), 32) is ({ Kind: LocationKind.MultiElement }, 32), "多维数组的元素：高半从第 32 位开始");
    }
}
