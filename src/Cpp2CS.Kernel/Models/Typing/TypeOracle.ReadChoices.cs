using Cpp2CS.Ir;
using Cpp2CS.Machine.Flow;
using Cpp2CS.Machine.Ssa;
using Cpp2CS.Kernel.Models.Values;

namespace Cpp2CS.Kernel.Models.Typing;

/// <summary>一次原生读取的互斥托管位置。末项是默认分支，所有位置读取相同类型和宽度。</summary>
internal sealed record ReadArm(Sym? When, Location Place);

public sealed partial class TypeOracle
{
    internal IReadOnlyList<ReadArm>? ReadChoices(ReadSym read)
    {
        if (read.Order != MemoryOrder.None || read.Width is not (8 or 16 or 32 or 64 or 128) || read.Address.Width != 64) return null;
        var at = values.BlockOf(read.Site);
        var address = Decided(read.Address, at);
        if (!Offset(address, out var root, out var offset)) return null;
        var sum = root as OpSym;
        var nested = sum is { Width: 64, Op.Kind: OperatorKind.Binary, Args: [var a, var b] }
            && sum.Op.Binary is BinOp.Add or BinOp.Sub && a.Width == 64 && b.Width == 64 && IsChoice(a) != IsChoice(b);
        var right = nested && IsChoice(sum!.Args[1]);
        if (nested) root = SymTable.Resolve(sum!.Args[right ? 1 : 0]);
        Sym? condition = null;
        PhiSym? merge = null;
        Sym[] arms;
        if (root is OpSym { Op.Kind: OperatorKind.Select, Args: [var test, var yes, var no] } && test.Width == 1)
        {
            condition = test;
            arms = [yes, no];
        }
        else if (root is PhiSym phi && NormalChoice(phi, at))
        {
            merge = phi;
            arms = phi.Sources.Select(s => SymTable.Resolve(s!)).ToArray();
        }
        else if (!ReferenceEquals(address, read.Address) && Locate(address, read.Width) is { } decided && ExactRead(decided, read.Width))
            return [new(null, decided)];
        else return null;

        var places = new Location[arms.Length];
        for (var i = 0; i < arms.Length; i++)
        {
            var arm = arms[i];
            if (arm.Width != 64 || merge is not null && !Available(arm, merge.Block)) return null;
            var displacement = (Int128)offset;
            if (nested)
            {
                var left = right ? sum!.Args[0] : arm;
                var other = right ? arm : sum!.Args[1];
                if (other is ConstSym amount)
                {
                    displacement += sum!.Op.Binary == BinOp.Add ? (Int128)amount.Signed : -(Int128)amount.Signed;
                    arm = left;
                }
                else if (left is ConstSym prefix && sum!.Op.Binary == BinOp.Add)
                {
                    displacement += prefix.Signed;
                    arm = other;
                }
                else arm = values.Syms.Binary(sum!.Op.Binary, left, other, 64);
            }
            if (displacement < long.MinValue || displacement > long.MaxValue || !Offset(arm, out var basis, out var additional)) return null;
            var total = displacement + additional;
            if (total < long.MinValue || total > long.MaxValue) return null;
            // 只重组定宽地址。已取得的快照不再展开；帧地址自身的偏移也必须有符号可表示。
            if (basis is LocalSym local && (total + local.Offset < long.MinValue || total + local.Offset > long.MaxValue)) return null;
            var pointer = total == 0 ? basis : values.Syms.Binary(BinOp.Add, basis, values.Syms.Const(unchecked((ulong)(long)total), 64), 64);
            if (Locate(pointer, read.Width) is not { } place || !ExactRead(place, read.Width)
                || i > 0 && !place.Type.Equals(places[0].Type)) return null;
            places[i] = place;
        }
        if (merge is null) return [new(condition, places[0]), new(null, places[1])];
        return places.Select((place, i) => new ReadArm(i == places.Length - 1 ? null : FromEdge(merge, i), place)).ToArray();
    }

    private bool NormalChoice(PhiSym phi, Block at)
    {
        if (phi.Projection is not null || phi.Sources.Length < 2 || phi.Sources.Length != phi.Block.Predecessors.Count
            || phi.Sources.Any(s => s is null) || phi.Block == values.Function.EntryBlock || phi.Block.IsLandingPad
            || phi.Block.Predecessors.Distinct().Count() != phi.Sources.Length || phi.Block.Predecessors.Any(p => p.Handler == phi.Block)) return false;
        viewDominators ??= Dominators.Compute(values.Function);
        return viewDominators.Dominates(phi.Block.Index, at.Index);
    }

    // 每条正常入边只写入序号。真正的读取或接收者缺口在原消费点求值。
    private Sym FromEdge(PhiSym phi, int edge)
    {
        var tag = values.Syms.Phi(phi.Block, (phi.Block, nameof(FromEdge)), 32);
        if (tag.Sources[0] is null)
            for (var i = 0; i < phi.Sources.Length; i++) values.Syms.SetSource(tag, i, values.Syms.Const((uint)i, 32));
        return values.Syms.Compare(Cond.Eq, tag, values.Syms.Const((uint)edge, 32));
    }

    private bool ExactRead(Location place, int width)
    {
        if (StorageBits(place.Type) != width) return false;
        // 内层结构体必须能原位寻址。返回整个结构体的访问器不能充当叶子读取。
        return place.Path.SkipLast(1).All(field => ManagedAccess.Field(types, method, field, field.DeclaringType));
    }

    private static bool IsChoice(Sym value) => SymTable.Resolve(value) is PhiSym or OpSym { Op.Kind: OperatorKind.Select };

    private static bool Offset(Sym address, out Sym basis, out long offset)
    {
        basis = SymTable.Resolve(address);
        offset = 0;
        Int128 sum = 0;
        while (basis is OpSym { Width: 64, Op.Kind: OperatorKind.Binary, Args: [var left, ConstSym { Width: 64 } n] } op
            && left.Width == 64 && op.Op.Binary is BinOp.Add or BinOp.Sub)
        {
            sum += op.Op.Binary == BinOp.Add ? (Int128)n.Signed : -(Int128)n.Signed;
            if (sum < long.MinValue || sum > long.MaxValue) return false;
            basis = SymTable.Resolve(left);
        }
        offset = (long)sum;
        // 全局原始地址可能是运行时可变元数据槽，只有已命名的存储可参与投影。
        return basis.Width == 64 && basis is not (ConstSym or UndefSym or UnknownSym);
    }

    // 分支专有的定义可能在下一次循环中被覆盖。只携带在合流前已取得并支配合流点的快照。
    private bool Available(Sym value, Block join)
    {
        viewDominators ??= Dominators.Compute(values.Function);
        bool Before(Block owner) => owner != join && viewDominators.Dominates(owner.Index, join.Index);
        return SymTable.Resolve(value) switch
        {
            ArgSym or ConstSym or LocalSym or EntitySym => true,
            ResultSym r => Before(values.BlockOf(r.Site)),
            ReadSym r => Before(values.BlockOf(r.Site)),
            PhiSym p => Before(p.Block),
            SliceSym slice => Available(slice.Base, join),
            OpSym { Op.Kind: OperatorKind.Binary, Args: var args } op when op.Op.Binary is BinOp.Add or BinOp.Sub or BinOp.Mul or BinOp.Shl
                => args.All(a => Available(a, join)),
            _ => false,
        };
    }
}
