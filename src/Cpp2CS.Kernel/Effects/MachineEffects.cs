using Cpp2CS.Ir;
using Cpp2CS.Recovery.Runtime;
using Cpp2CS.Recovery.Typing;
using Cpp2CS.Recovery.Values;

namespace Cpp2CS.Recovery.Effects;

/// <summary>机器语句在托管语义下的效果；地址与类型事实由 TypeOracle 提供。</summary>
internal sealed class MachineEffects(ValueModel values, TypeOracle oracle)
{
    public (EffectSummary Effects, Sym? Root) Read(ReadSym read, IReadOnlySet<Sym> nonNull)
    {
        var location = oracle.Enclosing(read.Address, read.Width)?.Whole;
        var (root, offset, index, _) = oracle.Decompose(read.Address);
        root = SymTable.Resolve(root);
        var metadata = root is ResultSym { Site: Call { Op.Kind: OpKind.InterfaceInvokeData or OpKind.ResolveGenericVirtual } }
            || oracle.ClassOwner(root) is not null;
        var header = location is null && offset == 0 && index is null && read.Width == 64
            && oracle.TypeOf(root) is { } type && ManagedTypes.IsReferenceType(type);
        // 多维数组的 bounds 指针在对象里，和长度一样只经对象读取。
        var bounds = location is null && offset == oracle.Layout.ArrayBounds && index is null && read.Width == 64
            && oracle.TypeOf(root) is ArrayRef { IsVector: false };
        // 维长与下界经 bounds 指针读取，按所属数组判空。
        if (location is { Kind: LocationKind.Dimension or LocationKind.LowerBound, Base: { } boundsOwner }) root = SymTable.Resolve(boundsOwner);
        var kind = metadata ? MemoryKind.Metadata : location?.Kind switch
        {
            LocationKind.Local => MemoryKind.Local,
            LocationKind.Instance or LocationKind.Length or LocationKind.StringLength or LocationKind.Dimension or LocationKind.LowerBound => MemoryKind.Instance,
            LocationKind.Element or LocationKind.MultiElement or LocationKind.StringChar => MemoryKind.Element,
            LocationKind.Static or LocationKind.ThreadStatic => MemoryKind.Static,
            LocationKind.Reference => MemoryKind.Reference,
            _ when header || bounds => MemoryKind.Instance,
            _ => MemoryKind.Unknown,
        };
        // beforefieldinit 类型的初始化可以在首次访问之前的任何时刻发生（ECMA-335 II.10.5.3.2），读取不构成时序约束。
        if (location is { Kind: LocationKind.Static, Owner: DefinitionRef owner } && (owner.Definition.Attributes & System.Reflection.TypeAttributes.BeforeFieldInit) != 0)
            return (new(EffectKind.Read), root);
        return (EffectSummary.Access(kind, nonNull: nonNull.Contains(root)), kind is MemoryKind.Local or MemoryKind.Metadata ? null : root);
    }

    public static EffectSummary Operation(Stmt statement) => statement switch
    {
        Define or Phi or Nop or Jump or Branch or Return or IndirectJump => EffectSummary.None,
        Store => new(EffectKind.Write, ExceptionEffect.Any),
        Call { Op: { } op } => RuntimeOps.Effects(op),
        _ => EffectSummary.Unknown,
    };

    public EffectSummary Statement(Stmt statement, IReadOnlySet<Sym> nonNull)
    {
        // 已知非空的对象再判一次空不会抛出。
        var effect = statement is Call { Op.Kind: OpKind.NullCheck } check && values.Operands(check) is [_, var target, ..] && nonNull.Contains(SymTable.Resolve(target)) ? EffectSummary.None : Operation(statement);
        foreach (var read in values.ReadsAt(statement)) effect |= Read(read, nonNull).Effects;
        var seen = new HashSet<Sym>(ReferenceEqualityComparer.Instance);
        foreach (var value in values.Operands(statement)) effect |= Computation(value, seen);
        return effect;
    }

    /// <summary>求值本身的作用。值是共享子项很多的有向无环图，作用又是取并集，每个节点只算一次；逐路径展开会按深度指数增长。</summary>
    internal static EffectSummary Computation(Sym value, HashSet<Sym> seen)
    {
        var resolved = SymTable.Resolve(value);
        if (!seen.Add(resolved)) return EffectSummary.None;
        return resolved switch
        {
            UnknownSym or UndefSym => EffectSummary.Unknown,
            OpSym op => op.Args.Aggregate(op.Op.Kind == OperatorKind.Binary && op.Op.Binary is BinOp.SDiv or BinOp.UDiv or BinOp.SRem or BinOp.URem
                ? new EffectSummary(EffectKind.None, ExceptionEffect.Other) : EffectSummary.None, (effect, arg) => effect | Computation(arg, seen)),
            SliceSym slice => Computation(slice.Base, seen),
            ConcatSym concat => concat.Parts.Aggregate(EffectSummary.None, (effect, part) => effect | Computation(part, seen)),
            _ => EffectSummary.None,
        };
    }
}
