using Cpp2CS.Ir;
using Cpp2CS.Kernel.Models.Calls;
using Cpp2CS.Kernel.Models.Runtime;
using Cpp2CS.Kernel.Models.Typing;
using Cpp2CS.Kernel.Models.Values;

namespace Cpp2CS.Kernel.Models.Effects;

/// <summary>机器语句在托管语义下的效果；地址与类型事实由 TypeOracle 提供。</summary>
internal sealed class MachineEffects(ValueModel values, TypeOracle oracle)
{
    internal readonly record struct ReadEffect(EffectSummary Effects, Sym? DereferencedReceiver, MemoryKind Kind, bool Immutable);

    public ReadEffect Read(ReadSym read, IReadOnlySet<Sym> nonNull)
    {
        var access = OrdinaryRead(read, nonNull);
        return read.Order == MemoryOrder.None ? access : access with
        {
            Effects = access.Effects | new EffectSummary(EffectSummary.MemoryOrdering(read.Order)), Immutable = false,
        };
    }

    private ReadEffect OrdinaryRead(ReadSym read, IReadOnlySet<Sym> nonNull)
    {
        var location = oracle.Locate(read.Address, read.Width);
        var (root, offset, index, _) = oracle.Decompose(read.Address);
        root = SymTable.Resolve(root);
        var metadata = root is ResultSym { Site: Call { Op.Kind: OpKind.InterfaceInvokeData or OpKind.ResolveGenericVirtual } }
            || oracle.ClassOwner(root) is not null;
        var header = location is null && offset == 0 && index is null && read.Width == oracle.Types.Layouts.DataLayout.PointerBits
            && oracle.TypeOf(root) is { } type && ManagedTypes.IsReferenceType(type);
        // 多维数组的 bounds 指针在对象里，和长度一样只经对象读取。
        var bounds = location is null && oracle.BoundArray(root, offset, index, read.Width) is not null;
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
        // 未定义静态构造的类型读取静态字段不会触发类初始化，读取不构成初始化时序约束。
        if (location is { Kind: LocationKind.Static, Owner: DefinitionRef owner } && !ClassInitialization.TriggersOnStaticField(owner.Definition))
            return new(new(EffectKind.Read), null, kind, false);
        var receiver = bounds ? root : Receiver(location, read.Address);
        // 原始指针的基址加偏移可以落在另一处有效内存；对这个位置的访问不能替基址判空。
        if (kind == MemoryKind.Reference && receiver is null)
            return new(new(EffectKind.Read, ExceptionEffect.Any), null, kind, false);
        var immutable = header || bounds || location?.Kind is LocationKind.Length or LocationKind.StringLength
            or LocationKind.Dimension or LocationKind.LowerBound;
        return new(EffectSummary.Access(kind, nonNull: nonNull.Contains(root)), header || metadata ? null : receiver, kind, immutable);
    }

    internal Sym? StoredReceiver(Store store)
    {
        var address = values.Operands(store)[0];
        return Receiver(oracle.Locate(address, store.Value.Width), address);
    }

    private Sym? Receiver(Location? location, Sym address)
    {
        if (location?.Base is not { } basis) return null;
        var root = SymTable.Resolve(basis);
        return location.Kind switch
        {
            LocationKind.Instance or LocationKind.Element or LocationKind.MultiElement or LocationKind.Length
                or LocationKind.StringLength or LocationKind.StringChar or LocationKind.Dimension or LocationKind.LowerBound => root,
            LocationKind.Reference when ReferenceEquals(root, SymTable.Resolve(address)) && oracle.TypeOf(root) is ByRefRef => root,
            _ => null,
        };
    }

    /// <summary>分配或分派查找可能更新运行时元数据。只有局部、不可变对象布局和已解析分派槽的读取能跨过它们。</summary>
    internal bool StableAcrossMetadataEffects(ReadSym read, IReadOnlySet<Sym> nonNull)
    {
        if (read.Order != MemoryOrder.None) return false;
        var effect = Read(read, nonNull);
        if (effect.Kind != MemoryKind.Metadata) return effect.Kind == MemoryKind.Local || effect.Immutable;
        var (root, offset, index, _) = oracle.Decompose(read.Address);
        if (index is not null || read.Width != oracle.Types.Layouts.DataLayout.PointerBits) return false;
        if (DispatchLookupSource.ResultField(root, offset, oracle.RuntimeLayout) is not null) return true;
        return oracle.ClassOwner(root) is { } owner && oracle.VirtualMethod(read, owner) is not null;
    }

    public static EffectSummary Operation(Stmt statement) => statement switch
    {
        Define or Phi or Nop or Jump or Branch or Return or IndirectJump or CatchEntry => EffectSummary.None,
        Rethrow or ContinueUnwind => new(EffectKind.None, ExceptionEffect.Any),
        Fence { Kind: FenceKind.FullMemory } => new(EffectKind.Order),
        OrderedAccess m => new((m.Stored is null ? EffectKind.Read : EffectKind.Write) | EffectSummary.MemoryOrdering(m.Order), ExceptionEffect.Any),
        Store => new(EffectKind.Write, ExceptionEffect.Any),
        Call { Op: { } op } => RuntimeOps.Of(op.Kind)?.Behavior ?? EffectSummary.Unknown,
        _ => EffectSummary.Unknown,
    };

    /// <summary>操作自身的效果。已知同一 SSA 快照非空仅消除显式判空的空引用异常。</summary>
    internal EffectSummary Operation(Stmt statement, IReadOnlySet<Sym> nonNull)
    {
        var operation = Operation(statement);
        return statement is Call { Op.Kind: OpKind.NullCheck } && values.Operands(statement) is [_, var tested]
            && nonNull.Contains(SymTable.Resolve(tested))
            ? operation with { Exceptions = operation.Exceptions & ~ExceptionEffect.NullReference } : operation;
    }

    public EffectSummary Statement(Stmt statement, IReadOnlySet<Sym> nonNull)
    {
        var effect = Operation(statement, nonNull);
        foreach (var read in values.ReadsAt(statement)) effect |= Read(read, nonNull).Effects;
        foreach (var value in values.Operands(statement)) effect |= Computation(value);
        return effect;
    }

    private static EffectSummary Computation(Sym value) => SymTable.Resolve(value) switch
    {
        UnknownSym or UndefSym => EffectSummary.Unknown,
        OpSym op => op.Args.Aggregate(op.Op.Kind == OperatorKind.Binary ? EffectSummary.Binary(op.Op.Binary) : EffectSummary.None,
            (effect, arg) => effect | Computation(arg)),
        SliceSym slice => Computation(slice.Base),
        ConcatSym concat => concat.Parts.Aggregate(EffectSummary.None, (effect, part) => effect | Computation(part)),
        _ => EffectSummary.None,
    };
}
