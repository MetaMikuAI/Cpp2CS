using Cpp2CS.Ir;
using Cpp2CS.Recovery.Memory;
using Cpp2CS.Recovery.Values;

namespace Cpp2CS.Recovery.Typing;

public sealed partial class TypeOracle
{
    /// <summary>
    /// 地址为什么定不了位：基址是什么、访问多宽、差在哪一步。帧单元给出没有提升的原因。只用来写洞的说明，不参与判断。
    /// </summary>
    public string Unlocated(Sym address, int width)
    {
        var (root, offset, index, scale) = Decompose(address);
        root = SymTable.Resolve(root);
        return $"（{Reason()}，{(width > 0 ? $"{width} 位" : "大小可变")}）";

        string Reason()
        {
            if (root is LocalSym local) return LocalReason(local);
            if (root is EntitySym { Symbol.Kind: SymbolKind.StaticFields or SymbolKind.ThreadStaticFields } statics) return $"静态区 {statics.Symbol.Value} 的 +{offset:x} 不是一个字段";
            if (root is EntitySym entity) return $"运行时结构 {entity.Symbol.Kind}";
            if (root is ConstSym && index is not null) return "没有唯一的基址";
            if (index is not null && ReferenceEquals(root, SymTable.Resolve(address))) return "没有基址";
            if (root is ConstSym) return unchecked((ulong)offset) < 0x1000 ? "空引用加偏移" : "常量地址";
            if (TypeOf(root) is not { } type)
                return root switch { PhiSym => "基址是合流的值，类型不明", ResultSym or OutSym => "基址来自调用，类型不明", ReadSym => "基址读自内存，类型不明", _ => "基址类型不明" };
            var element = type switch { ArrayRef a => a.Element, PointerRef p => p.Element, ByRefRef r => r.Element, _ => Referent(type) };
            if (type is DefinitionRef { Definition.FullName: "System.String" }) (type, element) = (types.String, types.Char);
            if (element is null) return index is not null ? $"基址 {type} 带变量下标" : ManagedTypes.IsReferenceType(type) ? $"基址 {type}，+{offset:x} 不是一个字段" : $"基址 {type} 不是引用或指针";
            var size = ElementSize(element);
            if (size <= 0) return $"基址 {type}，元素大小不明";
            if (index is not null && scale % size != 0) return $"基址 {type}，步长 {scale} 不是元素大小 {size} 的倍数";
            return $"基址 {type}，{(index is null ? $"+{offset:x}" : $"下标外 +{offset:x}")} 处没有这么宽的元素或字段";
        }

        string LocalReason(LocalSym local)
        {
            var kind = local.Space.Kind switch { LocalKind.Frame => "帧", LocalKind.Argument => "实参副本", LocalKind.Result => "结果缓冲区", _ => "栈上分配" };
            if (index is not null) return $"{kind}地址带变量下标";
            if (memory.Find(local.Space, local.Offset + offset, 1) is not { } cell) return $"{kind}里这个范围没有登记";
            if (cell.Promoted) return $"{kind}单元已提升，这处访问没有改写";
            if (CellType(cell) is { } type) return $"{kind}单元按 {type} 存放，+{local.Offset + offset - cell.Start:x} 处没有这么宽的字段";
            return $"{kind}单元没有提升（{cell.Escape}），类型不明";
        }
    }
}
