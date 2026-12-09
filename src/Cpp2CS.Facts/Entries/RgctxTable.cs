using Cpp2CS.Ir;

namespace Cpp2CS.Facts;

/// <summary>RGCTX 表的归属由读取的物理成员给出；登记项描述表存在时的值。</summary>
public readonly record struct RgctxTable(Symbol Owner)
{
    public static RgctxTable? At(RuntimeStructLayout layout, Symbol? owner, long field)
    {
        if (owner is { Kind: SymbolKind.Class } && field == layout.ClassRgctxData) return new(owner);
        if (owner is { Kind: SymbolKind.Method, Value: MethodRef { MethodArguments.Count: > 0 } } && field == layout.MethodRgctxData) return new(owner);
        return null;
    }

    public RgctxSlot? Registered(Registrations registrations, long offset, int width, TargetDataLayout layout)
    {
        if (width != layout.PointerBits || offset < 0 || offset % layout.PointerSize != 0) return null;
        (string, uint)? key = Owner.Value switch
        {
            DefinitionRef t => (t.Definition.Assembly, t.Definition.Token),
            MethodRef m => (m.Method.Owner.Assembly, m.Method.Token),
            _ => null,
        };
        return key is { } id && registrations.Rgctx.TryGetValue(id, out var entries) && offset / layout.PointerSize < entries.Length
            ? new(this, offset, entries[offset / layout.PointerSize]) : null;
    }
}

/// <summary>字节偏移和定义来自所属模块、声明令牌的同一条 RGCTX 区间。</summary>
public readonly record struct RgctxSlot(RgctxTable Table, long Offset, RgctxEntry Definition);
