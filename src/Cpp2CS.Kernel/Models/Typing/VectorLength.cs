using Cpp2CS.Ir;
using Cpp2CS.Kernel.Models.Values;

namespace Cpp2CS.Kernel.Models.Typing;

/// <summary>定长数组引用的长度不可变。同一引用的物理读取允许有不同 SSA 身份与程序点。</summary>
internal static class VectorLength
{
    internal static Sym? Owner(TypeOracle oracle, Sym value, bool unsigned32 = false)
    {
        HashSet<(PhiSym, bool)>? active = null;
        return Visit(value, false);

        Sym? Visit(Sym input, bool lowWord)
        {
            var source = TypeOracle.ArrayIndex(input);
            // 64 位无符号检查需要整个比较值等于零扩展的 32 位长度；观察低 32 位时符号扩展没有影响。
            lowWord |= input.Width == 32 || input is ConcatSym { Parts: [{ Width: 32 }, ConstSym { Width: 32, Value: 0 }] };
            if (unsigned32 && !lowWord && !ReferenceEquals(source, input)) return null;
            if (source is ReadSym { Order: MemoryOrder.None } read)
                return (!unsigned32 || lowWord && read.Width == 32)
                    && oracle.Locate(read.Address, read.Width) is { Kind: LocationKind.Length, Base: { } owner }
                    ? SymTable.Resolve(owner) : null;
            if (source is not PhiSym phi) return null;
            var key = (phi, lowWord);
            if (!(active ??= []).Add(key)) return null;
            Sym? common = null;
            foreach (var next in phi.Sources)
            {
                if (next is null) return null;
                if (SymTable.Resolve(next) is PhiSym back && active.Contains((back, lowWord))) continue;
                var owner = Visit(next, lowWord);
                if (owner is null || common is not null && !ReferenceEquals(common, owner)) return null;
                common = owner;
            }
            active.Remove(key);
            return common;
        }
    }
}
