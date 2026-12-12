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
            var allSame = true;
            var owners = new List<Sym?>(phi.Sources.Length);
            foreach (var next in phi.Sources)
            {
                if (next is null) { active.Remove(key); return null; }
                if (SymTable.Resolve(next) is PhiSym back && active.Contains((back, lowWord)))
                {
                    owners.Add(null);
                    continue;
                }
                var owner = Visit(next, lowWord);
                if (owner is null) { active.Remove(key); return null; }
                owners.Add(owner);
                if (common is null) common = owner;
                else if (!ReferenceEquals(common, owner)) allSame = false;
            }
            active.Remove(key);
            if (allSame) return common;

            // 合流块各入边分别读取不同数组的不可变长度，若同块存在按相同入边次序合并这些数组引用的 φ，则该长度属于该合并数组 φ。
            if (phi.Block is { } block && owners.All(o => o is not null))
            {
                foreach (var stmt in block.Statements)
                {
                    if (stmt is not Phi arrPhi) break;
                    if (arrPhi.Sources.Length != owners.Count) continue;
                    var matched = true;
                    for (var i = 0; i < owners.Count; i++)
                    {
                        if (arrPhi.Sources[i] is not { } src
                            || !ReferenceEquals(SymTable.Resolve(oracle.Values.Of(src)), owners[i]))
                        {
                            matched = false;
                            break;
                        }
                    }
                    if (matched) return SymTable.Resolve(oracle.Values.Of(arrPhi.Target));
                }
            }
            return null;
        }
    }

    /// <summary>两个同宽、同扩展形态的符号值均直接读取同一数组的不可变长度（用于跨纯调用重载后的出口 φ 合并核对）。</summary>
    internal static bool SameImmutableLength(TypeOracle oracle, Sym left, Sym right)
    {
        left = SymTable.Resolve(left);
        right = SymTable.Resolve(right);
        if (left.Width != right.Width) return false;
        if (!TryDirectLengthShape(oracle, left, out var ownerL, out var readBitsL, out var extKindL)) return false;
        if (!TryDirectLengthShape(oracle, right, out var ownerR, out var readBitsR, out var extKindR)) return false;
        return ReferenceEquals(ownerL, ownerR) && readBitsL == readBitsR && extKindL == extKindR;
    }

    private static bool TryDirectLengthShape(TypeOracle oracle, Sym value, out Sym owner, out int readBits, out int extKind)
    {
        owner = null!;
        readBits = 0;
        extKind = 0;

        ReadSym? read = null;
        switch (value)
        {
            case ReadSym { Order: MemoryOrder.None } r:
                read = r;
                extKind = 0;
                break;
            case ConcatSym { Parts: [ReadSym { Order: MemoryOrder.None } r, ConstSym { Value: 0 }] }:
                read = r;
                extKind = 1;
                break;
            case OpSym { Op: { Kind: OperatorKind.Convert, Conversion: ConvKind.SignExtend }, Args: [ReadSym { Order: MemoryOrder.None } r] }:
                read = r;
                extKind = 2;
                break;
        }

        if (read is null) return false;
        if (oracle.Locate(read.Address, read.Width) is not { Kind: LocationKind.Length, Base: { } arr }) return false;
        owner = SymTable.Resolve(arr);
        readBits = read.Width;
        return true;
    }
}
