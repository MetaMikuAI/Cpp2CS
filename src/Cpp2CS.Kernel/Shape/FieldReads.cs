using Cpp2CS.Ir;
using Cpp2CS.Machine.Flow;
using Cpp2CS.Recovery.Typing;
using Cpp2CS.Recovery.Values;

namespace Cpp2CS.Recovery.Shape;

/// <summary>
/// 相邻的几个字段合成一次宽读取时，起止不一定在字段的边界上：连着复制一个结构体的几次读取，边界常落在某个字段中间。
/// 只盖住一部分的字段改成整个读出再取那几位，前后两次读取各取一半时用同一次读出的值，拼起来就是原来的字段；整个盖住的照旧各读各的。
/// 字段从哪里开始由布局给出；说不清是哪个字段的不动。
/// </summary>
internal static class FieldReads
{
    public static bool Run(MachineFunction function, ValueModel values, TypeOracle oracle, Func<int, Variable> fresh)
    {
        var changed = false;
        foreach (var block in function.Blocks)
        {
            // 从块里上一次可能改写内存的语句以来，已经整个读出的字段。
            var whole = new Dictionary<(Sym Address, int Width), Variable>();
            for (var i = 0; i < block.Statements.Count; i++)
            {
                var statement = block.Statements[i];
                if (statement is not (Define or Phi or Nop)) whole.Clear();
                if (statement is not Define define || Wide(define.Value) is not { } load || values.ReadsAt(define) is not [var read] || read.Width != load.Width
                    || oracle.Locate(read.Address, read.Width) is not null || oracle.Split(read.Address, read.Width) is not { } parts || parts.All(p => Whole(p, oracle))) continue;
                // 只读一个字段的低位，下降时本来就会写；除非同一个字段刚刚整个读出过。
                if (parts is [{ FieldBit: 0 } only] && !whole.ContainsKey(Key(only))) continue;
                Expr joined = new Const(0, load.Width);
                var pieces = new List<Stmt>();
                foreach (var part in parts)
                {
                    var (start, width) = ((part.Bit - part.FieldBit) / 8, Bits(part, oracle));
                    var key = Key(part);
                    if (!whole.TryGetValue(key, out var field))
                    {
                        whole.Add(key, field = fresh(width));
                        pieces.Add(new Define(define.Address, field, new Load(Fold.Binary(BinOp.Add, load.Address, Expr.C(unchecked((ulong)(long)start), 64), 64), width)));
                    }
                    joined = new Insert(joined, Fold.Extract(new Use(field, width), part.FieldBit, part.Width), part.Bit);
                }
                block.Statements.InsertRange(i, pieces);
                i += pieces.Count;
                (Sym, int) Key(AccessPart part) => (SymTable.Resolve(values.Syms.Binary(BinOp.Add, read.Address, values.Syms.Const(unchecked((ulong)(long)((part.Bit - part.FieldBit) / 8)), 64), 64)), Bits(part, oracle));
                block.Statements[i] = define with { Value = ExprMap.Map(define.Value, e => ReferenceEquals(e, load) ? joined : null) };
                changed = true;
            }
        }
        return changed;
    }

    private static Load? Wide(Expr value) => value switch
    {
        Load { Width: 32 or 64 or 128 } load => load,
        Ir.Convert { Kind: ConvKind.ZeroExtend or ConvKind.Bitcast, Operand: Load { Width: 32 or 64 or 128 } load } => load,
        _ => null,
    };

    private static int Bits(AccessPart part, TypeOracle oracle) => ManagedTypes.IsReferenceType(part.Leaf.Type) ? 64 : oracle.Types.Size(part.Leaf.Type) * 8;

    private static bool Whole(AccessPart part, TypeOracle oracle) => part.FieldBit == 0 && part.Width == Bits(part, oracle);
}
