using Cpp2CS.Facts;
using Cpp2CS.Machine.Flow;
using Cpp2CS.Ir;
using Cpp2CS.Machine.Ssa;

namespace Cpp2CS.Idioms;

/// <summary>成功的类布局初始化不会失效；只消除被先前初始化支配的重复操作和标志位判断。</summary>
internal static class ClassInitializationFacts
{
    private sealed record Point(Block Block, int Index, Stmt Statement);

    /// <summary>
    /// 确定没有静态构造函数的封闭具体类型的显式初始化不产生托管行为，在这里消去；
    /// 带静态构造函数的类型不论是否 beforefieldinit 都保留，开放泛型参数也不能消去。
    /// </summary>
    internal static bool DropWithoutConstructor(MachineFunction function)
    {
        var changed = false;
        foreach (var block in function.Blocks)
            for (var i = 0; i < block.Statements.Count; i++)
                if (block.Statements[i] is Call { Op: { Kind: OpKind.RunClassConstructor, Operand: DefinitionRef type }, Defines.Length: 0 } call
                    && !ClassInitialization.HasClassConstructor(type.Definition)
                    // 块止于这个调用时事实层证明它不返回，它是块的终结。
                    && (i + 1 < block.Statements.Count || block.NormalSuccessors.Any()))
                {
                    block.Statements[i] = new Nop(call.Address, "无静态构造类型的显式初始化");
                    changed = true;
                }
        return changed;
    }

    internal static bool Run(MachineFunction function, RuntimeStructLayout layout, bool constructorFacts = true)
    {
        var points = function.Blocks.SelectMany(b => b.Statements.Select((s, i) => new Point(b, i, s))).ToArray();
        var initializers = points.Where(p => p.Statement is Call { Op: { Kind: OpKind.InitClass or OpKind.RunClassConstructor, Operand: TypeRef } }).ToArray();
        if (initializers.Length == 0) return false;
        var definitions = points.Where(p => p.Statement is Define).ToDictionary(p => ((Define)p.Statement).Target);
        var dominators = Dominators.Compute(function);
        // 抛出时初始化没有完成：在 try 里的初始化只对它正常返回之后的块成立。
        bool Reaches(Point from, Point at) => from.Block == at.Block ? from.Index < at.Index
            : dominators.Dominates(from.Block.Index, at.Block.Index)
                && (from.Block.Handler is null || from.Block.NormalSuccessors.Any(n => n.Predecessors.Count == 1 && dominators.Dominates(n.Index, at.Block.Index)));
        // 类自己的静态构造函数里，操作返回时标志仍可能是 0。
        // 重复的类构造操作不在这里去掉：同一个方法内联两次时各带一次，去掉后第二份与方法体对不上，折不回去。
        bool Initialized(TypeRef type, OpKind kind, Point at) => (constructorFacts || kind == OpKind.InitClass)
            && initializers.Any(p => ((Call)p.Statement).Op is { } op && op.Kind == kind && Equals(op.Operand, type) && Reaches(p, at));
        bool InitializationBit(Expr value, Point at, HashSet<Variable> seen) => value switch
        {
            Use u when seen.Add(u.Variable) && definitions.TryGetValue(u.Variable, out var definition)
                => InitializationBit(((Define)definition.Statement).Value, definition, seen),
            Ir.Convert c when c.Kind is ConvKind.ZeroExtend or ConvKind.SignExtend or ConvKind.Truncate => InitializationBit(c.Operand, at, seen),
            Extract { Low: 0 } e => InitializationBit(e.Operand, at, seen),
            Load
            {
                Width: 8 or 16, Address: Binary
                {
                    Op: BinOp.Add, Left: Symbol { Kind: SymbolKind.Class, Value: TypeRef type },
                    Right: Const { Value: var bitflagsOffset }
                }
            } when bitflagsOffset == (ulong)layout.ClassBitflags1 => Initialized(type, OpKind.InitClass, at),
            _ => false,
        };
        var changed = false;
        foreach (var point in points)
        {
            var statement = point.Statement;
            if (statement is Call { Op: { Kind: OpKind.InitClass, Operand: TypeRef type }, Arguments: [var subject] } call
                && call.Defines.Length <= 1 && Initialized(type, OpKind.InitClass, point))
            {
                point.Block.Statements[point.Index] = call.Defines is [var result] ? new Define(call.Address, result, subject) : new Nop(call.Address, "类布局已初始化");
                changed = true;
                continue;
            }
            point.Block.Statements[point.Index] = ExprMap.MapOperands(statement, e =>
            {
                var mapped = ExprMap.Map(e, value =>
                {
                    if (value is Load
                        {
                            Width: 32, Address: Binary
                            {
                                Op: BinOp.Add, Left: Symbol { Kind: SymbolKind.Class, Value: DefinitionRef type },
                                Right: Const { Value: var cctorOffset }
                            }
                        }
                        && cctorOffset == (ulong)layout.ClassCctorFinishedOrNoCctor
                        && Initialized(type, OpKind.RunClassConstructor, point))
                    { changed = true; return Expr.C(1, 32); }
                    if (value is Binary { Op: BinOp.And } mask
                        && (mask.Right is Const { Value: 1 } && InitializationBit(mask.Left, point, [])
                            || mask.Left is Const { Value: 1 } && InitializationBit(mask.Right, point, [])))
                    { changed = true; return Expr.C(1, mask.Width); }
                    return null;
                });
                return ReferenceEquals(e, mapped) ? e : Fold.Simplify(mapped);
            });
        }
        return changed;
    }
}
