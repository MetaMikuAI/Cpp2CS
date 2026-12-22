using Cpp2CS.Machine.Flow;
using Cpp2CS.Ir;

namespace Cpp2CS.Idioms;

/// <summary>条件地址改为单臂读取；已走过的分支可确认引用别名，字段身份仍由内存模型核对。</summary>
internal static class SelectedAddressLoads
{
    /// <summary>展开一个地址时最多看这么多个节点：定义互相引用时，展开后的大小随层数成倍增长。</summary>
    private const int MaxNodes = 256;

    /// <param name="types">查表达式的类型，用来认定同一个接收者的字段；为 null 时不作这种认定。</param>
    public static bool Run(MachineFunction function, Lazy<Func<Expr, TypeRef?>>? types)
    {
        var definitions = function.Blocks.SelectMany(b => b.Statements).OfType<Define>().ToDictionary(d => d.Target, d => d.Value);
        static bool Pure(Expr value) => !ExprMap.Walk(value).Any(e => e is Load or Intrinsic or Unknown
            or Binary { Op: BinOp.SDiv or BinOp.UDiv or BinOp.SRem or BinOp.URem });
        // 可重读的内存和未转换的寄存器在别处求值会得到别的结果。
        static bool Fixed(Expr value) => Pure(value) && !ExprMap.Walk(value).Any(e => e is Read or Use { Variable.Version: < 0 });
        static bool? KnownSide(Block block, Expr condition)
        {
            // 只沿唯一前驱追踪同一 SSA 条件（或它的否定）；可重读的内存和未转换的寄存器不能作为路径事实。
            if (!Fixed(condition)) return null;
            var negated = Fold.Not(condition);
            var seen = new HashSet<Block> { block };
            while (block.Predecessors.ToArray() is [var parent] && seen.Add(parent))
            {
                if (parent.Statements.LastOrDefault() is Branch branch && (branch.Condition == condition || branch.Condition == negated)
                    && branch.Target != branch.Fallthrough && parent.NormalSuccessors.Contains(block))
                    return (block.Start == branch.Target) == (branch.Condition == condition);
                block = parent;
            }
            return null;
        }
        Select? Choice(Expr address, HashSet<Variable> seen)
        {
            if (address is Use use && seen.Add(use.Variable) && definitions.TryGetValue(use.Variable, out var value))
                return value is Use or Select ? Choice(value, seen) : null;
            if (address is Select { Width: 64 } select && Pure(select.Condition) && Pure(select.True) && Pure(select.False)) return select;
            if (address is not Binary { Op: BinOp.Add, Width: 64 } add) return null;
            if (Pure(add.Right) && Choice(add.Left, seen) is { } left)
                return left with { True = Fold.Simplify(add with { Left = left.True }), False = Fold.Simplify(add with { Left = left.False }) };
            if (Pure(add.Left) && Choice(add.Right, seen) is { } right)
                return right with { True = Fold.Simplify(add with { Right = right.True }), False = Fold.Simplify(add with { Right = right.False }) };
            return null;
        }
        var results = function.Blocks.SelectMany(b => b.Statements).OfType<Call>().SelectMany(c => c.Defines).ToHashSet();
        // 只取 0 和 1 的值等于 1 的条件：1 位的值（比较及其组合）、最低位、签名为 bool 的形参与返回值的低 8 位。
        // bool 只由签名认定：从内存读出的字节可能是别的值，按下标用时不等于“非零”。
        Expr? IsSet(Expr value) => value switch
        {
            { Width: 1 } => value,
            Binary { Op: BinOp.And, Right: Const { Value: 1 } } => Fold.Compare(Cond.Ne, value, Expr.C(0, value.Width)),
            Use { Width: 8 } use when (use.Variable.Version == 0 || results.Contains(use.Variable))
                && types!.Value(use) is DefinitionRef { Definition.FullName: "System.Boolean" } => Fold.Compare(Cond.Ne, use, Expr.C(0, 8)),
            _ => null,
        };
        // 含读取的定义不展开：定义与这里之间可能有写入。超过上限的部分留着变量，认不出字段就不改写。
        Expr Expand(Expr value, Counter nodes)
        {
            nodes.Left -= ExprMap.Walk(value).Count();
            return ExprMap.Map(value, part => part is Use use && nodes.Left > 0 && definitions.TryGetValue(use.Variable, out var definition) && Fixed(definition)
                ? Fold.Convert(ConvKind.Truncate, Expand(Fold.Simplify(definition), nodes), use.Width) : null);
        }
        // 带条件的位移：编译器把“条件 ? 字段甲 : 字段乙”写成同一个接收者加 0/1 值的倍数，或加按条件选出的偏移，只读一次。
        // 整个地址只含一个条件时，把条件的两种取值分别代入就得到两个地址，没有别的前提。
        // 数组的下标也可以是 0/1 值，拆开会丢掉下标，所以只在两个地址各是同一个接收者的一个完整字段时改写。
        Select? Displacement(Load load)
        {
            if (types is null) return null;
            var address = Expand(load.Address, new() { Left = MaxNodes });
            var conditions = new HashSet<Expr>();
            Expr Arm(ulong bit) => Fold.Simplify(ExprMap.Map(address, part =>
            {
                if (IsSet(part) is not { } condition) return null;
                conditions.Add(condition);
                return Expr.C(bit, part.Width);
            }));
            var (whenTrue, whenFalse) = (Arm(1), Arm(0));
            return conditions.ToArray() is [var only] && Fixed(only) && FieldsOfOne(types, [whenTrue, whenFalse], load.Width)
                ? new Select(only, whenTrue, whenFalse, 64) : null;
        }
        var changed = false;
        foreach (var block in function.Blocks)
            for (var i = 0; i < block.Statements.Count; i++)
            {
                var statement = block.Statements[i];
                var rewritten = ExprMap.MapOperands(statement, operand => ExprMap.Map(operand, expression =>
                {
                    if (expression is Use use && definitions.TryGetValue(use.Variable, out var definition)
                        && definition is Select { True: Use or Const or Symbol or FrameAddress, False: Use or Const or Symbol or FrameAddress } alias
                        && use.Width == alias.Width && KnownSide(block, alias.Condition) is { } aliasSide)
                        return aliasSide ? alias.True : alias.False;
                    if (expression is Select { True: Load, False: Load } selected
                        && KnownSide(block, selected.Condition) is { } selectedSide) return selectedSide ? selected.True : selected.False;
                    if (statement is not Define || expression is not Load load || (Choice(load.Address, []) ?? Displacement(load)) is not { } choice) return null;
                    return KnownSide(block, choice.Condition) is { } side ? load with { Address = side ? choice.True : choice.False }
                        : new Select(choice.Condition, load with { Address = choice.True }, load with { Address = choice.False }, load.Width);
                }));
                if (ReferenceEquals(rewritten, statement)) continue;
                block.Statements[i] = rewritten;
                changed = true;
            }
        return changed;
    }

    /// <summary>
    /// 各地址是同一个接收者加常量，并且各自恰好覆盖接收者的一个完整字段。接收者是对象、结构体的引用或静态区，数组和指针不算。
    /// </summary>
    internal static bool FieldsOfOne(Lazy<Func<Expr, TypeRef?>>? types, IEnumerable<Expr> addresses, int width) =>
        types is not null && addresses.Select(a => SplitPass.Split(a).Basis).Distinct().ToArray() is [var receiver]
        && (receiver is Symbol { Kind: SymbolKind.StaticFields } || types.Value(receiver) is DefinitionRef { Definition.IsValueType: false } or ByRefRef)
        && addresses.All(a => types.Value(new Load(a, width)) is not null);

    private sealed class Counter { public int Left; }
}
