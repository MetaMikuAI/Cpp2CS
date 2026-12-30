using Cpp2CS.Machine.Flow;
using Cpp2CS.Ir;

namespace Cpp2CS.Idioms;

/// <summary>合流后的首个地址读取分发到必经前驱，保留读取顺序和异常区域。读的是同一个对象的几个字段之一时，前面隔着别的读取也算：读取之间没有先后。</summary>
internal static class AddressPhiLoads
{
    /// <param name="types">查表达式的类型，用来认定同一个接收者的字段；为 null 时不作这种认定。</param>
    public static bool Run(MachineFunction function, Func<int, Variable> fresh, RuntimeStructLayout layout, Lazy<Func<Expr, TypeRef?>>? types = null)
    {
        if (GuardedReads(function, fresh, layout)) return true;
        var definitions = function.Blocks.SelectMany(b => b.Statements).OfType<Define>().ToDictionary(d => d.Target, d => d.Value);
        Expr Expand(Expr expression, int depth = 0)
        {
            if (depth >= 16) return expression;
            if (expression is Use use)
                return definitions.TryGetValue(use.Variable, out var value) && Pure(value)
                    ? Fold.Convert(ConvKind.Truncate, Expand(value, depth + 1), use.Width) : expression;
            return ExprMap.Map(expression, part => part is Use ? Expand(part, depth + 1) : null);
        }
        static bool Pure(Expr value) => value switch
        {
            Const or Use or Symbol => true,
            Binary { Op: BinOp.Add or BinOp.Sub or BinOp.Mul or BinOp.Shl or BinOp.LShr or BinOp.AShr or BinOp.And or BinOp.Or or BinOp.Xor } binary
                => Pure(binary.Left) && Pure(binary.Right),
            Ir.Convert { Kind: ConvKind.ZeroExtend or ConvKind.SignExtend or ConvKind.Truncate } conversion => Pure(conversion.Operand),
            Compare comparison => Pure(comparison.Left) && Pure(comparison.Right),
            Select selection => Pure(selection.Condition) && Pure(selection.True) && Pure(selection.False),
            _ => false,
        };
        var changed = false;
        foreach (var (block, read) in function.Blocks.ToArray().Where(b => !b.IsLandingPad && b.Predecessors.Count >= 2)
            .SelectMany(b => b.Statements.TakeWhile(s => s is Phi or Nop or Define).OfType<Define>().ToArray().Select(d => (b, d))))
        {
            if (block.Predecessors.Any(p => p == block || p.Handler != block.Handler || !p.NormalSuccessors.Contains(block))) continue;
            var first = ReferenceEquals(block.Statements.First(s => s is not (Phi or Nop)), read);
            var value = read.Value;
            while (value is Ir.Convert { Kind: ConvKind.ZeroExtend or ConvKind.SignExtend or ConvKind.Truncate } conversion)
                value = conversion.Operand;
            if (value is not Load load || load.Address.Width != 64 || !Pure(load.Address)) continue;
            var merged = block.Statements.OfType<Phi>().ToDictionary(p => p.Target);
            var address = Expand(load.Address);
            var inputs = ExprMap.Walk(address).OfType<Use>().Where(u => merged.ContainsKey(u.Variable)).ToArray();
            if (inputs.Length == 0 || inputs.Any(u => merged[u.Variable].Sources.Length != block.Predecessors.Count)) continue;
            // 基址和索引可分别合流；同一前驱的所有来源一起代入，不能交叉组合。
            var addresses = Enumerable.Range(0, block.Predecessors.Count).Select(i => Fold.Simplify(Expand(ExprMap.Map(address,
                e => e is Use use && merged.TryGetValue(use.Variable, out var phi) ? new Use(phi.Sources[i], use.Width) : null)))).ToArray();
            if (addresses.Any(e => !Pure(e) || ExprMap.Walk(e).OfType<Use>().Any(u => merged.ContainsKey(u.Variable) || !first && block.Statements.Any(s => s is Define local && local.Target == u.Variable)))) continue;
            // 分别合流的扩展限于变址常量表，以及同一对象加不同的常量（源码是按条件选字段，不是对选出的对象取字段）；
            // 普通字段、数组保留原读取形态，供后续访问器认回。
            var direct = load.Address is Use pointer && merged.ContainsKey(pointer.Variable);
            var critical = block.Predecessors.Any(p => p.NormalSuccessors.Count() != 1);
            if ((critical || !first || !direct && addresses.Any(e => e is not Binary { Op: BinOp.Add, Right: Const, Left: Binary { Op: BinOp.Shl, Right: Const scale } }
                || scale.Value > 3 || (1UL << (int)scale.Value) != (ulong)load.Width / 8))
                && !SelectedAddressLoads.FieldsOfOne(types, addresses, load.Width)) continue;
            // 浮点相等由两条分支组成，编译器只能让偏移合流；有的入边是条件分支的一侧，读取放进这条边上新加的块。
            if (critical && !SplitConditionalEdges(function, block)) continue;
            var sources = new Variable[addresses.Length];
            for (var i = 0; i < sources.Length; i++)
            {
                var parent = block.Predecessors[i];
                sources[i] = fresh(read.Target.Width);
                var last = parent.Statements.LastOrDefault();
                parent.Statements.Insert(parent.Statements.Count - (last is Jump ? 1 : 0),
                    new Define(read.Address, sources[i], ExprMap.Map(read.Value, e => ReferenceEquals(e, load) ? load with { Address = addresses[i] } : null)));
            }
            block.Statements.Remove(read);
            block.Statements.Insert(block.Statements.TakeWhile(s => s is Phi).Count(), new Phi(read.Address, read.Target, sources));
            changed = true;
        }
        return changed;
    }

    /// <summary>
    /// 在条件分支进入合流块的边上加一个只含跳转的块。函数有异常区域时不拆：新块不对应任何原生指令，说不清属于哪个区域。
    /// </summary>
    private static bool SplitConditionalEdges(MachineFunction function, Block merge)
    {
        if (function.Range.HasExceptionRegions || function.Blocks.Any(b => b.Handler is not null)
            || merge.Predecessors.Any(p => p.NormalSuccessors.Count() != 1
                && (p.Statements.LastOrDefault() is not Branch branch || branch.Target == branch.Fallthrough))) return false;
        for (var side = 0; side < merge.Predecessors.Count; side++)
        {
            var parent = merge.Predecessors[side];
            if (parent.Statements.LastOrDefault() is not Branch branch) continue;
            var label = Math.Max(NameSupply.JoinedEdgeBase, function.Blocks.Max(b => b.Start) + 1);
            var edge = new Block(label) { End = label + 1, Statements = [new Jump(branch.Address, merge.Start)] };
            edge.Predecessors.Add(parent);
            edge.Successors.Add(merge);
            parent.Successors[parent.Successors.IndexOf(merge)] = edge;
            merge.Predecessors[side] = edge;
            parent.Statements[^1] = branch.Target == merge.Start ? branch with { Target = label } : branch with { Fallthrough = label };
            function.Blocks.Add(edge);
        }
        function.Renumber();
        return true;
    }

    /// <summary>地址选择之后的判空、边界检查与读取一起移入原分支，不让读取越过检查。</summary>
    private static bool GuardedReads(MachineFunction function, Func<int, Variable> fresh, RuntimeStructLayout layout)
    {
        if (function.Range.HasExceptionRegions || function.Blocks.Any(b => b.Handler is not null || b.IsLandingPad)) return false;
        static Expr Unwrap(Expr value)
        {
            while (value is Ir.Convert { Kind: ConvKind.ZeroExtend or ConvKind.SignExtend or ConvKind.Truncate } conversion) value = conversion.Operand;
            return value;
        }
        bool LengthLoad(Stmt candidate) => candidate is Define length && Unwrap(length.Value) is Load { Width: 32, Address: Binary { Op: BinOp.Add, Right: Const { Value: var offset } } } && offset == (ulong)layout.ArrayMaxLength;
        foreach (var join in function.Blocks)
        {
            var phis = join.Statements.OfType<Phi>().ToDictionary(p => p.Target);
            if (join.IsLandingPad || join.Handler is not null || join.Predecessors.Count < 2 || phis.Count == 0
                || phis.Values.Any(p => p.Sources.Length != join.Predecessors.Count)
                || join.Predecessors.Any(p => p == join || p.Handler is not null || p.NormalSuccessors.ToArray() is not [var next] || next != join)
                || join.Statements.FirstOrDefault(s => s is not (Phi or Nop)) is not Call { Op.Kind: OpKind.NullCheck }) continue;
            var prefix = new List<(Block Block, Stmt Statement)>();
            var current = join;
            var visited = new HashSet<Block>();
            var reading = false;
            var done = false;
            while (!done && visited.Count < 8 && visited.Add(current))
            {
                foreach (var statement in current.Statements.Where(s => s is not (Phi or Nop or Jump)))
                {
                    if (statement is Define read && Unwrap(read.Value) is Load { Address: Use pointer }
                        && phis.ContainsKey(pointer.Variable)) reading = true;
                    else if (reading || statement is not Call { Op.Kind: OpKind.NullCheck or OpKind.BoundsCheck, Defines.Length: 0 }
                        && !LengthLoad(statement))
                    { done = true; break; }
                    prefix.Add((current, statement));
                    if (prefix.Count >= 16) { done = true; break; }
                }
                if (reading || done || current.NormalSuccessors.ToArray() is not [var next] || next.IsLandingPad || next.Handler is not null
                    || next.Predecessors.Count != 1 || next.Statements.Any(s => s is Phi)) break;
                current = next;
            }
            if (!reading) continue;
            var definitions = prefix.Select(p => p.Statement).OfType<Define>().ToArray();
            var results = definitions.ToDictionary(d => d.Target, _ => new List<Variable>());
            for (var side = 0; side < join.Predecessors.Count; side++)
            {
                var path = new PathCopy(v => fresh(v.Width), phis.ToDictionary(p => p.Key, p => p.Value.Sources[side]));
                var parent = join.Predecessors[side];
                var position = parent.Statements.Count - (parent.Statements.LastOrDefault() is Jump ? 1 : 0);
                foreach (var (_, statement) in prefix)
                {
                    parent.Statements.Insert(position++, path.Copy(statement));
                    if (statement is Define define) results[define.Target].Add(path.Map[define.Target]);
                }
            }
            foreach (var (block, statement) in prefix) block.Statements.Remove(statement);
            foreach (var definition in definitions) join.Statements.Insert(0, new Phi(definition.Address, definition.Target, results[definition.Target].ToArray()));
            return true;
        }
        return false;
    }
}
