using Cpp2CS.Facts;
using Cpp2CS.Ir;
using Cpp2CS.Machine.Flow;
using Cpp2CS.Machine.Storage;

namespace Cpp2CS.Idioms;

/// <summary>
/// 完全共享泛型的不透明值。T 的大小和种类只有运行时元数据可知，codegen 只经地址操作它：
/// 句柄对值类型是数据指针，对引用类型是引用本身；形参地址写成 isValue(T) ? h : &amp;saved，invoker 槽写成 isValue(T) ? a : *a。
/// 这里把类元数据、动态分配和表示转换命名一次：动态分配成为类型为 T 的局部，两种转换都归一为同一个句柄，
/// 按 sizeof(T) 的复制和清零成为对 T 位置的操作。下游只按位置处理 T，不再观察这些写法。
/// </summary>
internal static class SharedValuesPass
{
    internal static bool SharedValues(this IdiomState state)
    {
        var changed = NameClassProperties(state);
        if (changed) state.defs = new(state.function, state.facts.RuntimeLayout);
        if (NameAllocations(state)) { changed = true; state.defs = new(state.function, state.facts.RuntimeLayout); }
        changed |= ValueSelections(state);
        changed |= ValueBranches(state);
        changed |= FieldWrites(state);
        changed |= CopyOperations(state);
        return changed;
    }

    private static bool NameClassProperties(IdiomState state)
    {
        var changed = false;
        Expr? Name(Expr part)
        {
            switch (part)
            {
                case Load { Width: 32 } load when state.defs.Expand(load.Address) is Binary { Op: BinOp.Add, Left: Symbol { Kind: SymbolKind.Class, Value: TypeRef type },
                        Right: Const { Value: var stackSlotOffset } } && state.facts.RuntimeLayout.ClassStackSlotSize >= 0
                    && stackSlotOffset == (ulong)state.facts.RuntimeLayout.ClassStackSlotSize:
                    changed = true;
                    return new ClassProperty(type, ClassPropertyKind.StackSlotSize, 32);
                case Compare when IsValueTest(state.defs.Expand(part), state.facts.RuntimeLayout) is { } test:
                    changed = true;
                    return test;
                default:
                    return null;
            }
        }
        foreach (var block in state.function.Blocks)
            for (var i = 0; i < block.Statements.Count; i++)
                if (ExprMap.Operands(block.Statements[i]).SelectMany(ExprMap.Walk).Any(e => e is Load or Compare))
                {
                    var before = changed;
                    changed = false;
                    var rewritten = ExprMap.MapOperands(block.Statements[i], e => ExprMap.Map(e, Name));
                    if (changed) block.Statements[i] = rewritten;
                    changed |= before;
                }
        return changed;
    }

    /// <summary>类的 byval_arg 标志最高位是值类型位；条件按该位取两值时方向相反即值类型测试。</summary>
    private static Expr? IsValueTest(Expr condition, RuntimeStructLayout layout)
    {
        var loads = ExprMap.Walk(condition).OfType<Load>().Distinct().ToArray();
        if (loads is not [{ Width: 32, Address: Binary { Op: BinOp.Add, Left: Symbol { Kind: SymbolKind.Class, Value: TypeRef type },
                Right: Const flagLoad } } flag]) return null;
        if (flagLoad.Value != (ulong)(layout.ClassByvalArg + 8)) return null;
        var value = DirectionPass.Direction(condition, e => e == flag ? Expr.C(0x80000000, 32) : null);
        var other = DirectionPass.Direction(condition, e => e == flag ? Expr.C(0, 32) : null);
        if (value is not (0 or 1) || other != 1 - value) return null;
        var test = new ClassProperty(type, ClassPropertyKind.IsValueType, 1);
        return value == 0 ? test : new Not(test);
    }

    private static TypeRef? SlotSizeOf(Expr expanded) => expanded switch
    {
        ClassProperty { Kind: ClassPropertyKind.StackSlotSize } size => size.Type,
        Ir.Convert { Kind: ConvKind.ZeroExtend or ConvKind.Truncate } conversion => SlotSizeOf(conversion.Operand),
        Extract { Low: 0 } extract => SlotSizeOf(extract.Operand),
        _ => null,
    };

    private static Expr? StackSizeBeforeAlign(IdiomState state, Expr expr)
    {
        Expr? UnwrapClamp(Expr candidate, Func<Variable, Phi?> phis)
        {
            var expanded = state.defs.Expand(candidate);
            if (expanded is Binary { Op: BinOp.Add, Left: var size, Right: Const { Value: 15 } }) return size;
            if (expanded is Select select && IsClampConst(state.defs.Expand(select.False)))
                return UnwrapClamp(select.True, phis);
            if (expanded is Select selectRev && IsClampConst(state.defs.Expand(selectRev.True)))
                return UnwrapClamp(selectRev.False, phis);
            if (expanded is Use use && phis(use.Variable) is { Sources: [var a, var b] })
            {
                if (IsClampConst(state.defs.Expand(new Use(b, 64)))) return UnwrapClamp(new Use(a, 64), phis);
                if (IsClampConst(state.defs.Expand(new Use(a, 64)))) return UnwrapClamp(new Use(b, 64), phis);
            }
            return null;
        }
        static bool IsClampConst(Expr e) => e is Const { Value: 0x0ffffffffffffff0 or 0xfffffffffffffff0 };
        var byTarget = state.function.Blocks.SelectMany(b => b.Statements).OfType<Phi>().ToDictionary(p => p.Target);
        return UnwrapClamp(expr, v => byTarget.GetValueOrDefault(v));
    }

    private static bool IsStackOrigin(Expr expr) => expr switch
    {
        FrameAddress or StackAllocation => true,
        Binary { Op: BinOp.Add, Left: var left, Right: Const } => IsStackOrigin(left),
        Binary { Op: BinOp.Sub, Left: var left } => IsStackOrigin(left),
        _ => false,
    };

    /// <summary>向下分配一个按 16 字节对齐的 stackslot_size(T)：T 的局部。</summary>
    private static bool NameAllocations(IdiomState state)
    {
        var changed = false;
        foreach (var block in state.function.Blocks)
            for (var i = 0; i < block.Statements.Count; i++)
            {
                if (block.Statements[i] is not Define { Value: Binary { Op: BinOp.Sub, Left: var from, Right: var aligned } } define
                    || state.defs.Expand(aligned) is not Binary { Op: BinOp.And, Left: var unaligned, Right: Const { Value: 0x1fffffff0 or 0xfffffffffffffff0 } }
                    || StackSizeBeforeAlign(state, unaligned) is not { } size
                    || SlotSizeOf(state.defs.Expand(size)) is not { } type
                    || !IsStackOrigin(state.defs.Expand(from))) continue;
                block.Statements[i] = define with { Value = new StackAllocation(define.Address, type) };
                changed = true;
            }
        return changed;
    }

    private static (TypeRef Type, Expr Value, Expr Reference)? ValueSelection(Select select) => select.Condition switch
    {
        ClassProperty { Kind: ClassPropertyKind.IsValueType } test => (test.Type, select.True, select.False),
        Not { Operand: ClassProperty { Kind: ClassPropertyKind.IsValueType } test } => (test.Type, select.False, select.True),
        _ => null,
    };

    /// <summary>isValue(T) ? h : &amp;saved（saved 保存 h）与 isValue(T) ? a : *a 都是同一个句柄。</summary>
    private static bool ValueSelections(IdiomState state)
    {
        FrameModel? model = null;
        var changed = false;
        foreach (var block in state.function.Blocks)
            for (var i = 0; i < block.Statements.Count; i++)
            {
                var index = i;
                var rewritten = false;
                Expr? Handle(Expr part)
                {
                    if (part is not Select select || ValueSelection(select) is not var (_, value, reference)) return null;
                    var handle = state.defs.Expand(value);
                    if (!Holds(state, ref model, block, index, reference, value, handle)) return null;
                    rewritten = true;
                    return value;
                }
                var statement = ExprMap.MapOperands(block.Statements[i], e => ExprMap.Map(e, Handle));
                if (!rewritten && block.Statements[i] is Define { Value: Select { Condition: ClassProperty or Not } selection } && ValueSelection(selection) is not null)
                    state.Reject("shared.selection", block.Statements[i].Address, "值类型选择的两侧不是同一个句柄");
                if (!rewritten) continue;
                block.Statements[i] = statement;
                changed = true;
                model = null;
            }
        return changed;
    }

    /// <summary>
    /// 引用类型一侧的表示是不是同一个句柄：从句柄处取出的引用，或存着这个句柄的保存槽的地址。
    /// 句柄 value 展开为 handle，用在 block 的第 index 条语句处，或只有纯定义的 arm 里。
    /// </summary>
    private static bool Holds(IdiomState state, ref FrameModel? model, Block block, int index, Expr reference, Expr value, Expr handle, Block? arm = null)
    {
        var place = state.defs.Expand(reference);
        if (place == new Load(handle, 64)) return true;
        // 句柄刚从保存槽里取出来：取出之后槽没有再写过，存着的还是它。
        if (handle == new Load(place, 64) && (value is Load || value is Use { Variable: var taken } && (Defines(arm?.Statements, taken)
            || block.Statements.FindIndex(s => s is Define d && d.Target == taken) is >= 0 and var at && at < index && block.Statements.Skip(at + 1).Take(index - at - 1).All(s => s is Define or Nop)))) return true;
        model ??= new FrameModel(state.function, state.owner.CallEffects);
        // 保存槽的地址只作为形参地址传出，被调方不改写它。
        return model.Slot(reference) is { } saved && model.Reach(block, index, saved, 8, throughCalls: true) is { Complete: true, Stores: [var store] }
            && state.defs.Expand(store.Value) == handle;
        static bool Defines(IEnumerable<Stmt>? statements, Variable variable) => statements?.Any(s => s is Define d && d.Target == variable) == true;
    }

    /// <summary>按值类型分支、两臂只有纯定义、合流值都是同一句柄的两种表示时，分支没有托管意义。</summary>
    private static bool ValueBranches(IdiomState state)
    {
        FrameModel? model = null;
        var changed = false;
        foreach (var head in state.function.Blocks)
        {
            if (head.Statements.LastOrDefault() is not Branch branch || head.NormalSuccessors.ToArray() is not [var taken, var fallthrough]) continue;
            var polarity = branch.Condition switch
            {
                ClassProperty { Kind: ClassPropertyKind.IsValueType } => true,
                Not { Operand: ClassProperty { Kind: ClassPropertyKind.IsValueType } } => false,
                _ => (bool?)null,
            };
            if (polarity is not { } valueTaken) continue;
            var (value, reference) = valueTaken ? (taken, fallthrough) : (fallthrough, taken);
            static bool Arm(Block arm, Block head) => arm.Predecessors is [var only] && only == head && !arm.IsLandingPad
                && arm.Statements.All(s => s is Define or Nop or Jump);
            // 两臂之一可以是空的：分支的那一侧直接进入合流。
            var join = Arm(reference, head) && reference.NormalSuccessors.ToArray() is [var after] ? after : reference;
            if (value != join && (!Arm(value, head) || value.NormalSuccessors.ToArray() is not [var other] || other != join) || value == reference) continue;
            var valueEdge = join.Predecessors.IndexOf(value == join ? head : value);
            var referenceEdge = join.Predecessors.IndexOf(reference == join ? head : reference);
            if (valueEdge < 0 || referenceEdge < 0) continue;
            var same = join.Statements.OfType<Phi>().All(phi =>
            {
                var chosen = new Use(phi.Sources[valueEdge], phi.Target.Width);
                var handle = state.defs.Expand(chosen);
                var held = new Use(phi.Sources[referenceEdge], phi.Target.Width);
                return handle == state.defs.Expand(held) || phi.Target.Width == 64 && Holds(state, ref model, head, head.Statements.Count - 1, held, chosen, handle, value == join ? null : value);
            });
            if (!same)
            {
                state.Reject("shared.branch", branch.Address, "值类型分支的合流值不是同一句柄");
                continue;
            }
            head.Statements[^1] = new Jump(branch.Address, value.Start);
            MachineFunction.RemoveEdge(head, reference);
            model = null;
            changed = true;
        }
        return changed;
    }

    /// <summary>经 FieldInfo 写字段的模板展开成字段地址加写入，之后与内联的形式相同。</summary>
    private static bool FieldWrites(IdiomState state)
    {
        var convention = state.facts.Abi.Convention;
        var changed = false;
        foreach (var block in state.function.Blocks)
            for (var i = 0; i < block.Statements.Count; i++)
            {
                if (block.Statements[i] is not Call { Op: null, Target: Const target, Kind: CallKind.Direct or CallKind.Tail } call
                    || state.facts.Patterns.SharedFieldTemplateWidth(target.Value) is not (var width and not 0)) continue;
                if (call.Integer(0, convention) is not { } receiver || call.Integer(1, convention) is not { } field || call.Integer(2, convention) is not { } value) continue;
                var address = state.Fresh();
                var writes = new List<Stmt>
                {
                    new Call(call.Address, CallKind.Direct, Expr.C(0, 64))
                    {
                        Op = new(OpKind.FieldAddress, null), Arguments = [receiver, field], Sources = [convention.IntegerArgument(0), convention.IntegerArgument(1)],
                        Results = [address.Storage], Defines = [address],
                    },
                };
                if (width > 0) writes.Add(new Store(call.Address, new Use(address, 64), Fold.Simplify(new Extract(value, 0, width))));
                else if (call.Integer(3, convention) is { } size)
                    writes.Add(new Call(call.Address, CallKind.Direct, Expr.C(0, 64))
                    {
                        Op = new(OpKind.Import, "memcpy"), Arguments = [new Use(address, 64), value, size],
                        Sources = [convention.IntegerArgument(0), convention.IntegerArgument(1), convention.IntegerArgument(2)],
                    });
                else continue;
                // 模板返回 void，原调用保守定义的寄存器只是被破坏，后续调用仍按寄存器状态引用它们。
                writes.AddRange(call.Defines.OfType<Variable>().Select(v => new Define(call.Address, v, new Unknown("字段写入模板未定义返回寄存器", v.Width, UnknownKind.Clobbered))));
                if (call.Kind == CallKind.Tail) writes.Add(new Return(call.Address));
                block.Statements.RemoveAt(i);
                block.Statements.InsertRange(i, writes);
                i += writes.Count - 1;
                changed = true;
            }
        return changed;
    }

    /// <summary>按 stackslot_size(T) 的复制与清零是对 T 位置的操作。</summary>
    internal static bool CopyOperations(IdiomState state)
    {
        var changed = false;
        var phis = state.All.OfType<Phi>().ToDictionary(p => p.Target);
        // 大小在循环外读一次，寄存器不够时绕着循环搬：各来源都是同一个类型的大小就是它。
        TypeRef? CopiedType(Expr size)
        {
            var (types, seen) = (new HashSet<TypeRef?>(), new HashSet<Variable>());
            for (var pending = new Stack<Expr>([size]); pending.TryPop(out var next);)
                if (state.defs.Expand(next) is var whole && whole is Use use && phis.TryGetValue(use.Variable, out var phi))
                {
                    if (seen.Add(use.Variable)) foreach (var source in phi.Sources) pending.Push(new Use(source, use.Width));
                }
                else types.Add(SlotSizeOf(whole));
            return types.Count == 1 ? types.Single() : null;
        }
        foreach (var block in state.function.Blocks)
            for (var i = 0; i < block.Statements.Count; i++)
            {
                if (block.Statements[i] is not Call { Op: { Kind: OpKind.Import, Operand: string symbol }, Arguments: [var target, var source, var size] } call
                    || CopiedType(size) is not { } type) continue;
                if (symbol is "memcpy" or "memmove")
                    block.Statements[i] = call with { Op = new(OpKind.CopyGenericValue, type), Arguments = [target, source], Sources = [] };
                else if (symbol == "memset" && state.defs.Expand(source) is Const { Value: 0 })
                    block.Statements[i] = call with { Op = new(OpKind.ClearGenericValue, type), Arguments = [target], Sources = [] };
                else continue;
                changed = true;
            }
        return changed;
    }
}
