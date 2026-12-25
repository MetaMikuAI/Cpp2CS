using Cpp2CS.Facts;
using Cpp2CS.Ir;
using Cpp2CS.Machine.Ssa;

namespace Cpp2CS.Idioms;

internal static class SymbolsPass
{
    /// <summary>改写元数据读取为符号；有改写时为 true。</summary>
    internal static bool Symbols(this IdiomState state, bool rgctx)
    {
        var dominators = Dominators.Compute(state.function);
        var ownDefinition = state.self?.Method;
        var any = false;
        while (true)
        {
            var changed = false;
            Expr? Map(Expr e)
            {
                // FieldInfo 表按声明顺序排列，每项包含 name/type/parent/offset/token，共 32 字节。
                if (e is Load { Width: 64, Address: Binary { Op: BinOp.Add, Left: Symbol { Kind: SymbolKind.Class, Value: DefinitionRef fieldOwner }, Right: Const { Value: var classFieldsOffset } } } && classFieldsOffset == (ulong)state.facts.RuntimeLayout.ClassFields && fieldOwner.Definition.Fields.Count > 0)
                {
                    changed = true;
                    return new Symbol(SymbolKind.Field, new FieldRef(fieldOwner.Definition.Fields[0], fieldOwner));
                }

                if (e is Binary { Op: BinOp.Add, Left: Symbol { Kind: SymbolKind.Field, Value: FieldRef field }, Right: Const fieldOffset } && field.DeclaringType is DefinitionRef fieldType && fieldOffset.Value % (ulong)state.facts.RuntimeLayout.FieldInfoSize == 0 && fieldType.Definition.Fields.ToList().IndexOf(field.Field) + (long)fieldOffset.Value / (long)state.facts.RuntimeLayout.FieldInfoSize is var fieldIndex && fieldIndex >= 0 && fieldIndex < fieldType.Definition.Fields.Count)
                {
                    changed = true;
                    return new Symbol(SymbolKind.Field, new FieldRef(fieldType.Definition.Fields[(int)fieldIndex], fieldType));
                }

                // &klass->byval_arg 就是这个类的 Il2CppType：较新的生成代码对核心类的 typeof 这样取，不经过元数据槽位。
                if (e is Binary { Op: BinOp.Add, Left: Symbol { Kind: SymbolKind.Class, Value: TypeRef described }, Right: Const { Value: var typeOffset } } && typeOffset == (ulong)state.facts.RuntimeLayout.ClassByvalArg)
                {
                    changed = true;
                    return new Symbol(SymbolKind.Type, described);
                }

                // RGCTX 已解析为元数据表后，判空只决定运行时的延迟初始化；托管体使用初始化后的表。
                if (e is Compare { Cond: Cond.Eq or Cond.Ne, Left: Symbol { Kind: SymbolKind.Rgctx, Value: RgctxTable guardTable }, Right: Const { Value: 0 } } guard && state.facts.Registrations.Rgctx.TryGetValue((guardTable.Image, guardTable.Token), out var entries) && entries.Length > 0)
                {
                    changed = true;
                    state.Result.Hit(Template.MethodRgctxGuard);
                    return Expr.C(guard.Cond == Cond.Ne ? 1UL : 0UL, 1);
                }

                // MethodInfo.slot（uint16）：泛型实例与定义相同，取元数据中的槽位
                if (e is Load { Width: 16, Address: Binary { Op: BinOp.Add, Left: Symbol { Kind: SymbolKind.Method, Value: MethodRef slotted }, Right: Const { Value: var methodSlotOffset } } } && methodSlotOffset == (ulong)state.facts.RuntimeLayout.MethodSlot && slotted.Method.Slot is >= 0 and < 0xFFFF)
                {
                    state.Result.Hit(Template.MethodSlot);
                    changed = true;
                    return Expr.C((ulong)slotted.Method.Slot, 16);
                }

                if (e is not Load { Width: 64 } load)
                    return null;
                if (load.Address is Const address && state.facts.Usages.At(address.Value) is { } slot)
                {
                    state.Result.ReadSlots.Add(address.Value);
                    state.Result.Hit(Template.MetadataSlot);
                    changed = true;
                    var symbol = new Symbol(SymbolOfPass.SymbolOf(slot.Usage.Kind), slot.Usage.Value);
                    return symbol;
                }

                // 运行时启动时就填好的核心类，读之前不需要初始化元数据。
                if (load.Address is Const entry && state.facts.DefaultClasses.At(entry.Value) is { } core)
                {
                    state.Result.Hit(Template.MetadataSlot);
                    changed = true;
                    return new Symbol(SymbolKind.Class, core);
                }

                var (basis, offset) = SplitPass.Split(load.Address);
                // InitClass 返回它的实参：经结果读 RGCTX 与直接读类元数据相同。
                if (basis is Use initialized && state.defs.Raw(initialized.Variable) is Symbol { Kind: SymbolKind.Class } subject) basis = subject;
                var own = basis is Use { Variable: { Version: 0 } v } && v.Storage == state.selfMethodInfo && ownDefinition is not null;
                Symbol? found = (basis, offset) switch
                {
                    (Symbol { Kind: SymbolKind.Class } c, var o) when o == (ulong)state.facts.RuntimeLayout.ClassStaticFields => new Symbol(SymbolKind.StaticFields, c.Value),
                    (Symbol { Kind: SymbolKind.Method, Value: MethodRef m }, var o) when o == (ulong)state.facts.RuntimeLayout.MethodKlass => new Symbol(SymbolKind.Class, m.DeclaringType),
                    (_, var o) when o == (ulong)state.facts.RuntimeLayout.MethodKlass && own => new Symbol(SymbolKind.Class, state.instance?.DeclaringType ?? GenericFormPass.GenericForm(ownDefinition!.Owner)),
                    (Symbol { Kind: SymbolKind.Method, Value: MethodRef m }, var o) when rgctx && o == (ulong)state.facts.RuntimeLayout.MethodRgctxData => new Symbol(SymbolKind.Rgctx, TablePass.Table(m)),
                    (_, var o) when rgctx && own && o == (ulong)state.facts.RuntimeLayout.MethodRgctxData => new Symbol(SymbolKind.Rgctx, new RgctxTable(ownDefinition!.Owner.Assembly, ownDefinition.Token, ownDefinition.ToString(), state.instance?.TypeArguments, state.instance?.MethodArguments)),
                    (Symbol { Kind: SymbolKind.Class, Value: DefinitionRef t }, var o) when rgctx && o == (ulong)state.facts.RuntimeLayout.ClassRgctxData => new Symbol(SymbolKind.Rgctx, TablePass.Table(t)),
                    (Symbol { Kind: SymbolKind.Rgctx, Value: RgctxTable table }, var o) when o % 8 == 0 => state.Entry(table, (int)(o / 8)),
                    _ => null,
                };
                if (found is null)
                    return null;
                state.Result.Hit(found.Kind switch
                {
                    SymbolKind.StaticFields => Template.StaticFields,
                    SymbolKind.Rgctx => Template.RgctxData,
                    _ when basis is Symbol { Kind: SymbolKind.Rgctx } => Template.RgctxEntry,
                    _ => Template.MethodClass,
                });
                changed = true;
                return found;
            }

            foreach (var block in state.function.Blocks)
                for (var i = 0; i < block.Statements.Count; i++)
                    block.Statements[i] = ExprMap.MapOperands(block.Statements[i], e => ExprMap.Map(e, Map));
            if (!changed)
                break;
            any = true;
            Propagate.Run(state.function, dominators);
        }
        return any;
    }
}
