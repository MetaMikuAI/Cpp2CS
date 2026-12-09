using Cpp2CS.Ir;
using Cpp2CS.Kernel.Models.Values;

namespace Cpp2CS.Kernel.Lowering;

internal sealed partial class BodyBuilder
{
    // RCpc 读取与 release 写入可以由 CLI 的 volatile 访问或对应原语表达。RCsc 读取还约束前面的
    // release，CLI 的 acquire 契约本身不足以保留这一顺序。丢弃到零寄存器的读取也不能消掉。
    private void LowerOrdered(OrderedAccess access, IReadOnlyList<Sym> operands, List<ManagedStatement> output)
    {
        string? reason;
        if (access.Order is not (MemoryOrder.AcquireRCpc or MemoryOrder.Release))
            reason = access.Order == MemoryOrder.AcquireRCsc ? "CLI acquire 不保证此前 release 与本次 RCsc 读取的顺序" : "丢弃结果的原子观测不能省略";
        else if (oracle.AtomicIntegerField(operands[0], access.Width) is not { } location)
            reason = "未证明单一托管字段的类型、宽度和自然对齐";
        else if (LocationValue(location, access.Address, store: access.Stored is not null) is not FieldValue { Accessor: null, Pending: null } field)
            reason = "字段地址不能直接取得";
        else
        {
            var write = access.Stored is not null;
            var stored = write ? View(operands[1], field.Type, access.Address) : null;
            var result = write ? null : Local(values.ReadsAt(access).Single(r => r.Order != MemoryOrder.None), field.Type);
            // ECMA-335 I.12.6.6：自然对齐且不宽于原生字长的标量读写是原子的。
            if (access.Width <= 32)
            {
                output.Add(new ManagedVolatileField(access.Address, field, stored, result));
                return;
            }
            var address = new AddressValue(field);
            var routine = write ? types.CorlibMethod("System.Threading.Volatile", "Write", address.Type, field.Type)
                : types.CorlibMethod("System.Threading.Volatile", "Read", address.Type);
            if (routine is { Method.IsStatic: true } && !routine.Method.Owner.Methods.Any(m => m.Name == ".cctor")
                && !routine.Method.Equals(analysis.Method.Method) && (write ? ManagedTypes.IsVoid(routine.Method.ReturnType) : routine.Method.ReturnType.Equals(field.Type)))
            {
                var args = stored is not null ? new ManagedValue[] { address, stored } : [address];
                output.Add(new ManagedCall(access.Address, new(routine, null, args, false), result));
                return;
            }
            reason = "匹配的 Volatile 原语不可用或具有额外类型初始化";
        }
        var message = $"有序内存 {access.Order}/{access.Width}：{reason}";
        output.Add(Fail(access.Address, message, false, "recovery.MemoryOrder").Value);
    }
}
