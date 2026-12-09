using System.Collections.Concurrent;
using Cpp2CS.Ir;
using Cpp2CS.Machine.Algebra;
using Cpp2CS.Machine.Flow;
using Cpp2CS.Machine.Ssa;

namespace Cpp2CS.Front.Arm64;

using Storage = Cpp2CS.Ir.Storage;

public sealed partial class RuntimeHelpers
{
    private readonly ulong? staticFieldsOffset;

    // 从本映像导出读取 klass 的静态字段区。完整叶函数只能从 x0 读出一个指针，再以 x0 返回。
    private ulong? FindStaticFieldsOffset()
    {
        if (!map.Image.Exports.TryGetValue("il2cpp_class_get_static_field_data", out var entry)
            || map.At(entry) is not { Region: CodeRegion.Runtime, ExceptionRegions.Length: 0 } body || body.Start != entry || body.Size < 8
            || map.Image.HasStartupWrite(entry, 8) || map.Word(entry) is not { } load
            || (load & 0xffc003ffu) != 0xf9400000u || map.Word(entry + 4) != 0xd65f03c0u) return null;
        return A64.AccessOffset(load);
    }

    public Symbol? StaticStorage(Symbol? basis, ulong offset) =>
        basis is { Kind: SymbolKind.Class, Value: TypeRef owner } && offset == staticFieldsOffset ? new(SymbolKind.StaticFields, owner) : null;

    // 类构造的入口可以直接转入导出实现，或先对同一 klass 做 Runtime::ClassInit 的完成位检查。
    private bool ClassConstructorEntry(ulong target, ulong exported)
    {
        if (DirectBody(exported) is not { } implementation || DirectBody(target) is not { } entry) return false;
        if (entry == implementation) return true;
        if (map.At(entry) is not { Size: 16, ExceptionRegions.Length: 0 } body || body.Start != entry
            || map.Word(entry) is not { } load || (load & ~31u) != (0xb9400000u | (uint)(layout.ClassCctorFinishedOrNoCctor / 4) << 10)
            || (load & 31) is 0 or > 17 || map.Word(entry + 4) != (0x34000040u | (load & 31))
            || map.Word(entry + 8) != 0xd65f03c0 || map.Word(entry + 12) is not { } jump || !A64.IsB(jump)) return false;
        return DirectBody(A64.Imm26Target(jump, entry + 12)) == implementation;
    }

    public ulong? RaiseImplementation(ulong api) => map.Word(api) == 0xf81f0ffe && map.Word(api + 4) == 0xaa1f03e1
        && map.Word(api + 8) is { } call && A64.IsBl(call) ? DirectBody(A64.Imm26Target(call, api + 8)) : null;

    private readonly ConcurrentDictionary<ulong, bool> returnsX0 = new();
    private ulong? classLayoutInitializer;

    private static readonly Storage X0 = Storage.Gpr(0);
    private static readonly Use InputX0 = new(new Variable(X0, 0), 64);

    private MachineFunction? NativeBody(ulong entry)
    {
        if (map.At(entry) is not { Region: CodeRegion.Runtime, ExceptionRegions.Length: 0 } range || range.Start != entry) return null;
        var machine = new Arm64Machine(map);
        var body = new CfgBuilder(machine, map).Build(entry);
        return NativeBody(machine, body);
    }

    internal static MachineFunction? NativeBody(IInstructionLifter machine, MachineFunction body)
    {
        if (body.Problems.Count != 0 || body.UnresolvedIndirectJumps != 0
            || body.Blocks.SelectMany(b => b.Statements).Any(s => s is Opaque or IndirectJump)) return null;
        return Lowering.Registers(body, machine.Convention, new ConservativeCallModel(machine.Convention), new Read(X0, 64)).Count == 0 ? body : null;
    }

    // 对未识别的原生包装只传递一个寄存器等式；嵌套调用的参数、内存和异常效果仍按未知调用处理。
    public bool ReturnsInputX0(ulong target) => returnsX0.GetOrAdd(target, address =>
    {
        if (DirectBody(address) is not { } entry || CallsOf(entry).Take(2).Count() != 1 || NativeBody(entry) is not { } body) return false;
        var exits = body.Blocks.Where(b => b.NormalSuccessorCount == 0).Select(b => b.Statements.LastOrDefault()).ToArray();
        return exits.Any(s => s is Return) && exits.All(s => s is Trap || s is Return r && r.Value == InputX0);
    });

    // 丢弃 AAPCS64 非易失寄存器在本帧的保存。其他内存操作、访问顺序与控制转移都参与核对。
    private static Stmt[] BodyOf(Block block, CodeMap? map = null) => block.Statements.Where(s => !SavedRegister(s, map)).ToArray();

    private static bool SavedRegister(Stmt statement, CodeMap? map)
    {
        if (statement is not Store { Target.Width: 64, Value: Use { Width: 64, Variable: { Version: 0,
                Storage: { Bank: Bank.Gpr, Index: >= 19 and <= 30 } reg } } } save) return false;
        if (save.Target is FrameAddress { Offset: <= -8 }) return true;
        // 入口的 stp 同时分配帧并保存两字。第二个地址可保留为 (entrySP - n) + 8。
        if (AddressForm.Member(save.Target) is not (FrameAddress { Offset: 0 }, var displacement)
            || map == null || map.At(save.Address)?.Start != save.Address || map.Word(save.Address) is not { } pair
            || (pair & 0xffc003e0u) != 0xa98003e0u) return false;
        var delta = ((int)(pair << 10) >> 25) * 8;
        return delta <= -16 && (unchecked((long)displacement) == delta && reg.Index == (pair & 31)
            || unchecked((long)displacement) == delta + 8 && reg.Index == ((pair >> 10) & 31));
    }

    private static bool Calls(Call call, ulong target) => call.Kind == CallKind.Direct && call.Target is Const c && c.Value == target;
    private static Expr? Argument(Call call, int register) => call.ArgumentIndex(Storage.Gpr(register)) is >= 0 and var i ? call.Arguments[i] : null;
    private static Use? OutputX0(Call call) => Array.IndexOf(call.Results, X0) is >= 0 and var i ? new(call.Defines[i], 64) : null;

    private ulong? ClassFromTypeImplementation()
    {
        if (!map.Image.Exports.TryGetValue("il2cpp_class_from_type", out var api) || DirectBody(api) is not { } entry
            || map.Word(entry) != 0x52800021 || map.Word(entry + 4) is not { } branch || !A64.IsB(branch)) return null;
        return DirectBody(A64.Imm26Target(branch, entry + 4));
    }

    private bool ReferencePredicate(ulong entry)
    {
        // 完整已命名实现：读 method->genericMethod/context.method_inst/type_argv[0]，按 valuetype 分支；
        // 值类型执行 FromIl2CppType(type,true)、InitFromCodegen，再读 klass->has_references。
        if (MatchRuntimeBody(entry, 80, [8, 44, 60], "D15F54E19B766855A33301A80EE448B01314BD2A13E7111A6AAC96D0BD264ED6")
            is not [var context, var convert, var init]) return false;
        return map.At(context) is { Size: 8, ExceptionRegions.Length: 0 } && !map.Image.HasStartupWrite(context, 8)
            && map.Word(context) == 0x91002000 && map.Word(context + 4) == 0xd65f03c0 // &genericMethod->context
            && ClassFromTypeImplementation() is { } from && DirectBody(convert) == from && InitializesClassLayout(init)
            && map.Image.Exports.TryGetValue("il2cpp_class_has_references", out var api) && DirectBody(api) is { } reader
            && map.At(reader) is { Size: >= 40, ExceptionRegions.Length: 0 } control && control.Start == reader && !map.Image.HasStartupWrite(reader, 40)
            // 已安装布局时具名 API 走 tbnz 快边，同样从 klass+ClassBitflags1 的低半字返回 bit 5。
            && Words(reader, 4).Select(w => w.Word).SequenceEqual([0xa9bf4ffeu, 0x91000013u | ((uint)layout.ClassBitflags1 << 10), 0x79400268u, 0x37400088u])
            && map.Word(reader + 28) == 0x53051500 && map.Word(reader + 32) == 0xa8c14ffe && map.Word(reader + 36) == 0xd65f03c0;
    }

    // Class::FromSystemType 从反射对象读取 type，经 FromIl2CppType 转成 klass，初始化它，再返回该 klass。
    // Class::IsAssignableFrom 对两个类调用同一初始化入口。这两个具名使用点限定了内部调用的角色。
    private ulong? FindClassLayoutInitializer()
    {
        var exports = map.Image.Exports;
        if (!exports.TryGetValue("il2cpp_class_from_system_type", out var from) || DirectBody(from) is not { } fromBody
            || ClassFromTypeImplementation() is not { } fromType
            || !exports.TryGetValue("il2cpp_class_is_assignable_from", out var assignable) || DirectBody(assignable) is not { } check
            || NativeBody(fromBody)?.Blocks is not [var block] || BodyOf(block, map) is not
                [Define { Value: Load { Width: 64, Address: Binary { Op: BinOp.Add, Left: var input, Right: Const headerOffset } } } read,
                 Call conversion, Call { Kind: CallKind.Direct, Target: Const initializer } init, Return ret]
            || headerOffset.Value != (ulong)layout.ObjectHeaderSize
            || input != InputX0 || !Calls(conversion, fromType) || Argument(conversion, 0) != new Use(read.Target, 64)
            || Argument(conversion, 1) is not Const { Value: 1 } || OutputX0(conversion) is not { } klass || Argument(init, 0) != klass || ret.Value != klass
            || CallsOf(check).Take(2).ToArray() is not [var first, var second] || first != initializer.Value || second != first) return null;
        return initializer.Value;
    }

    private bool InitializesClassLayout(ulong target)
    {
        if (classLayoutInitializer is not { } initializer || DirectBody(target) is not { } entry || CallsOf(entry).Take(4).ToArray() is not [var first, var second, var third] || first != initializer
            || !map.Image.Exports.TryGetValue("il2cpp_gchandle_get_target", out var handle) || DirectBody(handle) is not { } getTarget || second != getTarget
            || !map.Image.Exports.TryGetValue("il2cpp_raise_exception", out var raise) || DirectBody(raise) is not { } api || RaiseImplementation(api) is not { } raises || third != raises
            || NativeBody(entry) is not { Blocks.Count: 3 } body
            || BodyOf(body.EntryBlock, map) is not [Call init, Define { Value: Ir.Convert { Kind: ConvKind.ZeroExtend, Operand: Load
                { Width: 32, Address: Binary { Op: BinOp.Add, Left: var klass, Right: Const handleOffset } } read } } handleValue, Branch branch]
            || handleOffset.Value != (ulong)layout.ClassInitializationExceptionGCHandle
            || !Calls(init, initializer) || Argument(init, 0) != InputX0 || klass != InputX0 || !body.EntryBlock.HasBranchSuccessors(branch)) return false;

        var condition = Fold.Simplify(ExprMap.Map(branch.Condition, e => e is Use u && u.Variable == handleValue.Target && u.Width == read.Width ? read : null));
        if (BitCondition<Load>.Parse(condition) is not { FullZeroSide: { } clear } test || test.Source != read) return false;
        var success = body.EntryBlock.Successors[clear];
        var failure = body.EntryBlock.Successors[1 - clear];
        return success.NormalSuccessorCount == 0 && BodyOf(success) is [Return ret] && ret.Value == InputX0
            && failure.NormalSuccessorCount == 0 && BodyOf(failure) is [Call get, Call throwing]
            && Calls(get, getTarget) && Argument(get, 0) == new Use(handleValue.Target, 64)
            && Calls(throwing, raises) && OutputX0(get) is { } exception && Argument(throwing, 0) == exception && Argument(throwing, 1) is Const { Value: 0 };
    }
}
