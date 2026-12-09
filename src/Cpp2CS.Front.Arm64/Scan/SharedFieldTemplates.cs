namespace Cpp2CS.Front.Arm64;

/// <summary>
/// IL2CPP 的共享字段写入模板 il2cpp_codegen_write_instance_field_data：(obj, FieldInfo, value[, size])。
/// 偏移只在运行时可知，经 FieldInfo 求字段地址，再写入固定宽度的值或按运行时大小复制，随后通知 GC。
/// </summary>
public static class SharedFieldTemplates
{
    /// <summary>固定宽度写保留的输入低位及内存宽度。Width 为 null 表示使用独立的 size 参数复制。</summary>
    public readonly record struct FieldWrite(int? Width, int InputBits);

    public static FieldWrite? Write(CodeMap code, RuntimeHelpers helpers, Func<ulong, bool> hasKnownCallIdentity, ulong address)
    {
        uint W(int offset) => code.Word(address + (uint)offset) ?? 0;
        ulong Target(int offset) => A64.Imm26Target(W(offset), address + (uint)offset);
        if (code.Image.Machine != ImageMachine.Arm64 || W(0) != 0xa9be57fe || W(4) != 0xa9014ff4
            || code.At(address) is not { ExceptionRegions.Length: 0 } body || body.Start != address || hasKnownCallIdentity(address)) return null;
        // 这对 stp/ldp 保存 x19、x20、x21。FieldInfo、对象及待写值必须独占其一，并在各次调用后沿用。
        static uint Move(int destination, int source) => 0xaa0003e0u | (uint)source << 16 | (uint)destination;
        var field = A64.Rd(W(8));
        var receiver = A64.Rd(W(12));
        var value = A64.Rd(W(24));
        var store = W(44);
        var bytes = A64.AccessSize(store);
        if (body.Size >= 72 && field is >= 19 and <= 21 && receiver is >= 19 and <= 21 && value is >= 19 and <= 21
            && field != receiver && field != value && receiver != value
            && W(8) == Move(field, 1) && W(12) == Move(receiver, 0) && W(16) == (0x52800001u | (uint)bytes << 5)
            && W(20) == Move(0, field) && A64.IsBl(W(28)) && code.Word(Target(28)) == 0xd65f03c0
            && W(32) == Move(0, receiver) && W(36) == Move(1, field) && A64.IsBl(W(40))
            && helpers.InternalCall(Target(40)).Kind == HelperKind.FieldAddress
            && (store & 0x3fffffffu) == (0x39000000u | (uint)value) // STR{B,H,W,X} [x0], offset 0
            && W(48) == Move(1, 0) && W(52) == (0xf9400400u | (uint)field << 5) && W(56) == 0xa9414ff4
            && W(60) == 0xaa1f03e2 && W(64) == 0xa8c257fe && A64.IsB(W(68))
            && helpers.BarrierAt(Target(68)) is { Destination: 1, StoredValue: null })
        {
            if (W(24) == ((bytes == 8 ? 0xaa0203e0u : 0x2a0203e0u) | (uint)value)) return new(bytes * 8, bytes * 8);
            if (bytes == 1 && W(24) == (0x12000040u | (uint)value)) return new(8, 1); // AND Wvalue, W2, #1
        }
        if (body.Size >= 52 && W(8) == 0xaa0203f3 && W(12) == 0x2a0303f4 && A64.IsBl(W(16))
            && helpers.InternalCall(Target(16)).Kind == HelperKind.FieldAddress
            && W(20) == 0xaa1303e1 && W(24) == 0xaa1403e2 && W(28) == 0xaa0003f5
            && A64.IsBl(W(32)) && code.At(Target(32))?.Import == "memcpy"
            && W(36) == 0xa9414ff4 && W(40) == 0xaa1503e0 && W(44) == 0xa8c257fe
            && A64.IsB(W(48)) && helpers.BarrierAt(Target(48)) is { Destination: 0, StoredValue: null }) return new(null, 0);
        return null;
    }
}
