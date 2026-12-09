namespace Cpp2CS.Front.Arm64;

public sealed partial class RuntimeHelpers
{
    internal bool GenericHasValueBody(IReadOnlyList<uint> w) => GenericHasValueBody(w, layout);

    internal static bool GenericHasValueBody(IReadOnlyList<uint> w, RuntimeStructLayout layout) => w.Count == 15
        && w[0] == (0xb9400008u | (uint)((layout.ClassByvalArg + 8) / 4) << 10)
        && w[1] == 0x37f800a8 // tbnz w8, 31, value
        && w[2] == 0xf9400028 // ldr x8, [x1]
        && w[3] == 0xf100011f // cmp x8, 0
        && w[4] == 0x1a9f07e0 // cset w0, ne
        && w[5] == 0xd65f03c0
        && w[6] == (0xf9400008u | (uint)(layout.ClassGenericClass / 8) << 10)
        && w[7] == 0xb4000068 // cbz x8, present
        && w[8] == (0x39400008u | (uint)layout.ClassBitflags1 << 10)
        && w[9] == 0x37180068 // tbnz w8, 3, nullable
        && w[10] == 0x52800020 // mov w0, 1
        && w[11] == 0xd65f03c0
        && w[12] == 0x39400028 // ldrb w8, [x1]
        && w[13] == 0x7100011f // cmp w8, 0
        && w[14] == 0x17fffff6; // b compare-result

    internal bool ConstrainedCallBody(IReadOnlyList<uint> w) => ConstrainedCallBody(w, layout);

    internal static bool ConstrainedCallBody(IReadOnlyList<uint> w, RuntimeStructLayout layout) => w.Count >= 67
        && w[3] == (0xb9400008u | (uint)((layout.ClassByvalArg + 8) / 4) << 10)
        && w[6] == 0xaa0303f6
        && w[7] == 0xaa0103f5
        && w[8] == 0x37f80148
        && w[9] == 0xf94002d6
        && w[15] == (0xa9400000u | (uint)(layout.MethodVirtualPointer / 8) << 15 | 5u << 10)
        && w[18] == (0xf94002a8u | (uint)(layout.MethodKlass / 8) << 10)
        && w[19] == 0xeb00011f
        && w[30] == 0xf94002a8
        && w[31] == (0xf94002a5u | (uint)(layout.MethodInvoker / 8) << 10)
        && w[40] == 0xd61f00a0
        && w[56] == 0x92800008
        && w[57] == 0xa90022e0
        && w[58] == (0xb9400002u | (uint)(layout.ClassStackSlotSize / 4) << 10);

    internal bool UnboxAnyBody(IReadOnlyList<uint> w) => UnboxAnyBody(w, layout);

    internal static bool UnboxAnyBody(IReadOnlyList<uint> w, RuntimeStructLayout layout) => w.Count >= 49
        && w[2] == (0xb9400028u | (uint)((layout.ClassByvalArg + 8) / 4) << 10)
        && w[3] == 0xaa0203f5
        && w[6] == 0x37f800e8
        && w[13] == (0xf9400268u | (uint)(layout.ClassGenericClass / 8) << 10)
        && w[15] == (0x39400268u | (uint)layout.ClassBitflags1 << 10)
        && w[16] == 0x37180228
        && w[19] == (0xf9400269u | (uint)(layout.ClassElementClass / 8) << 10)
        && w[20] == (0xf9400108u | (uint)(layout.ClassElementClass / 8) << 10)
        && w[21] == 0xeb09011f
        && w[28] == 0xf90002a0
        && w[30] == 0xaa1503e0
        && w[32] == 0xd65f03c0;
}
