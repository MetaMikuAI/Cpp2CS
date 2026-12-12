using System.Runtime.InteropServices;

namespace Cpp2CS.Judge.Differential;

/// <summary>
/// libunicorn（2.x，x86-64）最小 P/Invoke 封装，专供 P3.1 单指令差分测试使用。
/// 寄存器编号与已安装的 Unicorn 2.x x86_const 一致。
/// </summary>
internal sealed class UnicornX64 : IDisposable
{
    private const int ArchX86 = 4;
    private const int Mode64 = 8;

    public const int RegRip = 41;
    public const int RegEflags = 25;
    public const int RegFsBase = 250;
    public const int RegGsBase = 251;

    // 顺序严格对应 X64Registers（Bank.Gpr 0..15 = rax..r15）
    public static readonly int[] GprIds =
    [
        35,  // 0: RAX
        38,  // 1: RCX
        40,  // 2: RDX
        37,  // 3: RBX
        44,  // 4: RSP
        36,  // 5: RBP
        43,  // 6: RSI
        39,  // 7: RDI
        106, // 8: R8
        107, // 9: R9
        108, // 10: R10
        109, // 11: R11
        110, // 12: R12
        111, // 13: R13
        112, // 14: R14
        113, // 15: R15
    ];

    public static int Xmm(int index) => 122 + index;

    public const int HookCode = 4;
    public const int HookBlock = 8;
    public const int HookMemRead = 1024;
    public const int HookMemWrite = 2048;
    public const int HookMemUnmapped = 112;
    public const uint ProtAll = 7;

    public delegate void CodeHook(IntPtr uc, ulong address, uint size, IntPtr user);
    public delegate void MemoryHook(IntPtr uc, int type, ulong address, int size, long value, IntPtr user);
    [return: MarshalAs(UnmanagedType.I1)]
    public delegate bool InvalidMemoryHook(IntPtr uc, int type, ulong address, int size, long value, IntPtr user);

    private readonly IntPtr handle;
    private readonly List<Delegate> hooks = [];

    public UnicornX64()
    {
        // 确保与 Execution.Unicorn 共用同一个原生库解析器
        System.Runtime.CompilerServices.RuntimeHelpers.RunClassConstructor(typeof(Execution.Unicorn).TypeHandle);
        Check(uc_open(ArchX86, Mode64, out handle), "uc_open(x86_64)");
    }

    public void Map(ulong address, ulong size) =>
        Check(uc_mem_map(handle, address, (nuint)size, ProtAll), $"uc_mem_map 0x{address:x}+0x{size:x}");

    public bool TryMap(ulong address, ulong size) =>
        uc_mem_map(handle, address, (nuint)size, ProtAll) == 0;

    public void Write(ulong address, ReadOnlySpan<byte> bytes)
    {
        unsafe
        {
            fixed (byte* p = bytes)
                Check(uc_mem_write(handle, address, p, (nuint)bytes.Length), $"uc_mem_write 0x{address:x}");
        }
    }

    public void Read(ulong address, Span<byte> bytes)
    {
        unsafe
        {
            fixed (byte* p = bytes)
                Check(uc_mem_read(handle, address, p, (nuint)bytes.Length), $"uc_mem_read 0x{address:x}");
        }
    }

    public bool TryRead(ulong address, Span<byte> bytes)
    {
        unsafe
        {
            fixed (byte* p = bytes)
                return uc_mem_read(handle, address, p, (nuint)bytes.Length) == 0;
        }
    }

    public ulong Reg(int id)
    {
        ulong value = 0;
        unsafe { Check(uc_reg_read(handle, id, &value), $"uc_reg_read({id})"); }
        return value;
    }

    public void SetReg(int id, ulong value)
    {
        unsafe { Check(uc_reg_write(handle, id, &value), $"uc_reg_write({id})"); }
    }

    public UInt128 Reg128(int id)
    {
        unsafe
        {
            var buf = stackalloc ulong[2];
            Check(uc_reg_read(handle, id, buf), $"uc_reg_read128({id})");
            return new UInt128(buf[1], buf[0]);
        }
    }

    public void SetReg128(int id, UInt128 value)
    {
        unsafe
        {
            var buf = stackalloc ulong[2];
            buf[0] = (ulong)value;
            buf[1] = (ulong)(value >> 64);
            Check(uc_reg_write(handle, id, buf), $"uc_reg_write128({id})");
        }
    }

    public void OnCode(CodeHook hook) => Add(HookCode, hook);
    public void OnBlock(CodeHook hook) => Add(HookBlock, hook);
    public void OnWrite(MemoryHook hook) => Add(HookMemWrite, hook);
    public void OnUnmapped(InvalidMemoryHook hook) => Add(HookMemUnmapped, hook);
    public void OnAccess(ulong first, ulong last, MemoryHook hook) => Add(HookMemRead | HookMemWrite, hook, first, last);

    private void Add(int type, Delegate hook, ulong begin = 1, ulong end = 0)
    {
        hooks.Add(hook);
        Check(uc_hook_add(handle, out _, type, Marshal.GetFunctionPointerForDelegate(hook), IntPtr.Zero, begin, end), "uc_hook_add");
    }

    public int StepOne(ulong begin, ulong end) => uc_emu_start(handle, begin, end, 0, 1);

    /// <summary>从 begin 执行，最多 count 条指令、timeout 微秒（0 为不限）；返回错误码（0 为正常结束、被 Stop 或超时）。</summary>
    public int Start(ulong begin, ulong count, ulong timeout = 0) => uc_emu_start(handle, begin, 0, timeout, (nuint)count);

    public void Stop() => uc_emu_stop(handle);

    public static string Error(int code) => Marshal.PtrToStringAnsi(uc_strerror(code)) ?? code.ToString();

    public void Dispose() => uc_close(handle);

    private static void Check(int error, string what)
    {
        if (error != 0) throw new InvalidOperationException($"{what}: {Error(error)}");
    }

    [DllImport("unicorn")] private static extern int uc_open(int arch, int mode, out IntPtr uc);
    [DllImport("unicorn")] private static extern int uc_close(IntPtr uc);
    [DllImport("unicorn")] private static extern int uc_mem_map(IntPtr uc, ulong address, nuint size, uint perms);
    [DllImport("unicorn")] private static extern unsafe int uc_mem_write(IntPtr uc, ulong address, byte* bytes, nuint size);
    [DllImport("unicorn")] private static extern unsafe int uc_mem_read(IntPtr uc, ulong address, byte* bytes, nuint size);
    [DllImport("unicorn")] private static extern unsafe int uc_reg_write(IntPtr uc, int regid, void* value);
    [DllImport("unicorn")] private static extern unsafe int uc_reg_read(IntPtr uc, int regid, void* value);
    [DllImport("unicorn")] private static extern int uc_emu_start(IntPtr uc, ulong begin, ulong until, ulong timeout, nuint count);
    [DllImport("unicorn")] private static extern int uc_emu_stop(IntPtr uc);
    [DllImport("unicorn")] private static extern int uc_hook_add(IntPtr uc, out IntPtr hook, int type, IntPtr callback, IntPtr userData, ulong begin, ulong end);
    [DllImport("unicorn")] private static extern IntPtr uc_strerror(int error);
}
