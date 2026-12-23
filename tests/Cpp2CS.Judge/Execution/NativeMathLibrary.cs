using System.Runtime.InteropServices;

namespace Cpp2CS.Judge.Execution;

/// <summary>独立调用宿主 C 数学库；不复用恢复器的数学表达式或 CLR 取整实现。</summary>
internal static class NativeMathLibrary
{
    [UnmanagedFunctionPointer(System.Runtime.InteropServices.CallingConvention.Cdecl)]
    internal delegate double ModfFunction(double value, out double integral);
    [UnmanagedFunctionPointer(System.Runtime.InteropServices.CallingConvention.Cdecl)]
    internal delegate float SingleFunction(float value);
    [UnmanagedFunctionPointer(System.Runtime.InteropServices.CallingConvention.Cdecl)]
    internal delegate float SingleBinaryFunction(float value, float divisor);
    [UnmanagedFunctionPointer(System.Runtime.InteropServices.CallingConvention.Cdecl)]
    internal delegate double DoubleFunction(double value);
    [UnmanagedFunctionPointer(System.Runtime.InteropServices.CallingConvention.Cdecl)]
    internal delegate double DoubleBinaryFunction(double y, double x);

    internal static readonly IntPtr Library = NativeLibrary.Load(OperatingSystem.IsWindows() ? "ucrtbase.dll"
        : OperatingSystem.IsMacOS() ? "/usr/lib/libSystem.B.dylib" : "libm.so.6");
    internal static readonly ModfFunction Modf = Marshal.GetDelegateForFunctionPointer<ModfFunction>(NativeLibrary.GetExport(Library, "modf"));
    internal static readonly SingleFunction Sinf = Marshal.GetDelegateForFunctionPointer<SingleFunction>(NativeLibrary.GetExport(Library, "sinf"));
    internal static readonly SingleFunction Cosf = Marshal.GetDelegateForFunctionPointer<SingleFunction>(NativeLibrary.GetExport(Library, "cosf"));
    internal static readonly SingleBinaryFunction Fmodf = Marshal.GetDelegateForFunctionPointer<SingleBinaryFunction>(NativeLibrary.GetExport(Library, "fmodf"));
    internal static readonly SingleBinaryFunction Powf = Marshal.GetDelegateForFunctionPointer<SingleBinaryFunction>(NativeLibrary.GetExport(Library, "powf"));
    internal static readonly DoubleFunction Acos = Marshal.GetDelegateForFunctionPointer<DoubleFunction>(NativeLibrary.GetExport(Library, "acos"));
    internal static readonly SingleFunction Tanf = Marshal.GetDelegateForFunctionPointer<SingleFunction>(NativeLibrary.GetExport(Library, "tanf"));
    internal static readonly SingleFunction Expf = Marshal.GetDelegateForFunctionPointer<SingleFunction>(NativeLibrary.GetExport(Library, "expf"));
    internal static readonly SingleBinaryFunction Atan2f = Marshal.GetDelegateForFunctionPointer<SingleBinaryFunction>(NativeLibrary.GetExport(Library, "atan2f"));
    internal static readonly DoubleBinaryFunction Atan2 = Marshal.GetDelegateForFunctionPointer<DoubleBinaryFunction>(NativeLibrary.GetExport(Library, "atan2"));

    /// <summary>收一个单精度、返回单精度的函数；不支持的名字为 null。</summary>
    internal static SingleFunction? Single(string? name) => name switch { "sinf" => Sinf, "cosf" => Cosf, "tanf" => Tanf, "expf" => Expf, _ => null };
}
