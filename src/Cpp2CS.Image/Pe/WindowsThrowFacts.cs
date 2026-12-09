using System.Buffers.Binary;
using Iced.Intel;

namespace Cpp2CS.Image;

public sealed record WindowsThrowRoutine(ulong Entry, ulong GuardDispatchSlot, ulong ModuleLookupSlot, ulong RaiseExceptionSlot);
public sealed record WindowsThrowSite(ulong Call, ulong Routine, ulong ThrowInfo, ulong TypeDescriptor, int ObjectSize);

/// <summary>从导出入口的直线调用路径核对具体 ThrowInfo，不推断准备抛出的对象值、托管类型或分派结果。</summary>
internal sealed class WindowsThrowFacts(ImageDocument image, FunctionTable functions)
{
    /// <summary>核实整段 _CxxThrowException 及其全部重定位，包含系统 DLL 身份和加载器的间接调用槽。</summary>
    internal WindowsThrowRoutine? At(ulong entry)
    {
        if (image.WindowsLoader is not { GuardDispatchSlot: { } dispatch } loader
            || !WindowsCoffReference.Matches(image, functions, entry, 167, [56, 82, 147],
                "2BF1E47D28B95C4E854361A6C013F0C23CCD1A6BE64A6848DE9A6E92285F4AC2")
            || WindowsCoffReference.Relative(image, entry + 56) != dispatch) return null;
        var lookup = WindowsCoffReference.Relative(image, entry + 82);
        var raise = WindowsCoffReference.Relative(image, entry + 147);
        return SystemImport(lookup, "RtlPcToFileHeader") && SystemImport(raise, "RaiseException")
            ? new(entry, dispatch, lookup, raise) : null;

        bool SystemImport(ulong slot, string symbol) => loader.Imports.TryGetValue(slot, out var import)
            && string.Equals(import.Library, "kernel32.dll", StringComparison.OrdinalIgnoreCase) && import.Name == symbol;
    }

    private WindowsThrowSite[]? raised;
    internal IReadOnlyList<WindowsThrowSite> RaiseSites => LazyInitializer.EnsureInitialized(ref raised, FindRaiseSites);

    private WindowsThrowSite[] FindRaiseSites()
    {
        if (!image.Exports.TryGetValue("il2cpp_raise_exception", out var export)) return [];
        var first = Calls(export).ToArray();
        var sites = new List<WindowsThrowSite>();
        foreach (var call in first.Concat(first.SelectMany(c => Calls(c.Target))))
            if (call.ThrowInfo is { } info && At(call.Target) is not null && PointerWrapper(info) is { } descriptor)
                sites.Add(new(call.Pc, call.Target, info, descriptor, 8));
        return sites.Distinct().ToArray();
    }

    // 只记录同一物理展开区间的直线前缀中的直接调用。每次调用及任何 RDX（含别名）写入都会终止旧实参的生命期。
    private IEnumerable<(ulong Pc, ulong Target, ulong? ThrowInfo)> Calls(ulong entry)
    {
        if (functions.At(entry) is not { } range || range.Start != entry) yield break;
        ulong? type = null;
        var info = new InstructionInfoFactory();
        var pc = entry;
        for (var i = 0; i < 64 && X64InstructionReader.Read(image, pc, range.End, out var op); i++, pc = op.NextIP)
        {
            if (op.FlowControl is FlowControl.Call or FlowControl.UnconditionalBranch && op.Op0Kind == OpKind.NearBranch64)
            {
                yield return (pc, op.NearBranch64, type);
                if (op.FlowControl == FlowControl.UnconditionalBranch) yield break;
                type = null;
            }
            else if (op.FlowControl != FlowControl.Next) yield break;
            else if (op.Code == Code.Lea_r64_m && op.Op0Register == Register.RDX && op.IsIPRelativeMemoryOperand) type = op.IPRelativeMemoryAddress;
            else if (info.GetInfo(op).GetUsedRegisters().Any(r => r.Register.GetFullRegister() == Register.RDX
                && r.Access is OpAccess.Write or OpAccess.CondWrite or OpAccess.ReadWrite or OpAccess.ReadCondWrite)) type = null;
        }
    }

    // MSVC _ThrowInfo、_CatchableTypeArray、_CatchableType。只接受单一无调整、无回调的指针大小对象。
    private ulong? PointerWrapper(ulong info)
    {
        if (!WindowsExceptionFacts.Readable(image, info, 16)) return null;
        var header = image.Read(info, 16);
        if (header[..12].IndexOfAnyExcept((byte)0) >= 0) return null;
        var array = image.PreferredBase + BinaryPrimitives.ReadUInt32LittleEndian(header[12..]);
        if (!WindowsExceptionFacts.Readable(image, array, 8) || image.ReadU32(array) != 1) return null;
        var catchable = image.PreferredBase + image.ReadU32(array + 4);
        if (!WindowsExceptionFacts.Readable(image, catchable, 28) || (image.ReadU32(catchable) & ~1U) != 0
            || image.ReadU32(catchable + 8) != 0 || image.ReadI32(catchable + 12) != -1 || image.ReadU32(catchable + 16) != 0
            || image.ReadU32(catchable + 20) != 8 || image.ReadU32(catchable + 24) != 0) return null;
        var descriptor = image.PreferredBase + image.ReadU32(catchable + 4);
        return WindowsExceptionFacts.TypeDescriptorName(image, descriptor) == ".?AUIl2CppExceptionWrapper@@" ? descriptor : null;
    }
}
