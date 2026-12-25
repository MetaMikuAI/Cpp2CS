using System.Collections.Frozen;
using System.Reflection;

namespace Cpp2CS.Facts;

/// <summary>
/// P/Invoke 入口桩的函数指针缓存槽。il2cpp 为每个 P/Invoke 方法生成一个桩，槽是桩里的静态局部变量：桩把解析得到的本机函数指针存进去，以后从那里读。
/// 桩整个内联进调用方时，调用方也写同一个槽，所以归属看有几个入口桩写它，不看有几个函数写它。
/// 几个入口桩写同一个槽，或一个入口桩写了几个槽（分不出哪个是函数指针）时，不归属任何方法。
/// </summary>
public sealed class PInvokeCacheSlots
{
    public static readonly PInvokeCacheSlots Empty = new(FrozenDictionary<ulong, MethodDef>.Empty);

    /// <summary>缓存槽地址 → 入口桩写它的 P/Invoke 方法。</summary>
    public IReadOnlyDictionary<ulong, MethodDef> Owners { get; }

    public PInvokeCacheSlots(IReadOnlyDictionary<ulong, MethodDef> owners)
    {
        Owners = owners as FrozenDictionary<ulong, MethodDef> ?? owners.ToFrozenDictionary();
    }

    public MethodDef? OwnerOf(ulong slot) => Owners.GetValueOrDefault(slot);

    public static PInvokeCacheSlots Build(ProgramModel model, ICodeMap code, ICodeScan scan)
    {
        var image = model.Image;
        static bool CacheSlot(ImageDocument image, ulong address) =>
            image.SectionAt(address) is { Executable: false } section && (section.Flags & 1) != 0;
        var owners = new Dictionary<ulong, MethodDef>();
        var conflicts = new HashSet<ulong>();
        foreach (var method in model.Methods)
        {
            if ((method.Attributes & MethodAttributes.PinvokeImpl) == 0 || method.Address == 0) continue;
            var index = code.EntryIndex(method.Address);
            if (index < 0 || index >= code.Functions.Count || code.Functions[index].Start != method.Address) continue;
            var slots = scan.Of(index).ToArray().Where(r => r.Kind == RefKind.Store && r.Size == 8 && CacheSlot(image, r.Target)).Select(r => r.Target).Distinct().ToArray();
            if (slots is [var slot] && !owners.TryAdd(slot, method)) conflicts.Add(slot);
        }
        foreach (var slot in conflicts) owners.Remove(slot);
        return new(owners);
    }
}
