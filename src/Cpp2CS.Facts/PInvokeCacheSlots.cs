using System.Collections.Frozen;
using System.Reflection;

namespace Cpp2CS.Facts;

/// <summary>
/// P/Invoke 入口桩独占写入的全局函数指针缓存槽。入口桩把解析得到的本机函数指针存入缓存槽，
/// 调用方随后从同一槽读取；一个槽只归一个入口桩所有时才能把调用方里内联的解析包装折回成对该 P/Invoke 方法的调用。
/// 被多个入口桩或方法体写入的槽不归属任何方法。
/// </summary>
public sealed class PInvokeCacheSlots
{
    public static readonly PInvokeCacheSlots Empty = new(FrozenDictionary<ulong, MethodDef>.Empty);

    /// <summary>缓存槽地址 → 独占写入它的 P/Invoke 方法。</summary>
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
        var candidates = new Dictionary<ulong, (MethodDef Method, int Function)>();
        var conflicts = new HashSet<ulong>();
        foreach (var method in model.Methods)
        {
            if ((method.Attributes & MethodAttributes.PinvokeImpl) == 0 || method.Address == 0) continue;
            var index = code.EntryIndex(method.Address);
            if (index < 0 || index >= code.Functions.Count || code.Functions[index].Start != method.Address) continue;
            foreach (var reference in scan.Of(index).ToArray())
            {
                if (reference.Kind != RefKind.Store || reference.Size != 8 || !CacheSlot(image, reference.Target)) continue;
                if (!candidates.TryAdd(reference.Target, (method, index)))
                {
                    if (candidates[reference.Target].Method != method || candidates[reference.Target].Function != index)
                        conflicts.Add(reference.Target);
                }
            }
        }
        if (candidates.Count > 0)
        {
            var writers = new Dictionary<ulong, HashSet<int>>();
            var wanted = candidates.Keys.ToHashSet();
            for (var i = 0; i < code.Functions.Count; i++)
            {
                if (code.Functions[i].Region != CodeRegion.Managed) continue;
                foreach (var reference in scan.Of(i).ToArray())
                    if (wanted.Contains(reference.Target) && reference.Kind == RefKind.Store && reference.Size == 8)
                    {
                        if (!writers.TryGetValue(reference.Target, out var set)) writers[reference.Target] = set = [];
                        set.Add(i);
                    }
            }
            foreach (var slot in candidates.Keys.Where(slot => conflicts.Contains(slot)
                || !writers.TryGetValue(slot, out var set) || set.Count != 1 || !set.Contains(candidates[slot].Function)).ToArray())
                candidates.Remove(slot);
        }
        return new(candidates.ToDictionary(p => p.Key, p => p.Value.Method));
    }
}
