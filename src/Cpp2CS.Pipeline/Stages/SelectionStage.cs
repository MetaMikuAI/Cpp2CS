using Cpp2CS.Facts;
using Cpp2CS.Waist;
using static Cpp2CS.Pipeline.RecoveryReport;

namespace Cpp2CS.Pipeline;

internal static class SelectionStage
{
    internal sealed record Selection(RecoveryTarget[] Targets, MethodDef[] Methods,
        Dictionary<MethodDef, ulong[]> NativeEntries, MethodDef[] Unselected);

    internal static Selection Select(RecoveryRequest request, ProgramFacts facts, Action<string> Log)
    {
        var model = facts.Model;
        var namespaces = request.Namespaces;
        var assembliesFilter = request.Assemblies;
        var types = request.TypeNames();
        var all = request.All || assembliesFilter is not null;
        var list = request.Methods;
        var limit = request.Limit;
        RecoveryTarget[] selected;
        if (list is null)
        {
            bool Included(MethodDef m) => (all || (types is not null ? types.Contains(Top(m.Owner).FullName) : InNamespaces(m.Owner, namespaces)))
                && (assembliesFilter is null || assembliesFilter.Contains(m.Owner.Assembly, StringComparer.Ordinal));
            selected = MethodEntries.RegisteredDefinitions(model)
                .Where(e => Included(e.Instance.Method) && facts.Code.RegionOf(e.Address) == CodeRegion.Managed)
                .Select(e => new RecoveryTarget(e.Instance, e.Address)).Take(limit).ToArray();
            if (selected.GroupBy(t => t.Instance.Method).Any(g => g.Count() > 1))
                throw new InvalidDataException("同一方法定义只能选择一个原生入口，不能以多个实例体覆盖同一 CIL 方法");
            Log($"恢复 {selected.Length} 个方法（{(all ? assembliesFilter is null ? "全程序方法定义" : string.Join(", ", assembliesFilter) : types is not null ? request.Types : string.Join(", ", namespaces))}）");
        }
        else
        {
            using var reader = File.OpenText(list);
            selected = RecoveryTarget.ReadList(model, reader);
            Log($"恢复 {selected.Length} 个方法（{list}）");
        }
        var methods = selected.Select(t => t.Instance.Method).ToArray();
        var selectedDefinitions = methods.ToHashSet();
        var selectedTypes = methods.Select(m => Top(m.Owner)).ToHashSet();
        var nativeEntries = model.Code.SelectMany(p => p.Value.Select(o => (Method: o.Method.Method, Entry: p.Key)))
            .Where(p => selectedTypes.Contains(Top(p.Method.Owner))).GroupBy(p => p.Method)
            .ToDictionary(g => g.Key, g => g.Select(p => p.Entry).Distinct().Order().ToArray());
        var unselected = model.Methods.Where(m => selectedTypes.Contains(Top(m.Owner)) && !selectedDefinitions.Contains(m))
            .OrderBy(m => m.Index).ToArray();

        return new(selected, methods, nativeEntries, unselected);
    }
}
