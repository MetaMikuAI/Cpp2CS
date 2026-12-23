using System.Text.Json;

namespace Cpp2CS.Pipeline;

/// <summary>原版程序集里的同一个方法过不过得了发布时用的那个 ILVerify。</summary>
public enum OriginalStatus
{
    /// <summary>没有给原版程序集，或原版里找不到这个方法，或校验缺少依赖。算作能过，留在分母里。</summary>
    Unknown,
    Passes,
    Fails,
}

/// <summary>一个平台上的一个方法。</summary>
/// <param name="Identity">跨平台的身份：程序集、带签名的全名和泛型参数个数。各平台的元数据令牌互不相同，不能用来对齐。</param>
/// <param name="Code">没写出时的主因代号，见 <see cref="RecoveryReasons"/>；写出的和声明为 null。</param>
public sealed record PlatformMethod(string Identity, string Address, string Name, long Bytes, string Grade, string? Code, string Reason,
    OriginalStatus Original = OriginalStatus.Unknown)
{
    public bool Declaration => Grade == "declaration";

    /// <summary>没有洞并且过了 ILVerify。与原生不一致的也算，口径同“合法写出”。</summary>
    public bool Written => Grade is "verified" or "unverified" or "mismatch";

    /// <summary>写出的方法体的内容；没写出的为 null。</summary>
    public MethodShape? Shape { get; init; }

    /// <summary>原版里同一个方法的内容；没有给原版或找不到时为 null。</summary>
    public MethodShape? OriginalShape { get; init; }
}

public sealed record PlatformRun(string Name, IReadOnlyDictionary<string, PlatformMethod> Methods)
{
    /// <summary>合并到同一个地址的方法实例，键是定义的身份与类型实参。产物没有这份清单时为 null。</summary>
    public IReadOnlyDictionary<(string Definition, string Arguments), string>? FoldedEntries { get; init; }

    /// <summary>调用目标所在的地址；没有与别的方法合并时为 null。</summary>
    public string? FoldedEntry(CallTarget target) => target.Definition is not { } definition || FoldedEntries is null ? null
        : FoldedEntries.GetValueOrDefault((definition, target.Arguments)) ?? FoldedEntries.GetValueOrDefault((definition, target.SharedArguments));
}

/// <summary>字节与方法数。</summary>
public readonly record struct Amount(long Bytes, int Methods)
{
    public static Amount Of(IEnumerable<PlatformMethod> methods)
    {
        var (bytes, count) = (0L, 0);
        foreach (var method in methods) (bytes, count) = (bytes + method.Bytes, count + 1);
        return new(bytes, count);
    }

    public double Percent(Amount total) => total.Bytes == 0 ? 0 : 100.0 * Bytes / total.Bytes;
}

/// <summary>一个平台的三种占比。口径依次收窄，前一种就是发布口径，不因后两种改变。</summary>
/// <param name="Total">全部方法。</param>
/// <param name="Declarations">只写成声明的方法。</param>
/// <param name="OriginalFails">不是声明、原版自己过不了 ILVerify 的方法。</param>
/// <param name="WrittenOriginalFails">其中已经写出且合法的，从分子里一并去掉。</param>
/// <param name="Unmatched">不是声明、不知道原版过不过得了的方法，仍在分母里。</param>
public sealed record PlatformShare(string Name, Amount Total, Amount Written, Amount Declarations, Amount OriginalFails, Amount WrittenOriginalFails, Amount Unmatched)
{
    public double Current => Written.Percent(Total);
    public double WithoutDeclarations => Written.Percent(new(Total.Bytes - Declarations.Bytes, 0));
    public double WithoutOriginalFailures => new Amount(Written.Bytes - WrittenOriginalFails.Bytes, 0)
        .Percent(new(Total.Bytes - Declarations.Bytes - OriginalFails.Bytes, 0));

    public static PlatformShare Of(PlatformRun run)
    {
        var bodies = run.Methods.Values.Where(m => !m.Declaration).ToArray();
        return new(run.Name, Amount.Of(run.Methods.Values), Amount.Of(bodies.Where(m => m.Written)), Amount.Of(run.Methods.Values.Where(m => m.Declaration)),
            Amount.Of(bodies.Where(m => m.Original == OriginalStatus.Fails)), Amount.Of(bodies.Where(m => m.Original == OriginalStatus.Fails && m.Written)),
            Amount.Of(bodies.Where(m => m.Original == OriginalStatus.Unknown)));
    }
}

/// <summary>同一批方法里，一个平台自己写得出的与至少一个平台写得出的之差。字节都用这个平台自己的。</summary>
/// <param name="Behind">别的平台写得出、这个平台写不出的。</param>
/// <param name="BehindOriginalPasses">其中原版没有查出不合法的。</param>
public sealed record PlatformGap(string Name, Amount Total, Amount Written, Amount Anywhere, Amount Behind, Amount BehindOriginalPasses,
    IReadOnlyDictionary<string, Amount> ByCode);

/// <summary>别的平台写得出、这个平台写不出的一个方法。</summary>
/// <param name="WrittenOn">写得出它的平台。</param>
/// <param name="Shared">每个平台都有这个方法，计入一致性的差。</param>
public sealed record BehindMethod(PlatformMethod Method, IReadOnlyList<string> WrittenOn, bool Shared);

/// <summary>同一个方法在各平台上的结果，次序同平台的次序。</summary>
public sealed record SharedMethod(string Identity, IReadOnlyList<PlatformMethod> On)
{
    /// <summary>各平台都写出，或都没写出。</summary>
    public bool SameVerdict => On.All(m => m.Written == On[0].Written);
    public bool OriginalFails => On.Any(m => m.Original == OriginalStatus.Fails);
    public bool WrittenEverywhere => On.All(m => m.Written);

    /// <summary>任意两个平台之间最大的差别。</summary>
    public ShapeDifference Compare(ShapeAspect aspect) => On.SelectMany((a, i) => On.Skip(i + 1).Select(b => a.Shape!.Compare(b.Shape!, aspect))).Max();
}

/// <summary>同一份源码在几个平台上的恢复结果并列比较。</summary>
/// <param name="Shared">每个平台都有、哪个平台都不是声明的方法。</param>
public sealed record PlatformComparison(IReadOnlyList<SharedMethod> Shared, IReadOnlyList<PlatformGap> Gaps, IReadOnlyDictionary<string, IReadOnlyList<BehindMethod>> Behind)
{
    public int SharedMethods => Shared.Count;

    /// <summary>一致性只看每个平台都有、而且哪个平台都不是声明的方法；落后清单还包括只有一部分平台有的方法。</summary>
    public static PlatformComparison Of(IReadOnlyList<PlatformRun> runs)
    {
        var shared = runs.Count == 0 ? [] : runs[0].Methods.Keys.Where(id => runs.All(r => r.Methods.TryGetValue(id, out var m) && !m.Declaration)).ToHashSet();
        var gaps = new List<PlatformGap>();
        var behind = new Dictionary<string, IReadOnlyList<BehindMethod>>();
        foreach (var run in runs)
        {
            var list = run.Methods.Values.Where(m => !m.Written && !m.Declaration)
                .Select(m => new BehindMethod(m, [.. runs.Where(r => r.Methods.GetValueOrDefault(m.Identity) is { Written: true }).Select(r => r.Name)], shared.Contains(m.Identity)))
                .Where(m => m.WrittenOn.Count > 0)
                .OrderByDescending(m => m.Method.Bytes).ThenBy(m => m.Method.Identity, StringComparer.Ordinal).ToArray();
            behind.Add(run.Name, list);
            var own = shared.Select(id => run.Methods[id]).ToArray();
            var gap = list.Where(m => m.Shared).Select(m => m.Method).ToArray();
            gaps.Add(new(run.Name, Amount.Of(own), Amount.Of(own.Where(m => m.Written)), Amount.Of(own.Where(m => m.Written).Concat(gap)),
                Amount.Of(gap), Amount.Of(gap.Where(m => m.Original != OriginalStatus.Fails)),
                gap.GroupBy(m => m.Code!).ToDictionary(g => g.Key, Amount.Of)));
        }
        return new([.. shared.Order(StringComparer.Ordinal).Select(id => new SharedMethod(id, [.. runs.Select(r => r.Methods[id])]))], gaps, behind);
    }
}

public enum RenameKind
{
    /// <summary>同一个方法定义，只是类型实参不同。</summary>
    TypeArguments,
    /// <summary>两个不同的方法合并在同一个地址上：选错了候选。</summary>
    SameEntry,
    /// <summary>形状相同，地址不同或不知道：可能写错，也可能碰巧各少一次、各多一次。</summary>
    Other,
}

/// <summary>恢复里多出来的一次调用，与原版里少掉的一次调用形状相同而名字不同。</summary>
public sealed record RenamedCall(string Original, string Recovered, RenameKind Kind);

/// <summary>
/// 写出的方法与原版 IL 的内容差别。内联没有折回、编译器删去的代码也会造成差别，不能单凭它断定写错；
/// 但几个平台一起错、名字选错，只有它看得出来。
/// </summary>
public sealed record OriginalDifference(PlatformMethod Method, IReadOnlyList<RenamedCall> Renamed)
{
    public ShapeDifference this[ShapeAspect aspect] => Method.OriginalShape!.Compare(Method.Shape!, aspect);
    public IReadOnlyList<string> Missing(ShapeAspect aspect) => MethodShape.Except(Method.OriginalShape!.Of(aspect), Method.Shape!.Of(aspect));
    public IReadOnlyList<string> Extra(ShapeAspect aspect) => MethodShape.Except(Method.Shape!.Of(aspect), Method.OriginalShape!.Of(aspect));

    /// <summary>一个平台上写出的、在原版里有方法体的全部方法，按地址排列。</summary>
    public static IReadOnlyList<OriginalDifference> Of(PlatformRun run) =>
        [.. run.Methods.Values.Where(m => m is { Written: true, Shape: not null, OriginalShape: not null })
            .OrderBy(m => Convert.ToUInt64(m.Address, 16)).ThenBy(m => m.Identity, StringComparer.Ordinal).Select(m => new OriginalDifference(m, Renames(run, m)))];

    /// <summary>把多出来的与少掉的调用配对。把握大的先配：先是同一个定义，再是同一个地址，剩下的才只看形状。</summary>
    private static IReadOnlyList<RenamedCall> Renames(PlatformRun run, PlatformMethod method)
    {
        static List<CallTarget> Rest(MethodShape shape, MethodShape other)
        {
            var targets = shape.Targets.GroupBy(t => t.Name).ToDictionary(g => g.Key, g => g.First());
            return [.. MethodShape.Except(shape.Targets.Select(t => t.Name), other.Targets.Select(t => t.Name)).Select(name => targets[name])];
        }
        var (missing, extra) = (Rest(method.OriginalShape!, method.Shape!), Rest(method.Shape!, method.OriginalShape!));
        var renamed = new List<RenamedCall>();
        foreach (var kind in Enum.GetValues<RenameKind>())
            for (var i = 0; i < extra.Count; i++)
            {
                var at = missing.FindIndex(m => m.Signature == extra[i].Signature && kind switch
                {
                    RenameKind.TypeArguments => m.Definition is not null && m.Definition == extra[i].Definition,
                    RenameKind.SameEntry => run.FoldedEntry(m) is { } entry && entry == run.FoldedEntry(extra[i]),
                    _ => true,
                });
                if (at < 0) continue;
                renamed.Add(new(missing[at].Name, extra[i].Name, kind));
                missing.RemoveAt(at);
                extra.RemoveAt(i--);
            }
        return renamed;
    }
}

/// <summary>读入一次恢复的产物目录，并用原版程序集核对。</summary>
public static class PlatformRunReader
{
    /// <summary>产物不完整、几份清单对不上或同一个身份出现两次时抛 InvalidDataException。</summary>
    /// <param name="original">裁剪后、交给 il2cpp 之前的程序集目录；没有时为 null。</param>
    public static PlatformRun Read(string name, string product, string? original)
    {
        using (var manifest = JsonDocument.Parse(File.ReadAllText(Path.Combine(product, "run.json"))))
            if (manifest.RootElement.GetProperty("status").GetString() != "complete")
                throw new InvalidDataException($"{name}：恢复没有完成，{product}");
        var rows = new List<(string Module, PlatformMethod Method)>();
        using var assemblies = new AssemblyDirectory(Path.Combine(product, "assemblies"));
        // 两份清单由同一结果序列写出；级别以 grades.tsv 为准，对照结论只并入这一份。
        using var records = File.ReadLines(Path.Combine(product, "recovery.jsonl")).GetEnumerator();
        foreach (var line in File.ReadLines(Path.Combine(product, "grades.tsv")))
        {
            var columns = line.Split('\t', 7);
            if (columns.Length < 7 || !records.MoveNext()) throw Inconsistent();
            using var record = JsonDocument.Parse(records.Current);
            var root = record.RootElement;
            if (root.GetProperty("address").GetString() != columns[0]) throw Inconsistent();
            var definition = assemblies.Method(columns[1], Convert.ToInt32(columns[2], 16)) ?? throw new InvalidDataException($"{name}：{columns[1]} 里没有令牌 {columns[2]}");
            var method = new PlatformMethod(AssemblyDirectory.Identity(columns[1], definition), columns[0], columns[3], long.Parse(columns[4]), columns[5], null, columns[6]);
            if (method is { Written: false, Declaration: false })
            {
                var holes = root.GetProperty("holes").EnumerateArray().Where(h => !h.GetProperty("derived").GetBoolean()).Select(h => h.GetProperty("reason").GetString()!).ToArray();
                var problem = root.GetProperty("emitProblem").GetString();
                method = method with { Code = RecoveryReasons.Of(method.Grade == "illegal", holes, problem, columns[6]).Main };
            }
            if (method.Written) method = method with { Shape = assemblies.Shape(definition) };
            rows.Add((columns[1], method));
        }
        if (records.MoveNext()) throw Inconsistent();
        var originals = original is null ? [] : ReadOriginals(original, rows.Where(r => !r.Method.Declaration).Select(r => (r.Module, r.Method.Identity, r.Method.Written)));
        var methods = new Dictionary<string, PlatformMethod>(rows.Count);
        foreach (var (_, method) in rows)
        {
            var (status, shape) = originals.GetValueOrDefault(method.Identity);
            if (!methods.TryAdd(method.Identity, method with { Original = status, OriginalShape = shape }))
                throw new InvalidDataException($"{name}：两个方法的身份相同，{method.Identity}");
        }
        var folded = Path.Combine(product, "folded-entries.tsv");
        return new(name, methods) { FoldedEntries = File.Exists(folded) ? ReadFolded(folded) : null };

        InvalidDataException Inconsistent() => new($"{name}：grades.tsv 与 recovery.jsonl 行序或数量不一致");
    }

    private static Dictionary<(string Definition, string Arguments), string> ReadFolded(string path)
    {
        var entries = new Dictionary<(string Definition, string Arguments), string>();
        foreach (var line in File.ReadLines(path))
        {
            var columns = line.Split('\t');
            if (columns.Length != 4) throw new InvalidDataException($"{path}：应有 4 列，{line}");
            entries.TryAdd(($"{columns[1]}|{columns[2]}", columns[3]), columns[0]);
        }
        return entries;
    }

    /// <summary>按身份找到原版方法，校验并读出内容。原版里没有的不在结果里；缺依赖而无法校验的为 Unknown。</summary>
    private static Dictionary<string, (OriginalStatus Status, MethodShape? Shape)> ReadOriginals(string original, IEnumerable<(string Module, string Identity, bool Written)> wanted)
    {
        using var assemblies = new AssemblyDirectory(original);
        var tokens = new Dictionary<PublishedCilVerifier.MethodToken, string>();
        var result = new Dictionary<string, (OriginalStatus Status, MethodShape? Shape)>();
        foreach (var (module, identity, written) in wanted)
            if (assemblies.Method(module, identity) is { } method)
            {
                tokens[new(AssemblyDirectory.FileOf(module), method.MetadataToken.ToInt32())] = identity;
                result[identity] = (OriginalStatus.Passes, written ? assemblies.Shape(method) : null);
            }
        var images = Directory.GetFiles(original, "*.dll").ToDictionary(f => Path.GetFileNameWithoutExtension(f), f => Path.GetFileName(f));
        foreach (var (method, failure) in PublishedCilVerifier.CheckAll(original, images, tokens.Keys))
            result[tokens[method]] = result[tokens[method]] with { Status = Undetermined(failure) ? OriginalStatus.Unknown : OriginalStatus.Fails };
        return result;
    }

    /// <summary>原版目录里缺少校验要用的程序集，得不出结论。其余的失败与发布时同样算过不了，包括校验器没有给出类别的。</summary>
    private static bool Undetermined(PublishedCilVerifier.Failure failure) => failure.Detail.Contains("缺少发布依赖") || failure.Detail.Contains("缺少系统程序集");
}
