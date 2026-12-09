using System.Text;
using System.Text.RegularExpressions;

namespace Cpp2CS.Image;

internal static partial class UnityRuntimeVersion
{
    // libil2cpp 的内部调用诊断保留编译时源文件路径。不同源文件须指向同一编辑器版本。
    [GeneratedRegex(@"(?:^|[ /\\])(?<series>20[0-9]{2}\.[0-9]+)\.[0-9]+[abfp][0-9]+[/\\](?:Editor[/\\]Data|Unity\.app[/\\]Contents)[/\\]il2cpp[/\\]libil2cpp[/\\](?<file>[^:\x00]+\.cpp)\([0-9]+\)$")]
    private static partial Regex SourceLocation();

    internal static Version? Read(ImageDocument image)
    {
        ReadOnlySpan<byte> marker = " : Unsupported internal call for IL2CPP:"u8;
        Version? version = null;
        var files = new HashSet<string>(StringComparer.Ordinal);
        foreach (var range in image.Ranges.Where(r => !r.Writable && !r.Executable && r.FileSize > 0))
        {
            var data = image.Bytes.Span.Slice(checked((int)range.FileOffset), checked((int)range.FileSize));
            while (data.IndexOf(marker) is >= 0 and var index)
            {
                var prefix = data[Math.Max(0, index - 1024)..index];
                var path = Encoding.ASCII.GetString(prefix[(prefix.LastIndexOf((byte)0) + 1)..]);
                var location = SourceLocation().Match(path);
                if (location.Success && Version.TryParse(location.Groups["series"].Value, out var found))
                {
                    if (version != null && version != found) return null;
                    version = found;
                    files.Add(location.Groups["file"].Value);
                }
                data = data[(index + marker.Length)..];
            }
        }
        return files.Count >= 2 ? version : null;
    }
}
