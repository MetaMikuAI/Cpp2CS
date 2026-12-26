using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;
using System.Reflection.PortableExecutable;
using ILVerify;
using Internal.TypeSystem;

namespace Cpp2CS.Pipeline;

/// <summary>对本次发布的实际 PE 和方法令牌做 ILVerify。整个批次共用程序集解析上下文。</summary>
public static class PublishedCilVerifier
{
    public const string MarkerFreeValidation = "passed-marker-free-bodies";
    public readonly record struct MethodToken(string Module, int Token);
    public sealed record Failure(EmissionProblemKind Kind, string Detail, IReadOnlyList<int>? ILOffsets = null);

    /// <summary>按批校验；校验器在个别方法上抛 InvalidCastException 时逐批减半重跑，只剩一个仍抛的按“校验器异常”判不合法。</summary>
    public static Dictionary<MethodToken, Failure> CheckAll(string directory, IReadOnlyDictionary<string, string> images,
        IEnumerable<MethodToken> methods)
    {
        var result = new Dictionary<MethodToken, Failure>();
        void Go(MethodToken[] batch)
        {
            if (batch.Length == 0) return;
            try
            {
                foreach (var (key, value) in Check(directory, images, batch)) result[key] = value;
            }
            catch (InvalidCastException)
            {
                if (batch.Length == 1) result[batch[0]] = new(EmissionProblemKind.InvalidCil, "校验器异常");
                else
                {
                    var half = batch.Length / 2;
                    Go(batch[..half]);
                    Go(batch[half..]);
                }
            }
        }
        foreach (var chunk in methods.Distinct().Chunk(400)) Go(chunk);
        return result;
    }

    public static Dictionary<MethodToken, Failure> Check(string directory, IReadOnlyDictionary<string, string> images,
        IEnumerable<MethodToken> methods)
    {
        var candidates = methods.Distinct().ToArray();
        if (candidates.Length == 0) return [];
        var failures = new Dictionary<MethodToken, Failure>();
        using var files = new PublishedFiles(directory, images);
        var verifier = new Verifier(files);
        if (!images.ContainsKey("mscorlib"))
            return candidates.ToDictionary(m => m, _ => new Failure(EmissionProblemKind.VerificationUnavailable, "ILVerify 缺少系统程序集 mscorlib"));
        verifier.SetSystemModuleName(AssemblyNameInfo.Parse("mscorlib"));
        foreach (var group in candidates.GroupBy(m => m.Module))
        {
            if (!images.Values.Contains(group.Key, StringComparer.OrdinalIgnoreCase))
            {
                foreach (var method in group) failures.Add(method, new(EmissionProblemKind.VerificationUnavailable, "ILVerify 找不到已发布的方法模块"));
                continue;
            }
            var pe = files.Open(group.Key);
            foreach (var method in group)
            {
                var handle = (MethodDefinitionHandle)MetadataTokens.Handle(method.Token);
                files.Missing = null;
                try
                {
                    var errors = verifier.Verify(pe, handle).ToArray();
                    if (errors.Length == 0 && files.Missing is null) continue;
                    var details = new List<string>();
                    var offsets = new SortedSet<int>();
                    bool unavailable = files.Missing is not null;
                    if (files.Missing is { } missing) details.Add($"缺少发布依赖 {missing}");
                    foreach (var error in errors)
                    {
                        unavailable |= error.ExceptionID == ExceptionStringID.FileLoadErrorGeneric
                            || error.Code is VerifierError.Unverifiable or VerifierError.UnmanagedPointer
                            || error.Code == VerifierError.None && error.ExceptionID is null;
                        var detail = error.ExceptionID?.ToString() ?? error.Code.ToString();
                        if (error.ErrorArguments?.FirstOrDefault(a => a.Name == "Offset")?.Value is { } value)
                        {
                            var offset = Convert.ToInt32(value);
                            offsets.Add(offset);
                            detail = $"IL_{offset:x4} {detail}";
                            // 写只读字段和取它的地址报的是同一类错误，要分得开。
                            if (error.Code == VerifierError.InitOnly && AddressOfStatic(pe, handle, offset)) detail += " ldsflda";
                        }
                        foreach (var argument in error.ErrorArguments ?? [])
                            if (argument.Name is "Found" or "Expected" or "Token") detail += $" {argument.Name}={argument.Value}";
                        details.Add(detail);
                    }
                    failures.Add(method, new(unavailable ? EmissionProblemKind.VerificationUnavailable : EmissionProblemKind.InvalidCil,
                        $"ILVerify {string.Join("；", details)}", offsets.Count == 0 ? null : offsets.ToArray()));
                }
                catch (Exception ex) when (ex is TypeSystemException or BadImageFormatException or TypeLoadException
                    or NotSupportedException or NotImplementedException)
                {
                    failures.Add(method, new(EmissionProblemKind.VerificationUnavailable,
                        files.Missing is { } name ? $"ILVerify 缺少发布依赖 {name}" : $"ILVerify 无法验证 ({ex.GetType().Name})"));
                }
            }
        }
        return failures;
    }

    private static bool AddressOfStatic(PEReader pe, MethodDefinitionHandle method, int offset) =>
        pe.GetMethodBody(pe.GetMetadataReader().GetMethodDefinition(method).RelativeVirtualAddress).GetILContent()[offset] == (byte)ILOpCode.Ldsflda;

    private sealed class PublishedFiles(string directory, IReadOnlyDictionary<string, string> images) : IResolver, IDisposable
    {
        private readonly Dictionary<string, PEReader> readers = new(StringComparer.OrdinalIgnoreCase);
        public string? Missing { get; set; }

        public PEReader Open(string file)
        {
            if (string.IsNullOrEmpty(file) || file != Path.GetFileName(file)) throw new InvalidDataException("发布映像名称不是文件名");
            if (!readers.TryGetValue(file, out var pe))
                readers.Add(file, pe = new PEReader(File.OpenRead(Path.Combine(directory, file))));
            return pe;
        }

        public PEReader? ResolveAssembly(AssemblyNameInfo name)
        {
            if (!images.TryGetValue(name.Name, out var image)) return Absent(name.Name);
            var pe = Open(image);
            var actual = pe.GetMetadataReader().GetAssemblyDefinition().GetAssemblyNameInfo();
            if (name.Version is not null && name.Version != actual.Version
                || name.CultureName is not null && !string.Equals(name.CultureName, actual.CultureName ?? "", StringComparison.OrdinalIgnoreCase)
                || !name.PublicKeyOrToken.IsDefaultOrEmpty && !(name.ToAssemblyName().GetPublicKeyToken() ?? []).SequenceEqual(actual.ToAssemblyName().GetPublicKeyToken() ?? []))
                return Absent(name.FullName);
            return pe;
        }

        public PEReader? ResolveModule(AssemblyNameInfo owner, string file) =>
            images.TryGetValue(owner.Name, out var image) && string.Equals(image, file, StringComparison.OrdinalIgnoreCase)
                ? ResolveAssembly(owner) : Absent(file);

        private PEReader? Absent(string name) { Missing = name; return null; }
        public void Dispose() { foreach (var reader in readers.Values) reader.Dispose(); }
    }
}
