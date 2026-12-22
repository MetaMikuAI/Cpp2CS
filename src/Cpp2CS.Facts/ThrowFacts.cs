namespace Cpp2CS.Facts;

/// <summary>一处传给 __cxa_throw 的实参。TypeInfo、Destructor 为 null 表示没有证出来，Name 是 TypeInfo 的 RTTI 名。</summary>
public sealed record ThrowSite(ulong Entry, ulong Site, CodeRegion Region, bool CalledByManaged, bool ThrowHelperPath, ulong? TypeInfo, ulong? Destructor, string? Name);

/// <summary>托管异常抛出与捕获的全程序核验项，以及由它们得出的事实。抛出点的实参和处理体的类型由各前端求出。</summary>
public static class ThrowFacts
{
    /// <summary>Itanium RTTI 中托管异常包装的类型名。</summary>
    public const string WrapperName = "22Il2CppExceptionWrapper";
    /// <summary>E1：托管抛出点抛出的都是 wrapper。</summary>
    public const string ThrowWrapperCheck = "eh.E1.throw-wrapper";
    /// <summary>E2：托管处理体只捕获 wrapper。</summary>
    public const string SelectorWrapperCheck = "eh.E2.selector-wrapper";
    /// <summary>E3：托管抛出点抛出的对象都没有析构回调，且其中有确认为 wrapper 的抛出。</summary>
    public const string ThrowDestructorCheck = "eh.E3.throw-destructor";

    /// <summary>
    /// wrapper 没有析构回调，且托管处理体只捕获 wrapper（E3、E2 均通过）。成立时结束 catch 不会再次抛出托管异常。
    /// 析构回调由抛出对象的类型决定，因此只需要有 wrapper 的见证，不要求每个抛出点的类型都能解析（E1）。
    /// </summary>
    public static bool WrapperWithoutDestructor(FactChecks checks) => Passed(checks, ThrowDestructorCheck) && Passed(checks, SelectorWrapperCheck);

    private static bool Passed(FactChecks checks, string name) => checks.All.Any(c => c.Name == name && c.Passed);

    /// <summary>逐点核验 __cxa_throw 的 RTTI（E1）与析构器（E3），两项分别记录。只计托管抛出点与托管代码使用的抛出 helper。</summary>
    public static void AddItaniumThrows(FactChecks checks, ThrowSite[] throws, string typeRegister, string destructorRegister)
    {
        var relevant = throws.Where(s => s.Region == CodeRegion.Managed || s.CalledByManaged || s.ThrowHelperPath).ToArray();
        List<string> Errors(Func<ThrowSite, bool> violates)
        {
            var errors = relevant.Where(violates)
                .Select(s => $"0x{s.Entry:x}@0x{s.Site:x} {typeRegister}=0x{s.TypeInfo:x} destructor=0x{s.Destructor:x} RTTI={s.Name ?? "未解析"}").ToList();
            if (relevant.Length == 0) errors.Add("没有找到托管 __cxa_throw 见证");
            return errors;
        }
        checks.Add(ThrowWrapperCheck, "Error", relevant.Length, Errors(s => s.Name != WrapperName),
            $"全映像 __cxa_throw {throws.Length} 处；托管直接抛出 {relevant.Count(s => s.Region == CodeRegion.Managed)} 处；" +
            $"抛出 helper 终端 {relevant.Count(s => s.Region != CodeRegion.Managed)} 处（含 Raise/Rethrow 唯一调用包装链）。逐点核验 {typeRegister} 的 RTTI 名为 {WrapperName}；不证明任意原生服务不会抛出外来异常。");
        var destructors = Errors(s => s.Destructor != 0);
        if (relevant.Length > 0 && !relevant.Any(s => s.Name == WrapperName)) destructors.Add($"没有 RTTI 名为 {WrapperName} 的抛出见证");
        checks.Add(ThrowDestructorCheck, "Error", relevant.Length, destructors, $"范围同 E1；逐点核验 {destructorRegister} 析构器为空，且至少一处确认抛出 {WrapperName}。");
    }
}
