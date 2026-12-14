using System.Diagnostics;
using Cpp2CS.Facts;
using Cpp2CS.Front.Arm64;
using Cpp2CS.Front.X64;
using Cpp2CS.Image;
using Cpp2CS.Input;
using Cpp2CS.Model;
using Cpp2CS.Options;
using Cpp2CS.Runtime;
using Cpp2CS.Waist;

namespace Cpp2CS.Pipeline;

/// <summary>组合后的基础事实与对应平台前端的指令提升器。</summary>
public sealed record FactsBundle(ProgramFacts Facts, IInstructionLifter Machine);

/// <summary>组合根：从磁盘二进制与元数据装配对应平台前端，建立基础事实并运行不变式检查。</summary>
public static class FactsBuilder
{
    public static FactsBundle Build(string binaryPath, string metadataPath, Action<string>? log = null, RecoveryOptions? options = null) =>
        Build(() => ModelBuilder.LoadModel(binaryPath, metadataPath, options?.SymbolsFile), log, options);

    public static FactsBundle Build((ProgramModel Model, RegistrationInfo Registration) input, Action<string>? log = null, RecoveryOptions? options = null) =>
        Build(() => input, log, options);

    private static FactsBundle Build(Func<(ProgramModel Model, RegistrationInfo Registration)> load, Action<string>? log, RecoveryOptions? options)
    {
        var timings = new Dictionary<string, double>();
        var clock = Stopwatch.StartNew();
        T Step<T>(string name, Func<T> action)
        {
            var start = clock.Elapsed.TotalSeconds;
            var result = action();
            timings[name] = Math.Round(clock.Elapsed.TotalSeconds - start, 3);
            log?.Invoke($"{name}: {timings[name]:F1}s");
            return result;
        }

        var (model, registration) = Step("model", load);
        return model.Image.Machine switch
        {
            ImageMachine.Arm64 => BuildArm64(model, registration, timings, clock, log, options),
            ImageMachine.X64 => BuildX64(model, registration, timings, clock, log, options),
            var machine => throw new NotSupportedException($"当前尚未实现 {machine} 前端，请仅对支持的架构建立完整事实。"),
        };
    }

    private static FactsBundle BuildArm64(ProgramModel model, RegistrationInfo registration,
        Dictionary<string, double> timings, Stopwatch clock, Action<string>? log, RecoveryOptions? options)
    {
        T Step<T>(string name, Func<T> action)
        {
            var start = clock.Elapsed.TotalSeconds;
            var result = action();
            timings[name] = Math.Round(clock.Elapsed.TotalSeconds - start, 3);
            log?.Invoke($"{name}: {timings[name]:F1}s");
            return result;
        }

        var imageContract = new ImageView(model.Image);
        var map = Step("codemap", () => CodeMap.Build(model.Image));
        var scan = Step("scan", () => CodeScan.Run(map));
        var (registrations, problems) = Step("registrations", () => RegistrationReader.Read(model, registration.Code, registration.Metadata, registration.Version));

        var checks = new FactChecks();
        checks.Add("registrations.read", "Error", registrations.Entries.Count, (IReadOnlyCollection<string>)problems,
            $"CodeRegistration 0x{registration.Code:x}，MetadataRegistration 0x{registration.Metadata:x}，元数据版本 {model.MetadataVersion}");
        Step("checks.code", () =>
        {
            CodeChecks.Run(checks, map, scan, registrations);
            Arm64CodeChecks.Run(checks, map);
            return 0;
        });
        var usages = Step("usages", () => UsageSlots.Build(model, map, scan));
        usages.Check(checks, registrations);
        var helpers = Step("helpers", () => IdentifyArm64Helpers(map, scan, imageContract.RuntimeLayout, registrations, usages, checks));
        Step("checks.exceptions", () => { ExceptionFacts.Check(checks, map, scan, helpers); return 0; });
        Step("checks.runtime-layout", () => { LayoutChecks.Run(checks, map, scan, helpers, imageContract.RuntimeLayout); return 0; });
        var layouts = new FieldLayouts(model);
        Step("layouts", () => { layouts.Check(checks); return 0; });
        var generic = registrations.Entries.Where(e => e.Kind is EntryKind.GenericMethod or EntryKind.GenericAdjustorThunk && e.Method is not null).ToArray();
        var shared = generic.Where(e => e.Method!.TypeArguments.Concat(e.Method.MethodArguments).Any(SharedTypes.IsFullyShared)).ToArray();
        checks.Info("generic.fully-shared", generic.Length,
            $"泛型方法实例代码 {generic.Length} 个，其中实参含完全共享占位类型（偏移、大小经 RGCTX 在运行时取得）的 {shared.Length} 个；" +
            $"共享实例所属 Assembly-CSharp 类型 {shared.Count(e => e.Method!.Method.Owner.Assembly == "Assembly-CSharp.dll")} 个方法");

        var machine = new Arm64Machine(map, imageContract);
        var abi = new ManagedAbi(layouts, machine.Convention);
        bool HasKnownIdentity(ulong address) =>
            registrations.At(address).Length != 0 || helpers.At(address) is { Kind: not HelperKind.Unknown };

        var basis = new BaseFacts
        {
            Model = model,
            ImageContract = imageContract,
            Code = map,
            Scan = scan,
            Registrations = registrations,
            Usages = usages,
            Helpers = helpers,
            PlatformImports = machine.PlatformImports,
            Layouts = layouts,
            Abi = abi,
            Checks = checks,
            Timings = timings,
            Options = options ?? new(),
            SharedFieldWriteTemplate = target => SharedFieldTemplates.Write(map, helpers, HasKnownIdentity, target) is not null,
        };
        timings["total"] = Math.Round(clock.Elapsed.TotalSeconds, 3);
        return new(new ProgramFacts(basis), machine);
    }

    private static FactsBundle BuildX64(ProgramModel model, RegistrationInfo registration,
        Dictionary<string, double> timings, Stopwatch clock, Action<string>? log, RecoveryOptions? options)
    {
        if (model.Image.Format is not (BinaryFormat.Elf64 or BinaryFormat.Pe64))
            throw new NotSupportedException($"当前 x64 前端支持 ELF SysV 与 PE Win64；暂不支持 {model.Image.Format}。");
        var isPe = model.Image.Format == BinaryFormat.Pe64;

        T Step<T>(string name, Func<T> action)
        {
            var start = clock.Elapsed.TotalSeconds;
            var result = action();
            timings[name] = Math.Round(clock.Elapsed.TotalSeconds - start, 3);
            log?.Invoke($"{name}: {timings[name]:F1}s");
            return result;
        }

        var imageContract = new ImageView(model.Image);
        var machine = new X64Machine(imageContract);
        var map = Step("codemap", () => X64CodeMap.Build(model.Image));
        var scan = Step("scan", () => X64CodeScan.Run(map));
        var (registrations, problems) = Step("registrations", () => RegistrationReader.Read(model, registration.Code, registration.Metadata, registration.Version));

        var checks = new FactChecks();
        checks.Add("registrations.read", "Error", registrations.Entries.Count, (IReadOnlyCollection<string>)problems,
            $"CodeRegistration 0x{registration.Code:x}，MetadataRegistration 0x{registration.Metadata:x}，元数据版本 {model.MetadataVersion}");
        Step("checks.code", () =>
        {
            CodeChecks.Run(checks, map, scan, registrations);
            return 0;
        });
        var usages = Step("usages", () => UsageSlots.Build(model, map, scan));
        usages.Check(checks, registrations);
        var abiHelperSymbols = isPe ? X64Machine.Win64AbiHelperSymbols : X64Machine.ElfAbiHelperSymbols;
        var helpers = Step("helpers", () => IdentifySymbolHelpers(map, scan, registrations, checks, abiHelperSymbols, machine.PlatformImports, machine.Convention));
        if (!isPe) Step("checks.exceptions", () => { X64ExceptionFacts.Check(checks, map, scan, helpers); return 0; });
        var layouts = new FieldLayouts(model);
        Step("layouts", () => { layouts.Check(checks); return 0; });
        var generic = registrations.Entries.Where(e => e.Kind is EntryKind.GenericMethod or EntryKind.GenericAdjustorThunk && e.Method is not null).ToArray();
        var shared = generic.Where(e => e.Method!.TypeArguments.Concat(e.Method.MethodArguments).Any(SharedTypes.IsFullyShared)).ToArray();
        checks.Info("generic.fully-shared", generic.Length,
            $"泛型方法实例代码 {generic.Length} 个，其中实参含完全共享占位类型（偏移、大小经 RGCTX 在运行时取得）的 {shared.Length} 个；" +
            $"共享实例所属 Assembly-CSharp 类型 {shared.Count(e => e.Method!.Method.Owner.Assembly == "Assembly-CSharp.dll")} 个方法");

        IManagedAbi abi = isPe
            ? new Win64ManagedAbi(layouts, machine.Convention)
            : new SysVManagedAbi(layouts, machine.Convention);

        var basis = new BaseFacts
        {
            Model = model,
            ImageContract = imageContract,
            Code = map,
            Scan = scan,
            Registrations = registrations,
            Usages = usages,
            Helpers = helpers,
            PlatformImports = machine.PlatformImports,
            Layouts = layouts,
            Abi = abi,
            Checks = checks,
            Timings = timings,
            Options = options ?? new(),
            SharedFieldWriteTemplate = _ => false,
        };
        timings["total"] = Math.Round(clock.Elapsed.TotalSeconds, 3);
        return new(new ProgramFacts(basis), machine);
    }

    private static SymbolHelperProvider IdentifySymbolHelpers(IFunctionDirectory map, ICodeScan scan,
        Registrations registrations, FactChecks checks, IReadOnlyDictionary<string, HelperKind> abiSymbols,
        IPlatformImports? platformImports = null, CallingConvention? convention = null)
    {
        var targets = new Dictionary<ulong, int>();
        for (var i = 0; i < map.Functions.Count; i++)
        {
            if (map.Functions[i].Region != CodeRegion.Managed) continue;
            foreach (var r in scan.Of(i))
                if (r.Kind is RefKind.Call or RefKind.TailCall && !registrations.ByAddress.ContainsKey(r.Target))
                    targets[r.Target] = targets.GetValueOrDefault(r.Target) + 1;
        }
        var provider = new SymbolHelperProvider(map, abiSymbols, scan, platformImports, convention, registrations.ByAddress.ContainsKey);
        provider.Identify(targets);
        var all = provider.Helpers.Values.ToArray();
        string Census(IEnumerable<RuntimeHelper> list) => string.Join("，", list.GroupBy(h => h.Kind).OrderByDescending(g => g.Sum(h => h.CallSites))
            .Select(g => $"{g.Key}={g.Count()}个/{g.Sum(h => h.CallSites)}次"));
        var runtime = all.Where(h => map.RegionOf(h.Address) != CodeRegion.Managed).ToArray();
        var generated = all.Where(h => map.RegionOf(h.Address) == CodeRegion.Managed).ToArray();
        var unknown = runtime.Where(h => h.Kind == HelperKind.Unknown).OrderByDescending(h => h.CallSites).ToArray();
        long sites = runtime.Sum(h => h.CallSites);
        checks.Add("helpers.runtime", "Warning", sites,
            unknown.Select(h => $"0x{h.Address:x} {h.CallSites} 次：{h.Evidence}").ToArray(),
            $"托管代码对运行时/PLT 目标的调用点 {sites}，符号表未映射 {unknown.Sum(h => h.CallSites)}（{unknown.Length} 个目标）；" + Census(runtime), samples: 25);
        checks.Info("helpers.generated", generated.Sum(h => h.CallSites),
            $"il2cpp 节中没有元数据所有者、被托管代码调用的生成函数 {generated.Length} 个；" + Census(generated));
        provider.Freeze();
        return provider;
    }

    /// <summary>托管代码调用的、没有托管所有者的目标：运行时 helper、导入桩，以及托管代码节中生成的无元数据函数。</summary>
    private static RuntimeHelpers IdentifyArm64Helpers(CodeMap map, CodeScan scan, RuntimeStructLayout layout,
        Registrations registrations, UsageSlots usages, FactChecks checks)
    {
        var targets = new Dictionary<ulong, int>();
        for (var i = 0; i < map.Functions.Count; i++)
        {
            if (map.Functions[i].Region != CodeRegion.Managed) continue;
            foreach (var r in scan.Of(i))
                if (r.Kind is RefKind.Call or RefKind.TailCall && !registrations.ByAddress.ContainsKey(r.Target))
                    targets[r.Target] = targets.GetValueOrDefault(r.Target) + 1;
        }
        var helpers = RuntimeHelpers.Identify(map, scan, layout, targets, usages.SlotAddressBeforeCall, registrations.ByAddress.ContainsKey);
        var all = helpers.Helpers.Values.ToArray();
        string Census(IEnumerable<RuntimeHelper> list) => string.Join("，", list.GroupBy(h => h.Kind).OrderByDescending(g => g.Sum(h => h.CallSites))
            .Select(g => $"{g.Key}={g.Count()}个/{g.Sum(h => h.CallSites)}次"));
        var runtime = all.Where(h => map.RegionOf(h.Address) != CodeRegion.Managed).ToArray();
        var generated = all.Where(h => map.RegionOf(h.Address) == CodeRegion.Managed).ToArray();
        var unknown = runtime.Where(h => h.Kind == HelperKind.Unknown).OrderByDescending(h => h.CallSites).ToArray();
        long sites = runtime.Sum(h => h.CallSites);
        checks.Add("helpers.runtime", "Warning", sites,
            unknown.Select(h => $"0x{h.Address:x} {h.CallSites} 次：{h.Evidence}").ToArray(),
            $"托管代码对运行时/PLT 目标的调用点 {sites}，未识别 {unknown.Sum(h => h.CallSites)}（{unknown.Length} 个目标）；" + Census(runtime), samples: 25);
        checks.Info("helpers.generated", generated.Sum(h => h.CallSites),
            $"il2cpp 节中没有元数据所有者、被托管代码调用的生成函数 {generated.Length} 个；" + Census(generated));
        helpers.Freeze();
        return helpers;
    }
}
