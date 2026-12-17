#nullable enable
using System;
using System.Collections.Generic;
using System.Diagnostics;
using System.IO;
using System.Linq;
using Cpp2CS.Facts;
using Cpp2CS.Front.Arm64;
using Cpp2CS.Machine.Flow;
using Cpp2CS.Runtime;

namespace Cpp2CS.Input
{
    /// <summary>从磁盘上的 libil2cpp.so 与 global-metadata.dat 建立 <see cref="ProgramFacts"/>，并运行全部不变式检查。</summary>
    public static class FactsBuilder
    {
        public static ProgramFacts Build(string binaryPath, string metadataPath, Action<string>? log = null, bool inferUnregistered = true, string? cacheDirectory = null, Cpp2CS.Options.RecoveryOptions? options = null, IDerivedFactsBuilder? derived = null)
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

            var (model, builder) = Step("model", () => ModelBuilder.Load(binaryPath, metadataPath, options?.SymbolsFile));
            var runtimeLayout = RuntimeLayoutTable.Get(model.TargetAbi);
            var map = Step("codemap", () => CodeMap.Build(model.Image));
            var machine = new Arm64Machine(map);
            var scan = Step("scan", () => CodeScan.Run(map));
            var (registrations, problems) = Step("registrations", () => RegistrationReader.Read(model, builder.CodeRegistration, builder.MetadataRegistration));

            var checks = new FactChecks();
            checks.Add("registrations.read", "Error", registrations.Entries.Count, (IReadOnlyCollection<string>)problems,
                $"CodeRegistration 0x{builder.CodeRegistration:x}，MetadataRegistration 0x{builder.MetadataRegistration:x}，元数据版本 {model.MetadataVersion}");
            Step("checks.code", () => { CodeChecks.Run(checks, map, scan, registrations); return 0; });
            var usages = Step("usages", () => UsageSlots.Build(model, map, scan));
            usages.Check(checks, registrations);
            var helpers = Step("helpers", () => IdentifyHelpers(map, scan, registrations, usages, checks, runtimeLayout));
            var internalCalls = Step("internal-calls", () => InternalCallImplementations.Build(model, map, scan, helpers, registrations, machine));
            var pinvokeCaches = Step("pinvoke-caches", () => PInvokeCacheSlots.Build(model, map, scan));
            Step("checks.exceptions", () => { ExceptionFacts.Check(checks, map, scan, helpers); return 0; });
            Step("checks.runtime-layout", () => { LayoutChecks.Run(checks, map, scan, helpers, runtimeLayout); return 0; });
            var layouts = new FieldLayouts(model);
            Step("layouts", () => { layouts.Check(checks); return 0; });
            var generic = registrations.Entries.Where(e => e.Kind is EntryKind.GenericMethod or EntryKind.GenericAdjustorThunk && e.Method is not null).ToArray();
            var shared = generic.Where(e => e.Method!.TypeArguments.Concat(e.Method.MethodArguments).Any(FieldLayouts.IsFullyShared)).ToArray();
            checks.Info("generic.fully-shared", generic.Length,
                $"泛型方法实例代码 {generic.Length} 个，其中实参含完全共享占位类型（偏移、大小经 RGCTX 在运行时取得）的 {shared.Length} 个；" +
                $"共享实例所属 Assembly-CSharp 类型 {shared.Count(e => e.Method!.Method.Owner.Assembly == "Assembly-CSharp.dll")} 个方法");
            var basis = new BaseFacts
            {
                Model = model,
                Code = map,
                Scan = scan,
                Machine = machine,
                Registrations = registrations,
                Usages = usages,
                Helpers = helpers,
                InternalCalls = internalCalls,
                PInvokeCaches = pinvokeCaches,
                Layouts = layouts,
                RuntimeLayout = RuntimeLayoutTable.Get(model.TargetAbi),
                Abi = new ManagedAbi(layouts, runtimeLayout, model.DataLayout, machine.Convention),
                Exceptions = machine.Exceptions,
                ExceptionWrapperWithoutDestructor = ExceptionFacts.WrapperWithoutDestructor(checks),
                Patterns = NullNativeCodePatterns.Instance,
                ShapeEvidence = NullNativeShapeEvidence.Instance,
                Checks = checks,
                Timings = timings,
                Options = options ?? new(),
            };
            basis = basis with
            {
                Patterns = new Arm64CodePatterns(basis),
                ShapeEvidence = new Arm64ShapeEvidence(basis),
            };
            var registered = new ProgramFacts(basis);
            IUnregisteredFacts inferred = EmptyFactTables.Unregistered;
            IAdjustorFacts adjustors = EmptyFactTables.Adjustors;
            if (derived is not null)
            {
                if (inferUnregistered)
                {
                    cacheDirectory ??= basis.Options.FactCacheDirectory ?? Path.Combine(".cpp2cs", "unregistered");
                    inferred = Step("unregistered", () => UnregisteredFactsCache.GetOrBuild(registered, metadataPath, cacheDirectory, log, derived));
                }
                else inferred = UnregisteredMethods.Empty;
                adjustors = derived.BuildAdjustors(basis);
            }
            timings["total"] = Math.Round(clock.Elapsed.TotalSeconds, 3);
            return new ProgramFacts(basis) { Unregistered = inferred, AdjustorTargets = adjustors };
        }

        /// <summary>托管代码调用的、没有托管所有者的目标：运行时 helper、PLT 导入，以及 il2cpp 节中生成的无元数据函数。</summary>
        private static IHelperDirectory IdentifyHelpers(ICodeMap map, ICodeScan scan, Registrations registrations, UsageSlots usages, FactChecks checks, RuntimeStructLayout runtimeLayout)
        {
            var targets = new Dictionary<ulong, int>();
            for (var i = 0; i < map.Functions.Count; i++)
            {
                if (map.Functions[i].Region != CodeRegion.Managed) continue;
                foreach (var r in scan.Of(i))
                    if (r.Kind is RefKind.Call or RefKind.TailCall && !registrations.ByAddress.ContainsKey(r.Target))
                        targets[r.Target] = targets.GetValueOrDefault(r.Target) + 1;
            }
            RuntimeHelpers fingerprint;
            SymbolHelperProvider? symbols = null;
            IHelperDirectory helpers;
            if (map.Image.SymbolsSource is null)
            {
                fingerprint = RuntimeHelpers.Identify(map, scan, targets, usages.SlotAddressBeforeCall, runtimeLayout);
                helpers = fingerprint;
            }
            else
            {
                fingerprint = new RuntimeHelpers(map, scan, runtimeLayout, usages.SlotAddressBeforeCall);
                symbols = new SymbolHelperProvider(map, SymbolHelperProvider.ElfAbiSymbols, scan, registrations.ByAddress.ContainsKey);
                helpers = HelperDirectory.Merge(targets, symbols, fingerprint);
            }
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
            checks.Info("helpers.generated", generated.Length,
                $"il2cpp 节中没有元数据所有者、被托管代码调用的生成函数 {generated.Length} 个；" + Census(generated));
            fingerprint.Freeze();
            symbols?.Freeze();
            return helpers;
        }
    }
}
