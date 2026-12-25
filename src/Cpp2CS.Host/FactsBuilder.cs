#nullable enable
using System;
using System.Collections.Generic;
using System.Diagnostics;
using System.IO;
using System.Linq;
using Cpp2CS.Facts;
using Cpp2CS.Front.Arm64;
using Cpp2CS.Front.X64;
using Cpp2CS.Image;
using Cpp2CS.Machine.Flow;
using Cpp2CS.Model;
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
            var checks = new FactChecks();
            var (registrations, problems) = Step("registrations", () => RegistrationReader.Read(model, builder));
            checks.Add("registrations.read", "Error", registrations.Entries.Count, (IReadOnlyCollection<string>)problems,
                $"CodeRegistration 0x{builder.CodeRegistration:x}，MetadataRegistration 0x{builder.MetadataRegistration:x}，元数据版本 {model.MetadataVersion}");

            RuntimeStructLayout runtimeLayout;
            ICodeMap map;
            IMachine machine;
            ICodeScan scan;
            UsageSlots usages;
            IHelperDirectory helpers;
            InternalCallImplementations internalCalls;
            PInvokeCacheSlots pinvokeCaches;
            bool wrapperWithoutDestructor;
            bool useArm64Patterns = false;
            bool useX64Patterns = false;

            if (model.Image.Architecture == Architecture.Arm64)
            {
                var armMap = Step("codemap", () => CodeMap.Build(model.Image));
                var armMachine = new Arm64Machine(armMap);
                var armScan = Step("scan", () => CodeScan.Run(armMap));
                Step("checks.code", () => { CodeChecks.Run(checks, armMap, armScan, registrations); return 0; });
                usages = Step("usages", () => UsageSlots.Build(model, armMap, armScan));
                usages.Check(checks, registrations);
                runtimeLayout = Step("class-layout", () => SelectLayout(checks, ClassLayoutEvidence.Collect(armMap, armScan, usages, armMachine), builder.Formats, model.TargetAbi, options?.UnityVersion));
                helpers = Step("helpers", () => IdentifyArm64Helpers(armMachine, armMap, armScan, registrations, usages, checks, runtimeLayout));
                internalCalls = Step("internal-calls", () => InternalCallImplementations.Build(model, armMap, armScan, helpers, registrations, armMachine));
                pinvokeCaches = Step("pinvoke-caches", () => PInvokeCacheSlots.Build(model, armMap, armScan));
                Step("checks.exceptions", () => { ExceptionFacts.Check(checks, armMap, armScan, helpers); return 0; });
                Step("checks.runtime-layout", () => { LayoutChecks.Run(checks, armMap, armScan, helpers, runtimeLayout); return 0; });
                map = armMap;
                machine = armMachine;
                scan = armScan;
                wrapperWithoutDestructor = ThrowFacts.WrapperWithoutDestructor(checks);
                useArm64Patterns = true;
            }
            else if (model.Image.Architecture == Architecture.X64)
            {
                var x64Map = Step("codemap", () => X64CodeMap.Build(model.Image));
                var x64Machine = new X64Machine(x64Map);
                var x64Scan = Step("scan", () => X64CodeScan.Run(x64Map));
                useX64Patterns = true;
                Step("checks.code", () => { CodeChecks.Run(checks, x64Map, x64Scan, registrations); return 0; });
                usages = Step("usages", () => UsageSlots.Build(model, x64Map, x64Scan));
                usages.Check(checks, registrations);
                runtimeLayout = Step("class-layout", () => SelectLayout(checks, ClassLayoutEvidence.Collect(x64Map, x64Scan, usages, x64Machine), builder.Formats, model.TargetAbi, options?.UnityVersion));
                helpers = Step("helpers", () => IdentifyX64Helpers(x64Machine, x64Map, x64Scan, registrations, usages, checks, runtimeLayout));
                internalCalls = Step("internal-calls", () => InternalCallImplementations.Build(model, x64Map, x64Scan, helpers, registrations, x64Machine));
                pinvokeCaches = Step("pinvoke-caches", () => PInvokeCacheSlots.Build(model, x64Map, x64Scan));
                if (model.Image.Format == BinaryFormat.Elf64)
                {
                    Step("checks.exceptions", () => { X64ExceptionFacts.Check(checks, x64Map, x64Scan, helpers); return 0; });
                    wrapperWithoutDestructor = ThrowFacts.WrapperWithoutDestructor(checks);
                }
                else
                {
                    helpers = Step("static-math", () => StaticMathFunctions.Name(x64Machine, x64Map, x64Scan, helpers, internalCalls));
                    Step("checks.exceptions", () => { X64ExceptionFacts.CheckPe64(checks, x64Map, x64Scan, helpers); return 0; });
                    wrapperWithoutDestructor = ThrowFacts.WrapperWithoutDestructor(checks);
                }
                map = x64Map;
                machine = x64Machine;
                scan = x64Scan;
            }
            else
            {
                throw new NotSupportedException($"尚未支持的架构：{model.Image.Architecture}");
            }

            var layouts = new FieldLayouts(model, runtimeLayout);
            Step("layouts", () => { layouts.Check(checks); return 0; });
            var generic = registrations.Entries.Where(e => e.Kind is EntryKind.GenericMethod or EntryKind.GenericAdjustorThunk && e.Method is not null).ToArray();
            var shared = generic.Where(e => e.Method!.TypeArguments.Concat(e.Method.MethodArguments).Any(FieldLayouts.IsFullyShared)).ToArray();
            checks.Info("generic.fully-shared", generic.Length,
                $"泛型方法实例代码 {generic.Length} 个，其中实参含完全共享占位类型（偏移、大小经 RGCTX 在运行时取得）的 {shared.Length} 个；" +
                $"共享实例所属 Assembly-CSharp 类型 {shared.Count(e => e.Method!.Method.Owner.Assembly == "Assembly-CSharp.dll")} 个方法");
            IManagedAbi abi = model.Image.Architecture == Architecture.X64
                ? (model.Image.Format == BinaryFormat.Pe64
                    ? new Win64ManagedAbi(layouts, model.DataLayout, machine.Convention)
                    : new SysVManagedAbi(layouts, model.DataLayout, machine.Convention))
                : new ManagedAbi(layouts, runtimeLayout, model.DataLayout, machine.Convention);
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
                DefaultClasses = Step("default-classes", () => DefaultClasses.Build(model, map, scan, machine)),
                Layouts = layouts,
                RuntimeLayout = runtimeLayout,
                Abi = abi,
                Exceptions = machine.Exceptions,
                ExceptionWrapperWithoutDestructor = wrapperWithoutDestructor,
                Patterns = NullNativeCodePatterns.Instance,
                ShapeEvidence = NullNativeShapeEvidence.Instance,
                Checks = checks,
                Timings = timings,
                Options = options ?? new(),
            };
            if (useArm64Patterns)
            {
                basis = basis with
                {
                    Patterns = new Arm64CodePatterns(basis),
                    ShapeEvidence = new Arm64ShapeEvidence(basis),
                };
            }
            else if (useX64Patterns)
            {
                basis = basis with
                {
                    Patterns = new X64CodePatterns(basis),
                    ShapeEvidence = new X64ShapeEvidence(basis),
                };
            }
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

        /// <summary>
        /// 元数据文件头与注册表相符的格式可能不止一种，它们的运行时结构不同，用托管代码实际读取的偏移分开。
        /// 没有相符的，或者剩下的几种仍不相同，都停止，不用猜的偏移恢复。
        /// </summary>
        internal static RuntimeStructLayout SelectLayout(FactChecks checks, ClassLayoutEvidence evidence, IReadOnlyList<Il2CppFormat> formats, TargetAbi abi, UnityVersion? stated = null)
        {
            var candidates = formats;
            if (stated is { } version)
            {
                candidates = formats.Where(f => f.Covers(version)).ToArray();
                if (candidates.Count == 0) throw new NotSupportedException($"这个文件的元数据和注册表不是 Unity {version} 的，相符的是 {string.Join("；", formats)}");
            }
            var conflicts = candidates.Select(f => (Format: f, Found: evidence.Conflicts(f.Layout(abi)))).OrderBy(c => c.Found.Count).ToArray();
            if (conflicts[0].Found.Count > 0)
                throw new NotSupportedException($"尚未支持这个文件的运行时结构布局。最接近的是 {conflicts[0].Format}，不同之处：{string.Join("；", conflicts[0].Found)}");
            var fitting = conflicts.Where(c => c.Found.Count == 0).Select(c => c.Format).ToArray();
            if (fitting.Any(f => !f.SameLayout(fitting[0], abi)))
                throw new NotSupportedException($"有几种运行时结构布局都与代码相符，需要用 --unity-version 指明版本：{string.Join("；", fitting.AsEnumerable())}");
            checks.Info("layout.class-reads", evidence.Reads.Values.Sum(), $"经 TypeInfo 槽位读取 Il2CppClass 的偏移与 {string.Join("；", fitting.AsEnumerable())} 的布局相符：{evidence}");
            return fitting[0].Layout(abi);
        }

        /// <summary>托管代码调用的、没有托管所有者的目标：运行时 helper、PLT 导入，以及 il2cpp 节中生成的无元数据函数。</summary>
        private static IHelperDirectory IdentifyArm64Helpers(IMachine machine, ICodeMap map, ICodeScan scan, Registrations registrations, UsageSlots usages, FactChecks checks, RuntimeStructLayout runtimeLayout)
        {
            var targets = CollectHelperTargets(map, scan, registrations);
            RuntimeHelpers fingerprint;
            SymbolHelperProvider? symbols = null;
            IHelperDirectory helpers;
            // 指纹逐条比对指令，换了编译器或版本就可能对不上；对不上的再按与架构无关的语义规则认。
            var semantic = new SemanticHelperProvider(machine, map, scan, runtimeLayout, usages.SlotAddressBeforeCall);
            if (map.Image.SymbolsSource is null)
            {
                fingerprint = new RuntimeHelpers(map, scan, runtimeLayout, usages.SlotAddressBeforeCall);
                helpers = HelperDirectory.Merge(targets, fingerprint, semantic);
            }
            else
            {
                fingerprint = new RuntimeHelpers(map, scan, runtimeLayout, usages.SlotAddressBeforeCall);
                symbols = new SymbolHelperProvider(map, SymbolHelperProvider.ElfAbiSymbols, scan, registrations.ByAddress.ContainsKey);
                helpers = HelperDirectory.Merge(targets, symbols, fingerprint, semantic);
            }
            RecordHelperChecks(map, checks, helpers);
            fingerprint.Freeze();
            semantic.Freeze();
            symbols?.Freeze();
            return helpers;
        }

        private static IHelperDirectory IdentifyX64Helpers(IMachine machine, ICodeMap map, ICodeScan scan, Registrations registrations, UsageSlots usages, FactChecks checks, RuntimeStructLayout runtimeLayout)
        {
            var targets = CollectHelperTargets(map, scan, registrations);
            var abiSymbols = map.Image.Format == BinaryFormat.Pe64
                ? X64Machine.Win64AbiHelperSymbols
                : X64Machine.ElfAbiHelperSymbols;
            SemanticHelperProvider semantic;
            SymbolHelperProvider? symbols = null;
            IHelperDirectory helpers;
            if (map.Image.SymbolsSource is null)
            {
                semantic = SemanticHelperProvider.Identify(machine, map, scan, targets, usages.SlotAddressBeforeCall, runtimeLayout);
                helpers = semantic;
            }
            else
            {
                semantic = new SemanticHelperProvider(machine, map, scan, runtimeLayout, usages.SlotAddressBeforeCall);
                symbols = new SymbolHelperProvider(map, abiSymbols, scan, registrations.ByAddress.ContainsKey);
                helpers = HelperDirectory.Merge(targets, symbols, semantic);
            }
            RecordHelperChecks(map, checks, helpers);
            semantic.Freeze();
            symbols?.Freeze();
            return helpers;
        }

        private static Dictionary<ulong, int> CollectHelperTargets(ICodeMap map, ICodeScan scan, Registrations registrations)
        {
            var targets = new Dictionary<ulong, int>();
            for (var i = 0; i < map.Functions.Count; i++)
            {
                if (map.Functions[i].Region != CodeRegion.Managed) continue;
                foreach (var r in scan.Of(i))
                    if (r.Kind is RefKind.Call or RefKind.TailCall && !registrations.ByAddress.ContainsKey(r.Target))
                        targets[r.Target] = targets.GetValueOrDefault(r.Target) + 1;
            }
            return targets;
        }

        private static void RecordHelperChecks(ICodeMap map, FactChecks checks, IHelperDirectory helpers)
        {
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
        }
    }
}
