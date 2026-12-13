using System.Globalization;
using System.Text.Json;
using Cpp2CS.Facts;
using Cpp2CS.Model;
using Cpp2CS.Pipeline;

namespace Cpp2CS.Judge.Execution;

/// <summary>
/// 仅执行原生侧并输出事件序列的核对入口（不经过恢复或 CIL，不参与执行对照结论）。
/// 用于跨平台原生对原生核对：在无 CIL 抛出计划时，先在 ARM64 侧不注入运行以枚举受保护的调用事件，
/// 再将冻结的 (方法, 种子, 调用事件序号, 异常类型) 计划分别交给 ARM64 与 Windows 原生侧运行并比较事件序列。
/// </summary>
internal static class NativeTraceCheck
{
    private const int DefaultCases = 16;

    private sealed record TracePlanRow(string Assembly, string Method, int Seed, int? CallEvent, string? ExceptionType, string[] CalleeHints);

    private sealed record ObservedCall(int Index, ulong Target, bool Protected);

    public static int Run(string binary, string metadata, string list, string[] options)
    {
        var caseCount = options.SkipWhile(o => o != "--cases").Skip(1).FirstOrDefault() is { } requested
            ? int.Parse(requested, CultureInfo.InvariantCulture)
            : DefaultCases;
        ArgumentOutOfRangeException.ThrowIfNegativeOrZero(caseCount);

        var runOptions = new RecoveryOptions();
        if (options.SkipWhile(o => o != "--fact-cache-file").Skip(1).FirstOrDefault() is { } cache)
            runOptions = runOptions with { FactCacheFile = Path.GetFullPath(cache) };
        if (options.SkipWhile(o => o != "--symbols").Skip(1).FirstOrDefault() is { } symbols)
            runOptions = runOptions with { SymbolsFile = Path.GetFullPath(symbols) };
        TimeSpan? timeLimit = options.SkipWhile(o => o != "--time-limit").Skip(1).FirstOrDefault() is { } seconds
            ? TimeSpan.FromSeconds(double.Parse(seconds, CultureInfo.InvariantCulture))
            : TimeSpan.FromSeconds(60);
        var plansPath = options.SkipWhile(o => o != "--plans").Skip(1).FirstOrDefault();
        var outputPath = options.SkipWhile(o => o != "--output").Skip(1).FirstOrDefault();

        var bundle = FactsBuilder.Build(binary, metadata, options: runOptions);
        var facts = bundle.Facts;
        var types = new ManagedTypes(facts.Model, facts.Layouts);
        var index = new WorldIndex(facts, types);

        RecoveryTarget[] targets;
        try
        {
            using var reader = File.OpenText(list);
            targets = RecoveryTarget.ResolveRows(facts.Model, reader, selectDefinition: false, allowAnnotations: true)
                .Select(row => row.Target)
                .ToArray();
        }
        catch (InvalidDataException e)
        {
            Console.Error.WriteLine(e.Message);
            return 2;
        }

        Dictionary<(string Assembly, string Method), List<TracePlanRow>>? plansByMethod = null;
        if (plansPath is not null)
            plansByMethod = LoadPlans(plansPath);

        var typesByFullName = facts.Model.Types
            .Where(t => t.GenericParameters.Count == 0)
            .GroupBy(t => t.FullName, StringComparer.Ordinal)
            .ToDictionary(g => g.Key, g => new DefinitionRef(g.First(), []), StringComparer.Ordinal);

        var methodsByKey = BuildMethodLookup(facts);
        var targetCatalog = new Dictionary<ulong, string[]>();

        void RecordTarget(ulong target)
        {
            if (targetCatalog.ContainsKey(target)) return;
            targetCatalog[target] = index.MethodsAt(target)
                .Select(FormatMethodKey)
                .Distinct(StringComparer.Ordinal)
                .Order(StringComparer.Ordinal)
                .ToArray();
        }

        using var machine = new NativeMachine(facts);
        using var writer = outputPath is null ? Console.Out : new StreamWriter(outputPath) { AutoFlush = true };

        var totalRuns = 0;
        var okRuns = 0;
        var unsupportedRuns = 0;
        var errorRuns = 0;
        var emptyHints = new Hints([], []);

        foreach (var target in targets)
        {
            var tested = target.Instance;
            var entry = target.Entry;
            var asm = tested.Method.Owner.Assembly;
            var methodName = tested.ToString();
            var methodKey = FormatMethodKey(tested);
            var defToken = $"0x{tested.Method.Token:x8}";

            List<(int Seed, int? CallEvent, string? ExceptionType, string[] CalleeHints)> schedule;
            if (plansByMethod is not null)
            {
                if (!plansByMethod.TryGetValue((asm, methodKey), out var rows) && !plansByMethod.TryGetValue((asm, methodName), out rows))
                    continue;
                if (rows.Count == 0) continue;
                schedule = rows.Select(r => (r.Seed, r.CallEvent, r.ExceptionType, r.CalleeHints)).ToList();
            }
            else
            {
                schedule = Enumerable.Range(0, caseCount).Select(s => (s, (int?)null, (string?)null, Array.Empty<string>())).ToList();
            }

            NativeAbiSignature? signature = null;
            string? sigError = null;
            try { signature = index.StructAbi.Signature(tested); }
            catch (Unsupported e) { sigError = e.Message; }

            var deadline = timeLimit is { } limit ? DateTime.UtcNow + limit : (DateTime?)null;
            var initializedOwner = ClassInitialization.OwnerInitializedOnEntry(tested.Method) ? tested.DeclaringType : null;

            foreach (var (seed, planCallEvent, planExName, calleeHints) in schedule)
            {
                totalRuns++;
                if (sigError is not null)
                {
                    unsupportedRuns++;
                    WriteRecord(writer, entry, asm, methodName, methodKey, defToken, seed, planCallEvent, planExName,
                        "unsupported", sigError, null, false, (0, 0, 0), [], [], []);
                    continue;
                }

                ThrowPlan? throwPlan = null;
                if (planCallEvent is { } ce && !string.IsNullOrEmpty(planExName))
                {
                    if (!typesByFullName.TryGetValue(planExName, out var exType))
                    {
                        unsupportedRuns++;
                        WriteRecord(writer, entry, asm, methodName, methodKey, defToken, seed, planCallEvent, planExName,
                            "unsupported", $"元数据中缺少异常类型 {planExName}", null, false, (0, 0, 0), [], [], []);
                        continue;
                    }
                    throwPlan = new ThrowPlan(ce, exType);
                }

                var hintRefs = ResolveCalleeHints(calleeHints, methodsByKey);
                var world = new World(index, seed, emptyHints, initializedOwner)
                {
                    ThrowPlan = throwPlan,
                    Deadline = deadline,
                };
                var observedCalls = new List<ObservedCall>();
                machine.OnCallObserved = (callIndex, callTarget, isProtected) =>
                {
                    RecordTarget(callTarget);
                    observedCalls.Add(new ObservedCall(callIndex, callTarget, isProtected));
                };

                try
                {
                    var (bits, inputSummaries) = BuildNativeArguments(world, tested, signature!);
                    var side = machine.Run(world, tested, signature!, bits, hintRefs, entry);
                    var events = FormatEvents(world, side, RecordTarget);
                    var stats = machine.UnwindStats;
                    okRuns++;
                    WriteRecord(writer, entry, asm, methodName, methodKey, defToken, seed, planCallEvent, planExName,
                        "ok", null, side.Result, side.PlannedThrowReached, stats, inputSummaries, observedCalls, events);
                }
                catch (Unsupported e)
                {
                    unsupportedRuns++;
                    WriteRecord(writer, entry, asm, methodName, methodKey, defToken, seed, planCallEvent, planExName,
                        "unsupported", e.Message, null, false, machine.UnwindStats, [], observedCalls, []);
                }
                catch (Exception e) when (e is not OutOfMemoryException)
                {
                    errorRuns++;
                    WriteRecord(writer, entry, asm, methodName, methodKey, defToken, seed, planCallEvent, planExName,
                        "error", $"{e.GetType().Name}: {e.Message}", null, false, machine.UnwindStats, [], observedCalls, []);
                }
                finally
                {
                    machine.OnCallObserved = null;
                }
            }
        }

        writer.WriteLine(JsonSerializer.Serialize(new
        {
            record = "targets",
            targets = targetCatalog.OrderBy(kv => kv.Key).ToDictionary(kv => $"0x{kv.Key:x}", kv => kv.Value),
        }));
        Console.Error.WriteLine($"native-trace: targets={targets.Length}, runs={totalRuns}, ok={okRuns}, unsupported={unsupportedRuns}, error={errorRuns}");
        return errorRuns > 0 ? 1 : 0;
    }

    private static Dictionary<(string Assembly, string Method), List<TracePlanRow>> LoadPlans(string path)
    {
        var map = new Dictionary<(string Assembly, string Method), List<TracePlanRow>>();
        foreach (var raw in File.ReadLines(path))
        {
            var line = raw.Trim();
            if (line.Length == 0 || line.StartsWith('#')) continue;
            var cols = line.Split('\t');
            if (cols.Length < 5) throw new InvalidDataException($"无效的计划行（需要 5 列）：{line}");
            var asm = cols[0];
            var method = cols[1];
            var seed = int.Parse(cols[2], CultureInfo.InvariantCulture);
            var callEvent = cols[3] == "-" ? (int?)null : int.Parse(cols[3], CultureInfo.InvariantCulture);
            var exType = cols[4] == "-" ? null : cols[4];
            var calleeHints = cols.Length >= 6 && cols[5] != "-" && cols[5].Length > 0
                ? cols[5].Split(';', StringSplitOptions.None)
                : [];
            var row = new TracePlanRow(asm, method, seed, callEvent, exType, calleeHints);
            if (!map.TryGetValue((asm, method), out var list))
                map[(asm, method)] = list = [];
            list.Add(row);
        }
        return map;
    }

    internal static string FormatMethodKey(MethodRef method)
    {
        var ps = string.Join(",", method.Method.Parameters.Select(p => p.Type.Substitute(method.TypeArguments, method.MethodArguments)));
        return $"{method.Method.Owner.Assembly}::{method}({ps})";
    }

    private static Dictionary<string, MethodRef> BuildMethodLookup(ProgramFacts facts)
    {
        var map = new Dictionary<string, MethodRef>(StringComparer.Ordinal);
        void Add(MethodRef m) => map.TryAdd(FormatMethodKey(m), m);
        foreach (var m in facts.Model.Methods)
            if (m.Address != 0 || m.Owner.GenericParameters.Count == 0 && m.GenericParameters.Count == 0)
                Add(new MethodRef(m, [], []));
        foreach (var entry in facts.Registrations.Entries)
            if (entry.Method is { } m)
                Add(m);
        return map;
    }

    private static IReadOnlyList<MethodRef> ResolveCalleeHints(string[] hints, Dictionary<string, MethodRef> lookup)
    {
        if (hints.Length == 0) return [];
        var list = new List<MethodRef>(hints.Length);
        foreach (var h in hints)
        {
            if (lookup.TryGetValue(h, out var m)) list.Add(m);
            else break;
        }
        return list;
    }

    private static (List<byte[]> Bits, List<object> Summaries) BuildNativeArguments(World world, MethodRef method, NativeAbiSignature signature)
    {
        var bits = new List<byte[]>();
        var summaries = new List<object>();
        var argTypes = StructAbi.ArgumentTypes(method);
        for (var position = 0; position < argTypes.Length; position++)
        {
            var type = argTypes[position];
            byte[] bytes;
            if (position == 0 && signature.This is not null)
            {
                var value = type is ByRefRef b ? world.ValueStorage(b.Element, "this") : world.Object(type, "this", 0);
                if (value == 0 && type is DefinitionRef { Definition: { IsInterface: false, IsValueType: false } } declared)
                    value = world.Instance(declared, "this", 0);
                if (value == 0) throw new Unsupported($"没有可作为 this 的 {type} 对象");
                bytes = StructAbi.Bytes(value, 8);
            }
            else
            {
                bytes = world.ValueBytes(type, $"arg{position}");
            }
            bits.Add(bytes);
            var summary = bytes.Length <= 8
                ? DescribeInitialValue(world, type, StructAbi.Bits(bytes))
                : $"bytes[{bytes.Length}]:{Convert.ToHexString(bytes)}";
            summaries.Add(new { position, type = type.ToString(), value = summary });
        }
        return (bits, summaries);
    }

    private static string DescribeInitialValue(World world, TypeRef declared, ulong bits)
    {
        if (ManagedTypes.IsReferenceType(declared))
        {
            if (bits == 0) return "null";
            if (bits >= World.RuntimeBase && bits < World.RuntimeBase + World.RuntimeSize)
            {
                var off = (int)(bits - World.RuntimeBase);
                if (off >= 0 && off + 8 <= world.RuntimeBytes.Length)
                {
                    var klass = System.Buffers.Binary.BinaryPrimitives.ReadUInt64LittleEndian(world.RuntimeBytes.Slice(off, 8));
                    if (world.TypeOfKlass(klass) is { } rt) return $"obj:{rt}";
                }
            }
            return $"ref:0x{bits:x}";
        }
        if (declared is ByRefRef or PointerRef)
            return bits == 0 ? "null" : "ptr";
        return $"0x{bits:x}";
    }

    private static List<object> FormatEvents(World world, NativeSide side, Action<ulong> recordTarget)
    {
        var list = new List<object>(side.Events.Count);
        var ptrIds = new Dictionary<ulong, int>();

        string ClassifyVal(ulong value)
        {
            if (value == 0) return "0x0";
            if (world.TypeOfKlass(value) is { } klassType) return $"klass:{klassType}";
            if (world.MethodOfInfo(value) is { } mi) return $"methodinfo:{mi}";
            if (Side.InExceptionRegion(value))
            {
                var id = GetId(value);
                return $"ex:{TryTypeOf(side, value)}#{id}";
            }
            if (value - World.HeapBase < World.HeapSize)
            {
                var id = GetId(value);
                return $"heap:{TryTypeOf(side, value)}#{id}";
            }
            if (value - World.RuntimeBase < World.RuntimeSize)
            {
                var id = GetId(value);
                var t = TryTypeOf(side, value);
                return t is not null ? $"rt:{t}#{id}" : $"rtptr#{id}";
            }
            if (value - World.StackBase < World.StackSize)
            {
                var id = GetId(value);
                return $"stack#{id}";
            }
            return $"0x{value:x}";
        }

        int GetId(ulong addr)
        {
            if (!ptrIds.TryGetValue(addr, out var id))
                ptrIds[addr] = id = ptrIds.Count;
            return id;
        }

        static string? TryTypeOf(NativeSide side, ulong addr)
        {
            try { return side.TypeOf(addr).ToString(); }
            catch { return null; }
        }

        foreach (var ev in side.Events)
        {
            var text = ev.Text;
            if (text.StartsWith("call 0x", StringComparison.Ordinal))
            {
                var open = text.IndexOf('(');
                var close = text.LastIndexOf(')');
                var addrHex = text[7..open];
                var target = ulong.Parse(addrHex, NumberStyles.HexNumber, CultureInfo.InvariantCulture);
                recordTarget(target);
                var argText = text[(open + 1)..close];
                var args = argText.Length == 0
                    ? []
                    : argText.Split(", ", StringSplitOptions.None)
                        .Select(a => a.StartsWith("0x", StringComparison.Ordinal)
                            ? ClassifyVal(ulong.Parse(a[2..], NumberStyles.HexNumber, CultureInfo.InvariantCulture))
                            : a)
                        .ToArray();
                var inst = close + 1 < text.Length ? text[(close + 1)..].Trim() : null;
                list.Add(new { kind = "call", target = $"0x{target:x}", args, instance = inst });
            }
            else if (text.StartsWith("delegate 0x", StringComparison.Ordinal))
            {
                var open = text.IndexOf('(');
                var close = text.LastIndexOf(')');
                var recv = ulong.Parse(text[11..open], NumberStyles.HexNumber, CultureInfo.InvariantCulture);
                var argText = text[(open + 1)..close];
                var args = argText.Length == 0
                    ? []
                    : argText.Split(", ", StringSplitOptions.None)
                        .Select(a => a.StartsWith("0x", StringComparison.Ordinal)
                            ? ClassifyVal(ulong.Parse(a[2..], NumberStyles.HexNumber, CultureInfo.InvariantCulture))
                            : a)
                        .ToArray();
                list.Add(new { kind = "delegate", receiver = ClassifyVal(recv), args });
            }
            else if (text.StartsWith("throw ", StringComparison.Ordinal))
            {
                var at = text.LastIndexOf(" @0x", StringComparison.Ordinal);
                var throwType = at > 6 ? text[6..at] : text[6..];
                string? exRef = null;
                if (at > 0 && ulong.TryParse(text[(at + 4)..], NumberStyles.HexNumber, CultureInfo.InvariantCulture, out var exAddr))
                    exRef = ClassifyVal(exAddr);
                list.Add(new { kind = "throw", throwType, exRef });
            }
            else if (text.StartsWith("return ", StringComparison.Ordinal))
            {
                var body = text[7..];
                var vals = body == "void"
                    ? ["void"]
                    : body.Split(", ", StringSplitOptions.None)
                        .Select(v => v.StartsWith("0x", StringComparison.Ordinal)
                            ? ClassifyVal(ulong.Parse(v[2..], NumberStyles.HexNumber, CultureInfo.InvariantCulture))
                            : v)
                        .ToArray();
                list.Add(new { kind = "return", values = vals });
            }
            else if (text.StartsWith("cctor ", StringComparison.Ordinal))
            {
                list.Add(new { kind = "cctor", type = text[6..] });
            }
            else if (text.StartsWith("new ", StringComparison.Ordinal))
            {
                list.Add(new { kind = "new", detail = text[4..] });
            }
            else
            {
                list.Add(new { kind = text, raw = text });
            }
        }
        return list;
    }

    private static void WriteRecord(
        TextWriter writer,
        ulong entry,
        string assembly,
        string method,
        string methodKey,
        string token,
        int seed,
        int? planCallEvent,
        string? planExceptionType,
        string status,
        string? detail,
        string? result,
        bool plannedThrowReached,
        (int Unwinds, int Catches, int Cleanups) stats,
        List<object> inputArgs,
        List<ObservedCall> calls,
        List<object> events)
    {
        var row = new
        {
            record = "trace",
            address = $"0x{entry:x}",
            assembly,
            method,
            methodKey,
            token,
            seed,
            planCallEvent,
            planExceptionType,
            status,
            detail,
            result,
            plannedThrowReached,
            unwinds = stats.Unwinds,
            catches = stats.Catches,
            cleanups = stats.Cleanups,
            inputArgs,
            calls = calls.Select(c => new
            {
                index = c.Index,
                target = $"0x{c.Target:x}",
                @protected = c.Protected,
            }).ToArray(),
            events,
        };
        writer.WriteLine(JsonSerializer.Serialize(row));
    }
}
