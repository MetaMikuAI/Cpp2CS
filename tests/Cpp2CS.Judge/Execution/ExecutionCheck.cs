using System.Globalization;
using Cpp2CS.Facts;
using Cpp2CS.Input;
using Mono.Cecil;
using Mono.Cecil.Cil;

namespace Cpp2CS.Judge.Execution;

/// <summary>
/// 执行对照（方法级差分）：从产物目录读取已发布的方法体，按若干种子合成输入与环境，在同一份合成内存上分别解释 CIL、
/// 在 Unicorn 中执行原机器码，比较事件序列（分配、调用及实参、抛出、返回值）与事件发生时两侧写过的内存。
/// verified：全部请求用例一致；partial：没有不一致，但有用例不支持，或者靠核对机器码的身份才一致又没有证明；mismatch：任一用例不一致。
/// 没有可比较用例或方法未写出均为验证不完整；对照器内部异常直接暴露。
/// </summary>
internal static partial class ExecutionCheck
{
    private const int Cases = 32;
    private const int DefaultMaxExtraCases = 96;
    private const double DefaultHangSeconds = 1800;
    /// <summary>一组输入里最多核对出多少个没有身份的函数。</summary>
    private const int MaxIdentified = 32;

    internal sealed record ExecutionSummary(
        int Tested,
        int Written,
        int Verified,
        int Partial,
        int Mismatch,
        int NotCheckable,
        int NotWritten,
        int CheckerFailed,
        string? FirstFailure,
        int ExitCode);

    private sealed record JudgeCase(ulong Address, string Name, MethodRef? Instance, MethodDefinition? Definition, string? NotWrittenDetail,
        string? Assembly, uint? Token, bool Other = false);

    private sealed record OutputRow(ulong Address, string Name, string Text, ExecutionVerdict Verdict, string Detail, int Order);

    public static int Run(string binary, string metadata, string productDirectory, string? manifest, string[] options) =>
        RunSummary(binary, metadata, productDirectory, manifest, options, quiet: false).ExitCode;

    internal static ExecutionSummary RunSummary(string binary, string metadata, string productDirectory, string? manifest, string[] options,
        bool quiet = false)
    {
        var caseCount = Option(options, "--cases") is { } requested ? int.Parse(requested, CultureInfo.InvariantCulture) : Cases;
        ArgumentOutOfRangeException.ThrowIfNegativeOrZero(caseCount);
        var maxExtraCases = Option(options, "--extra-cases") is { } extraRequested
            ? int.Parse(extraRequested, CultureInfo.InvariantCulture) : DefaultMaxExtraCases;
        ArgumentOutOfRangeException.ThrowIfNegative(maxExtraCases);
        var jobs = Option(options, "--jobs") is { } jobRequested ? int.Parse(jobRequested, CultureInfo.InvariantCulture) : 1;
        ArgumentOutOfRangeException.ThrowIfNegativeOrZero(jobs);
        var runOptions = new RecoveryOptions();
        if (Option(options, "--fact-cache-file") is { } cache)
            runOptions = runOptions with { FactCacheFile = Path.GetFullPath(cache) };
        if (Option(options, "--symbols") is { } symbols)
            runOptions = runOptions with { SymbolsFile = Path.GetFullPath(symbols) };
        if (Option(options, "--unity-version") is { } version)
            runOptions = runOptions with { UnityVersion = UnityVersion.Parse(version) };
        var verbose = options.Contains("--verbose");
        var methodSteps = Option(options, "--method-steps") is { } steps ? long.Parse(steps, CultureInfo.InvariantCulture) : ExecutionBudget.MethodSteps;
        ArgumentOutOfRangeException.ThrowIfNegativeOrZero(methodSteps);
        var caseSteps = Option(options, "--case-steps") is { } perCase ? long.Parse(perCase, CultureInfo.InvariantCulture) : ExecutionBudget.CaseSteps;
        ArgumentOutOfRangeException.ThrowIfNegativeOrZero(caseSteps);
        // 只防卡死：到了就中止整次运行，不影响任何一个方法的结论。
        var hang = TimeSpan.FromSeconds(Option(options, "--hang-limit") is { } seconds ? double.Parse(seconds, CultureInfo.InvariantCulture) : DefaultHangSeconds);
        if (options.Contains("--time-limit") && !quiet) Console.Error.WriteLine("--time-limit 不再使用：对照按执行步数限额，结论与机器快慢无关");
        var output = Option(options, "--output");
        // 中止的运行不留结果，先前的结果也不能被当成这一次的。
        if (output is not null) File.Delete(output);

        var facts = FactsBuilder.Build(binary, metadata, options: runOptions, derived: null);
        var types = new ManagedTypes(facts.Model, facts.Layouts);
        var initializedTypes = ClassConstructorCensus.InitializedTypes(facts, types);
        using var product = ProductReader.Load(productDirectory, facts.Model, types);
        List<JudgeCase> cases;
        try
        {
            cases = ReadCases(facts, product, manifest, caseCount);
            if (Option(options, "--instances") is { } limit) cases = OtherInstances(facts, types, cases, int.Parse(limit, CultureInfo.InvariantCulture));
        }
        catch (InvalidDataException e)
        {
            if (!quiet) Console.Error.WriteLine(e.Message);
            return new ExecutionSummary(0, 0, 0, 0, 0, 0, 0, 0, e.Message, 2);
        }

        var results = new OutputRow[cases.Count];
        var chunkCount = Math.Min(jobs, Math.Max(1, cases.Count));
        var hung = -1;
        Parallel.For(0, chunkCount, new ParallelOptions { MaxDegreeOfParallelism = jobs }, worker =>
        {
            var cecil = new CecilModel(product);
            var index = new WorldIndex(facts, types, initializedTypes);
            using var machine = new NativeMachine(facts);
            var interpreter = new CilInterpreter(cecil, index);
            interpreter.SetNoReturn(machine.NoReturn);
            interpreter.SetConstructorCode(machine);
            for (var i = worker; i < cases.Count && Volatile.Read(ref hung) < 0; i += chunkCount)
            {
                interpreter.ResetCalls();
                var item = cases[i];
                interpreter.OtherInstance = item.Other;
                Outcome outcome;
                if (item.Definition is null || item.Instance is null)
                    outcome = new Outcome(ExecutionVerdict.NotWritten, 0, caseCount, 0, $"；{item.NotWrittenDetail ?? "没有方法体"}");
                else
                {
                    try { outcome = Guarded(item.Instance, item.Definition, cecil, interpreter, machine, index, verbose, caseCount, maxExtraCases, item.Address, new(methodSteps, caseSteps, hang)); }
                    catch (HangException) { Volatile.Write(ref hung, i); return; }
                }
                var text = $"0x{item.Address:x}\t{item.Name}\t{outcome.Verdict.Label()}\t{outcome.Matches}/{outcome.TotalCases}\t{outcome.Coverage:F2}\t{outcome.Detail.TrimStart('；')}\t{interpreter.EnteredCount}\t{outcome.ExtraCases}\t{outcome.CoveredBy}\t{outcome.BaseSummary}\t{outcome.OutsideFrozenRuntimeFunctions}\t{outcome.Steps}";
                results[i] = new OutputRow(item.Address, item.Name, text, outcome.Verdict, outcome.Detail, i);
            }
        });

        if (hung >= 0)
        {
            var problem = $"0x{cases[hung].Address:x} {cases[hung].Name} 的对照超过 {hang.TotalSeconds:F0} 秒的防卡死时限，整次运行作废，没有写出结果";
            if (!quiet) Console.Error.WriteLine(problem);
            return new ExecutionSummary(cases.Count, 0, 0, 0, 0, 0, 0, 0, problem, 4);
        }

        var ordered = results.OrderBy(r => r.Address).ThenBy(r => r.Name, StringComparer.Ordinal).ThenBy(r => r.Order).ToArray();
        using (var table = output is null ? null : new StreamWriter(output) { AutoFlush = true })
            foreach (var row in ordered)
            {
                var item = cases[row.Order];
                var token = item.Token is { } value ? $"0x{value:x8}" : "";
                table?.WriteLine($"{row.Text}\t{item.Assembly}\t{token}");
            }
        var verdicts = new Dictionary<ExecutionVerdict, int>();
        string? firstFailure = null;
        foreach (var row in ordered)
        {
            verdicts[row.Verdict] = verdicts.GetValueOrDefault(row.Verdict) + 1;
            if (row.Verdict != ExecutionVerdict.Verified)
            {
                firstFailure ??= $"{row.Verdict.Label()} 0x{row.Address:x} {row.Name}{row.Detail}";
                if (!quiet) Console.WriteLine($"  {row.Verdict.Label()} 0x{row.Address:x} {row.Name}{row.Detail}");
            }
        }
        var writtenCount = cases.Count(c => c.Definition is not null && c.Instance is not null);
        if (!quiet)
        {
            Console.WriteLine($"执行对照：写出 {writtenCount}/{cases.Count}，"
                + string.Join("，", verdicts.OrderBy(p => p.Key).Select(p => $"{p.Key.Label()} {p.Value}")));
        }
        return new ExecutionSummary(
            cases.Count,
            writtenCount,
            verdicts.GetValueOrDefault(ExecutionVerdict.Verified),
            verdicts.GetValueOrDefault(ExecutionVerdict.Partial),
            verdicts.GetValueOrDefault(ExecutionVerdict.Mismatch),
            verdicts.GetValueOrDefault(ExecutionVerdict.NotCheckable),
            verdicts.GetValueOrDefault(ExecutionVerdict.NotWritten),
            verdicts.GetValueOrDefault(ExecutionVerdict.CheckerFailed),
            firstFailure,
            ExecutionVerdicts.ExitCode(results.Select(r => r.Verdict)));
    }

    private static List<JudgeCase> ReadCases(ProgramFacts facts, ProductReader product, string? manifest, int caseCount)
    {
        var cases = new List<JudgeCase>();
        if (manifest is null)
        {
            foreach (var row in product.Emitted)
            {
                if (ResolveCase(facts, product, row, out var resolved, out var detail)) cases.Add(resolved!);
                else cases.Add(new JudgeCase(row.Address, row.Method, null, null, detail, row.Assembly, row.Token));
            }
            return cases;
        }
        if (!File.Exists(manifest)) throw new InvalidDataException($"找不到清单 {manifest}");
        var number = 0;
        foreach (var raw in File.ReadLines(manifest))
        {
            number++;
            var line = raw.TrimEnd('\r');
            if (line.Length == 0 || line.StartsWith('#')) continue;
            var fields = line.Split('\t');
            if (fields.Length < 2 || fields[1].Length == 0)
                throw new InvalidDataException($"方法清单第 {number} 行需要入口和方法名：{line}");
            var addressText = fields[0].StartsWith("0x", StringComparison.OrdinalIgnoreCase) ? fields[0][2..] : fields[0];
            if (!ulong.TryParse(addressText, NumberStyles.AllowHexSpecifier, CultureInfo.InvariantCulture, out var address))
                throw new InvalidDataException($"方法清单第 {number} 行的十六进制入口无效：{fields[0]}");
            var name = fields[1];
            string? assembly = null;
            uint? token = null;
            if (fields.Length == 4)
            {
                var tokenText = fields[3].StartsWith("0x", StringComparison.OrdinalIgnoreCase) ? fields[3][2..] : fields[3];
                if (fields[2].Length == 0 || !uint.TryParse(tokenText, NumberStyles.AllowHexSpecifier, CultureInfo.InvariantCulture, out var parsedToken))
                    throw new InvalidDataException($"方法清单第 {number} 行需要程序集和有效的 MethodDef 令牌：{line}");
                assembly = fields[2];
                token = parsedToken;
            }
            var matches = product.Emitted.Where(r => r.Address == address && r.Method == name
                && (assembly is null || Path.GetFileName(r.Assembly) == Path.GetFileName(assembly))
                && (token is null || r.Token == token)).ToArray();
            if (matches.Length > 1 && token is not null)
                matches = matches.Where(r => r.Token == token).ToArray();
            if (matches.Length == 1)
            {
                if (ResolveCase(facts, product, matches[0], out var resolved, out var detail)) cases.Add(resolved!);
                else cases.Add(new JudgeCase(address, name, null, null, detail, matches[0].Assembly, matches[0].Token));
            }
            else if (matches.Length > 1)
                throw new InvalidDataException($"0x{address:x} 处的 {name} 对应多个产物条目");
            else
                cases.Add(new JudgeCase(address, name, null, null, "没有方法体", assembly, token));
        }
        return cases;
    }

    /// <summary>
    /// 清单里的泛型定义换成它登记的别的实例：同一份写出的方法体代入那些实参，与各自的机器码对照。写出时用的那个入口不重复。
    /// 每个定义最多 limit 个入口；实参按种类（引用、标量的大小、结构体是否含引用）轮流取，先看到每一种，再看同种的第二个。
    /// </summary>
    private static List<JudgeCase> OtherInstances(ProgramFacts facts, ManagedTypes types, List<JudgeCase> cases, int limit)
    {
        var registered = facts.Registrations.Entries.Where(e => e.Kind == EntryKind.GenericMethod && e.Address != 0 && e.Method is { } m
                && !m.TypeArguments.Concat(m.MethodArguments).Any(FieldLayouts.IsFullyShared))
            .Select(e => new NativeMethodEntry(e.Method!, e.Address)).Distinct().ToLookup(e => e.Instance.Method);
        var others = new List<JudgeCase>();
        foreach (var item in cases)
        {
            if (item.Definition is null || item.Instance is not { } written) continue;
            foreach (var entry in InstanceKinds.Representatives(registered[written.Method].Where(e => e.Address != item.Address), types, limit)) others.Add(item with { Address = entry.Address, Name = entry.Instance.ToString(), Instance = entry.Instance, Other = true });
        }
        return others;
    }

    private static MethodDef? FindDefinition(ProgramFacts facts, ProductReader product, ProductReader.EmittedRow row)
    {
        var body = product.FindMethod(row.Assembly, row.Token);
        return body is not null && product.Methods.TryGetValue(body, out var definition) ? definition : null;
    }

    private static bool ResolveCase(ProgramFacts facts, ProductReader product, ProductReader.EmittedRow row,
        out JudgeCase? resolved, out string? detail)
    {
        resolved = null;
        detail = null;
        var body = product.FindMethod(row.Assembly, row.Token);
        var definition = FindDefinition(facts, product, row);
        if (body is null || definition is null)
        {
            detail = "产物程序集里没有对应方法";
            return false;
        }
        if (!product.IsPublished(body))
        {
            detail = "没有方法体";
            return false;
        }
        resolved = new JudgeCase(row.Address, row.Method, ResolveInstance(facts, definition, row.Address, row.Method), body, null, row.Assembly, row.Token);
        return true;
    }

    private static MethodRef ResolveInstance(ProgramFacts facts, MethodDef definition, ulong entry, string name)
    {
        var owners = new List<CodeOwner>();
        if (facts.Model.Code.TryGetValue(entry, out var list)) owners.AddRange(list);
        foreach (var item in facts.EntriesAt(entry))
            if (item.Method is not null && item.Kind is EntryKind.Method or EntryKind.GenericMethod or EntryKind.AdjustorThunk or EntryKind.GenericAdjustorThunk)
                owners.Add(new CodeOwner(item.Method, item.Kind is EntryKind.GenericMethod or EntryKind.GenericAdjustorThunk));
        var candidates = owners.Where(o => o.Method.Method == definition).Select(o => o.Method).DistinctBy(NativeBindings.Key).ToArray();
        if (candidates.Length == 0)
            return definition.Address == entry || definition.Address == 0
                ? new MethodRef(definition, [], [])
                : throw new InvalidDataException($"0x{entry:x} 处没有方法 {name} 的定义 {definition}");
        if (candidates.Length == 1) return candidates[0];
        var exact = candidates.Where(m => m.ToString() == name).ToArray();
        if (exact.Length == 1) return exact[0];
        return candidates
            .OrderBy(m => m.TypeArguments.Concat(m.MethodArguments).Any(a => !ManagedTypes.IsReferenceType(a) || FieldLayouts.IsFullyShared(a)))
            .ThenBy(m => NativeBindings.Key(m), StringComparer.Ordinal)
            .First();
    }

    private static string? Option(string[] options, string name) =>
        options.SkipWhile(o => o != name).Skip(1).FirstOrDefault();

    /// <summary>Reason：不可检查时的主要原因（用例最多的一类，去掉具体类型与方法名以便汇总）。</summary>
    internal sealed record Outcome(
        ExecutionVerdict Verdict,
        int Matches,
        int TotalCases,
        double Coverage,
        string Detail,
        string Reason = "",
        int ThrowCases = 0,
        int ExtraCases = 0,
        string CoveredBy = "-",
        string BaseSummary = "-")
    {
        public int OutsideFrozenRuntimeFunctions { get; init; }
        /// <summary>用掉的执行步数。</summary>
        public long Steps { get; init; }
    }

    /// <summary>对照器自身出错时这个方法没有结论，记为 checker-failed 并继续；一个方法不能让整轮对照中断。</summary>
    private static Outcome Guarded(MethodRef tested, MethodDefinition definition, CecilModel cecil, CilInterpreter interpreter, NativeMachine machine, WorldIndex index, bool verbose, int caseCount = Cases, int maxExtraCases = DefaultMaxExtraCases, ulong? nativeEntry = null, ExecutionBudget? budget = null)
    {
        try { return Check(tested, definition, cecil, interpreter, machine, index, verbose, caseCount, maxExtraCases, nativeEntry, budget); }
        catch (Exception e) when (e is not (OutOfMemoryException or HangException))
        {
            return new Outcome(ExecutionVerdict.CheckerFailed, 0, caseCount, 0, $"；{e.GetType().Name}：{e.Message}（{e.StackTrace?.Split('\n').FirstOrDefault()?.Trim()}）");
        }
    }

    internal static Outcome Check(MethodRef tested, MethodDefinition definition, CecilModel cecil, CilInterpreter interpreter, NativeMachine machine, WorldIndex index, bool verbose, int caseCount = Cases, int maxExtraCases = DefaultMaxExtraCases, ulong? nativeEntry = null, ExecutionBudget? budget = null,
        int maxIdentified = MaxIdentified)
    {
        budget ??= new();
        cecil.Context = tested;
        index.BeginMethod();
        machine.OutsideFrozenRuntimeFunctions.Clear();
        var entry = nativeEntry ?? tested.Method.Address;
        if (index.Facts.Code.At(entry) is not { } function)
            return new Outcome(ExecutionVerdict.NotCheckable, 0, caseCount, 0, $"；入口 0x{entry:x} 缺少函数区间", "入口缺少函数区间");
        // 原生侧只拦截调用，块内的栅栏指令无法逐条记录。
        if (machine.HasInlineFence(entry))
            return new Outcome(ExecutionVerdict.NotCheckable, 0, caseCount, 0, "；原生函数体含内联栅栏指令，无法记录栅栏事件", "原生函数体含内联栅栏指令");
        NativeAbiSignature signature;
        try { signature = index.StructAbi.Signature(tested); }
        catch (Unsupported e) { return new Outcome(ExecutionVerdict.NotCheckable, 0, caseCount, 0, $"；{e.Message}", e.Message); }
        index.StructAbi.Examine(function.Start);
        var executed = definition;
        // 世界按被解释方法体的提示生成，和 CIL 的对照用同一批输入。
        var hints = HintsOf(executed, cecil);
        NativeMethodAnalysis? nativeAnalysis = null;
        Outcome? outcome;
        // 把没有登记的函数当成了哪个方法；reliedCases 是靠这样核对才一致的输入有几组。
        var identities = new Dictionary<ulong, MethodRef>();
        var relied = new HashSet<(ulong Address, MethodRef Method)>();
        var reliedCases = 0;
        // 两侧给被调方不读的 ref 实参的东西不同，除此之外一致的输入有几组。
        var unreadCases = 0;
        // 原生走进了哪些登记的方法才一致，这样的输入有几组。
        var stepped = new SortedSet<ulong>();
        var steppedCases = 0;
        do { outcome = Pass(); } while (outcome is null);
        outcome = outcome with { OutsideFrozenRuntimeFunctions = machine.OutsideFrozenRuntimeFunctions.Count, Steps = budget.Used };
        if (unreadCases > 0)
            outcome = outcome with
            {
                Verdict = outcome.Verdict == ExecutionVerdict.Verified ? ExecutionVerdict.Partial : outcome.Verdict,
                Reason = outcome.Verdict == ExecutionVerdict.Verified ? "被调方不读的 ref 实参两侧不同" : outcome.Reason,
                Detail = $"{outcome.Detail}；{unreadCases} 组里被调方不读的 ref 实参两侧不同，没有比较它",
            };
        if (steppedCases > 0)
            outcome = outcome with { Detail = $"{outcome.Detail}；原生走进登记的方法才一致 {steppedCases} 组（{string.Join("，", stepped.Select(e => $"0x{e:x} {index.MethodsAt(e)[0]}"))}）" };
        return reliedCases == 0 ? outcome : Relied(outcome);

        // 一组输入上走法相同不能说明是同一个方法：要另外证明两份机器码是同一个，才能算全部一致，否则最高是部分一致。
        Outcome Relied(Outcome found)
        {
            var missing = found.Verdict != ExecutionVerdict.Verified ? []
                : relied.OrderBy(r => r.Address).Select(r => (r.Address, r.Method, Reason: machine.Identity(index).Missing(r.Address, r.Method))).Where(r => r.Reason is not null).ToArray();
            var named = string.Join("，", relied.OrderBy(r => r.Address).ThenBy(r => r.Method.ToString(), StringComparer.Ordinal).Select(r => $"0x{r.Address:x} 当成 {r.Method}"));
            return found with
            {
                Verdict = missing.Length > 0 ? ExecutionVerdict.Partial : found.Verdict,
                Reason = missing.Length > 0 ? "没有登记的函数没有证明是同一个方法" : found.Reason,
                Detail = $"{found.Detail}；靠核对机器码才一致 {reliedCases} 组（{named}{(missing.Length == 0 ? "" : $"；没有证明是同一个方法：{string.Join("，", missing.Select(m => $"0x{m.Address:x} {m.Reason}"))}")}）",
            };
        }

        // 同一组输入先解释 CIL，再执行原生码，然后比较。CIL 用尽步数时原生照跑，已经记下的事件照样比较：
        // 半途的执行也可能已经走错了。只有还看不出差别时才不下结论，这一次执行也不算覆盖。
        (CilSide Cil, NativeSide Native, string? Difference, int EventIndex, bool Relied) Both(World world, IReadOnlyList<byte[]> bits, IReadOnlyList<StackValue> values)
        {
            var cil = interpreter.Run(world, executed, tested, values);
            budget.Spend(world.SynthesisSteps);
            if (cil.Exhausted && budget.MethodExhausted) throw new Unsupported(budget.Reason);
            var before = machine.Covered.ToArray();
            IReadOnlyList<ExpectedCall> callees = cil.Callees;
            NativeSide native;
            try { native = machine.Run(world, tested, signature, bits, callees, entry, computed: cil.Computed); }
            // 走进去以后跑不完，什么也没有说明：不走进去，原来的分歧照样算。
            catch (Unsupported e) when (machine.SteppedInto && e.Message != NativeMachine.StepLimitReason && !budget.MethodExhausted)
            {
                machine.Covered.Clear();
                machine.Covered.UnionWith(before);
                callees = cil.Callees.Select(c => c with { Within = null }).ToArray();
                native = machine.Run(world, tested, signature, bits, callees, entry, computed: cil.Computed);
            }
            var difference = Trace.Compare(world, native, cil, out var eventIndex);
            var reliedOn = difference is null ? 0 : Identify(world, bits, cil, callees, before, ref native, ref difference, ref eventIndex);
            if (cil.Exhausted && Trace.StoppedBefore(cil, difference, eventIndex))
            {
                machine.Covered.Clear();
                machine.Covered.UnionWith(before);
                throw new Unsupported(ExecutionBudget.DivergingReason);
            }
            if (difference is not null) eventIndex = Diverged(cil, native, eventIndex);
            // 两侧调用的是同一个方法，进入它的方法体也无从对照。
            if (difference is not null && Trace.OnlyLocalAddresses(native, cil, eventIndex))
            {
                machine.Covered.Clear();
                machine.Covered.UnionWith(before);
                throw new Unsupported("两侧只差存进整数或指针的局部变量地址");
            }
            return (cil, native, difference, eventIndex, reliedOn > 0);
        }

        // 折叠在一起的两个方法，调用事件的地址相同，方法不同时返回的值也可能不同：看出差别的地方在后面，分歧从那次调用就开始了，要进入的也是它。
        static int Diverged(CilSide cil, NativeSide native, int eventIndex) =>
            cil.CallSites.Where(c => (eventIndex < 0 || c.Key < eventIndex) && native.Called.TryGetValue(c.Key, out var called) && called.Method != c.Value.Callee.Method)
                .Select(c => (int?)c.Key).Min() ?? eventIndex;

        // 原生走进了没有身份的函数，CIL 写成对某个方法的调用，又没有发布的方法体可以进入，两侧的事件对不上，看不出名字写得对不对。
        // 用机器码核对：同一组输入，把这一次换成那个方法登记的机器码再跑一遍，全部事件、内存和返回时的结果都相同，才当成对它的调用重新比较。
        // 核对不出来就维持原来的差别。返回这一组输入靠几次核对。
        int Identify(World world, IReadOnlyList<byte[]> bits, CilSide cil, IReadOnlyList<ExpectedCall> callees, IReadOnlyList<(ulong Address, uint Size)> before, ref NativeSide native, ref string? difference, ref int eventIndex)
        {
            var known = new List<Substitution>();
            NativeSide Run(Substitution next)
            {
                machine.Covered.Clear();
                machine.Covered.UnionWith(before);
                return machine.Run(world, tested, signature, bits, callees, entry, [.. known, next], cil.Computed);
            }
            // 跑不完、对照器分类不了的都不算核对出来。
            NativeSide? Probe(int visit, MethodRef method, SubstitutionKind kind)
            {
                try { return Run(new(visit, method, kind)); }
                catch (Exception e) when (e is Unsupported or InvalidDataException) { return null; }
            }
            var walked = machine.Covered.ToArray();
            while (difference is not null && !budget.MethodExhausted && cil.CallSites.TryGetValue(eventIndex, out var call) && !call.Eligible)
            {
                Substitution? identified = null;
                for (var visit = 0; visit < native.Unidentified.Count && identified is null; visit++)
                {
                    var (address, at) = native.Unidentified[visit];
                    // 这一次走入已经认过：剩下的差别在实参上，不是身份的事。同一个函数在一个方法里也只能是一个方法。
                    if (at != eventIndex || known.Any(k => k.Visit == visit) || identities.TryGetValue(address, out var other) && other.Method != call.Callee.Method) continue;
                    if (Probe(visit, call.Callee, SubstitutionKind.Walk) is { } copy && Probe(visit, call.Callee, SubstitutionKind.Registered) is { } own
                        && copy.Returned == own.Returned && Trace.Compare(world, copy, own, out _) is null) identified = new(visit, call.Callee, SubstitutionKind.Call);
                }
                if (identified is not { } substitution) break;
                if (known.Count >= maxIdentified) throw new Unsupported("一组输入里核对身份的次数超过上限");
                try { native = Run(substitution); }
                // 隐藏实参说明它是另一个方法：没有核对出来，原来的差别照样算。
                catch (Exception e) when (e is AnotherMethod or InvalidDataException) { break; }
                identities.TryAdd(native.Unidentified[substitution.Visit].Address, substitution.Method);
                relied.Add((native.Unidentified[substitution.Visit].Address, substitution.Method));
                known.Add(substitution);
                walked = machine.Covered.ToArray();
                difference = Trace.Compare(world, native, cil, out eventIndex);
            }
            machine.Covered.Clear();
            machine.Covered.UnionWith(walked);
            return known.Count;
        }

        // 一次重跑重建所有用例和覆盖统计，方法的预算不重置。
        Outcome? Pass()
        {
            FieldRef[] statics;
            machine.Covered.Clear();
            identities.Clear();
            relied.Clear();
            stepped.Clear();
            (reliedCases, unreadCases, steppedCases) = (0, 0, 0);
            statics = interpreter.StaticFields(executed, tested).Distinct().ToArray();
            var throwPlan = ThrowPlans(tested, executed, cecil, interpreter, index, budget);
            var throwCases = 0;
            var matches = 0;
            var mismatches = new List<string>();
            var unsupported = new Dictionary<string, int>();
            HashSet<Instruction>? arrayAccesses = Environment.GetEnvironmentVariable("EXECUTION_ARRAY_COVERAGE") == "1" ? [] : null;
            static bool ArrayLoad(Instruction i) => i.OpCode.Code is Code.Ldelem_Any or Code.Ldelem_I1 or Code.Ldelem_U1 or Code.Ldelem_I2 or Code.Ldelem_U2;
            static bool ArrayStore(Instruction i) => i.OpCode.Code is Code.Stelem_Any or Code.Stelem_I1 or Code.Stelem_I2;
            HashSet<Instruction> arrayInstructions = arrayAccesses is null ? [] : definition.Body.Instructions.Where(i => ArrayLoad(i) || ArrayStore(i)).ToHashSet();
            var arrayCases = 0;
            var returns = 0;

            void Accept(NativeSide native, CilSide cil, bool reliedOn)
            {
                matches++;
                if (reliedOn) reliedCases++;
                if (Trace.UnreadDiffers(native, cil)) unreadCases++;
                if (native.Stepped.Count > 0) steppedCases++;
                stepped.UnionWith(native.Stepped);
            }

            for (var seed = 0; seed < caseCount; seed++)
            {
                if (budget.MethodExhausted)
                {
                    unsupported[budget.Reason] = unsupported.GetValueOrDefault(budget.Reason) + caseCount - seed;
                    break;
                }
                var world = new World(index, seed, hints, InitializedOwner(tested)) { ThrowPlan = throwPlan(seed), Budget = budget };
                try
                {
                    foreach (var field in statics) world.PrepareStatic(field);
                    var (bits, values) = Arguments(world, interpreter, tested, signature);
                    var (cil, native, difference, eventIndex, reliedOn) = Both(world, bits, values);
                    if (arrayAccesses is not null)
                    {
                        var completed = cil.ArrayAccesses!.Where(arrayInstructions.Contains).ToArray();
                        arrayAccesses.UnionWith(completed);
                        if (completed.Length > 0) arrayCases++;
                        if (cil.Result?.StartsWith("return ", StringComparison.Ordinal) == true) returns++;
                    }
                    if (native.PlannedThrowReached && cil.PlannedThrowReached) throwCases++;
                    if (Environment.GetEnvironmentVariable("EXECUTION_TRACE") == $"0x{tested.Method.Address:x}")
                        Console.WriteLine($"    种子 {seed}：{string.Join(" | ", cil.Events.Select(e => e.Text))}");
                    if (difference is not null)
                    {
                        if (interpreter.Retry(cil, native, eventIndex, out var exhausted)) return null;
                        if (exhausted) return new Outcome(ExecutionVerdict.NotCheckable, 0, caseCount, 0, "；进入调用的次数或层数超过上限", "进入调用的次数或层数超过上限");
                    }
                    if (difference is not null)
                        mismatches.Add($"种子 {seed}：{difference}");
                    else Accept(native, cil, reliedOn);
                    if (verbose && difference is not null)
                    {
                        Console.WriteLine($"    种子 {seed} 原生：{string.Join(" | ", native.Events.Select(e => e.Text))}");
                        Console.WriteLine($"    种子 {seed} CIL ：{string.Join(" | ", cil.Events.Select(e => e.Text))}");
                    }
                }
                catch (Unsupported e)
                {
                    unsupported[e.Message] = unsupported.GetValueOrDefault(e.Message) + 1;
                }
            }
            if (arrayAccesses is not null)
                Console.WriteLine($"ARRAY_COVERAGE\t0x{tested.Method.Address:x}\t{tested}\t{arrayAccesses.Count(ArrayLoad)}\t{arrayInstructions.Count(ArrayLoad)}\t{arrayAccesses.Count(ArrayStore)}\t{arrayInstructions.Count(ArrayStore)}\t{arrayCases}\t{returns}\t{caseCount}");

            var baseStats = machine.ComputeCoverageStats(function);
            var baseVerdict = ExecutionVerdicts.Classify(caseCount, matches, mismatches.Count);
            var baseSummary = $"{baseVerdict.Label()}:{matches}/{caseCount}:{baseStats.Ratio:F2}";

            var extraCases = 0;
            var improvedCategories = new List<string>();
            var currentStats = baseStats;
            if (maxExtraCases > 0 && mismatches.Count == 0 && !currentStats.IsFull && !budget.MethodExhausted)
            {
                nativeAnalysis ??= TargetedInputs.AnalyzeNative(machine, index.Facts, entry);
                var targetedPlan = TargetedInputs.Plan(nativeAnalysis, index, tested, signature, machine.Covered, maxExtraCases);
                for (var extraIndex = 0; extraIndex < targetedPlan.Cases.Count && extraCases < maxExtraCases; extraIndex++)
                {
                    if (budget.MethodExhausted) break;
                    var spec = targetedPlan.Cases[extraIndex];
                    if (spec.Category == TargetedInputs.ClassInitCategory && !targetedPlan.HasUncoveredClassInit(machine.Covered))
                        continue;
                    var seed = caseCount + extraIndex;
                    var coveredSnapshot = new HashSet<(ulong Address, uint Size)>(machine.Covered);
                    var world = new World(index, seed, targetedPlan.NativeHints, InitializedOwner(tested), spec.Overrides) { Budget = budget };
                    try
                    {
                        foreach (var field in statics) world.PrepareStatic(field);
                        var (bits, values) = Arguments(world, interpreter, tested, signature);
                        var (cil, native, difference, eventIndex, reliedOn) = Both(world, bits, values);
                        if (difference is not null)
                        {
                            if (interpreter.Retry(cil, native, eventIndex, out var exhausted)) return null;
                            if (exhausted) return new Outcome(ExecutionVerdict.NotCheckable, 0, caseCount, 0, "；进入调用的次数或层数超过上限", "进入调用的次数或层数超过上限", BaseSummary: baseSummary);
                        }
                        extraCases++;
                        if (difference is not null)
                        {
                            mismatches.Add($"种子 {seed}（{spec.Category}）：{difference}");
                            if (verbose)
                            {
                                Console.WriteLine($"    种子 {seed}（{spec.Category}）原生：{string.Join(" | ", native.Events.Select(e => e.Text))}");
                                Console.WriteLine($"    种子 {seed}（{spec.Category}）CIL ：{string.Join(" | ", cil.Events.Select(e => e.Text))}");
                            }
                            break;
                        }
                        Accept(native, cil, reliedOn);
                        var afterStats = machine.ComputeCoverageStats(function);
                        if (afterStats.MissingBytes < currentStats.MissingBytes)
                        {
                            if (!improvedCategories.Contains(spec.Category)) improvedCategories.Add(spec.Category);
                            currentStats = afterStats;
                        }
                        if (currentStats.IsFull) break;
                    }
                    catch (Unsupported e)
                    {
                        // 方法的步数在这一组中途用尽也要记上：已经开始的输入没有结论，方法就不能算全部一致。
                        machine.Covered.Clear();
                        machine.Covered.UnionWith(coveredSnapshot);
                        extraCases++;
                        unsupported[e.Message] = unsupported.GetValueOrDefault(e.Message) + 1;
                    }
                }
            }

            var totalCases = caseCount + extraCases;
            var coverage = machine.ComputeCoverageStats(function).Ratio;
            var detail = (mismatches.Count > 0 ? $"；不一致 {mismatches.Count}，首例 {mismatches[0]}" : "")
                + (unsupported.Count > 0 ? $"；不可检查 {unsupported.Values.Sum()}（{string.Join("；", unsupported.OrderByDescending(u => u.Value).Take(3).Select(u => $"{u.Value}× {u.Key}"))}）" : "");
            var verdict = ExecutionVerdicts.Classify(totalCases, matches, mismatches.Count);
            var reason = unsupported.Count > 0 ? Category(unsupported.MaxBy(u => u.Value).Key) : "";
            var coveredBy = improvedCategories.Count == 0 ? "-" : string.Join(",", improvedCategories);
            return new Outcome(verdict, matches, totalCases, coverage, detail, reason, throwCases, extraCases, coveredBy, baseSummary);
        }
    }

    /// <summary>不可检查原因的类别：去掉其中的类型、方法、地址等具体部分。</summary>
    private static string Category(string reason)
    {
        var text = System.Text.RegularExpressions.Regex.Replace(reason, @"0x[0-9a-f]+", "#");
        // 原因的格式多为"描述 具体对象"或"描述 具体对象：细节"：类型名、方法名中含有 '.'、'<'，按词去掉
        var words = text.Split(' ').Select(w => w.Contains('.') || w.Contains('<') || w.Contains('`') ? "…" : w);
        return string.Join(' ', words);
    }

    /// <summary>
    /// 被测类型的静态构造正在运行，或精确初始化的调用者已触发该类型。beforefieldinit 的普通调用仍可从冷态开始。
    /// </summary>
    private static TypeRef? InitializedOwner(MethodRef tested) =>
        ClassInitialization.OwnerInitializedOnEntry(tested.Method) ? tested.DeclaringType : null;

    /// <summary>方法 IL 中的整数常量（及其 ±1、相反数 ±1）与类型操作数（isinst、newobj、box、newarr、ldtoken）。</summary>
    internal static Hints HintsOf(Mono.Cecil.MethodDefinition method, CecilModel cecil)
    {
        var constants = new SortedSet<ulong>();
        var types = new List<TypeRef>();
        var boxed = new List<TypeRef>();
        foreach (var instruction in method.Body.Instructions)
        {
            long? constant = instruction.OpCode.Code switch
            {
                Code.Ldc_I4_S => (sbyte)instruction.Operand, Code.Ldc_I4 => (int)instruction.Operand, Code.Ldc_I8 => (long)instruction.Operand,
                >= Code.Ldc_I4_M1 and <= Code.Ldc_I4_8 => instruction.OpCode.Code - Code.Ldc_I4_0,
                _ => null,
            };
            // 相反数也取：x == -3 常被写成 x + 3 == 0
            if (constant is { } c)
                foreach (var v in new[] { c - 1, c, c + 1, -c - 1, -c, -c + 1 }) constants.Add(unchecked((ulong)v));
            try
            {
                TypeRef? type = instruction.Operand switch
                {
                    Mono.Cecil.TypeReference t when instruction.OpCode.Code is Code.Isinst or Code.Castclass or Code.Box or Code.Ldtoken => cecil.Type(t),
                    Mono.Cecil.TypeReference t when instruction.OpCode.Code == Code.Newarr => new ArrayRef(cecil.Type(t), 1),
                    Mono.Cecil.MethodReference m when instruction.OpCode.Code == Code.Newobj => cecil.Method(m).DeclaringType,
                    _ => null,
                };
                if (type is not null && !types.Contains(type)) types.Add(type);
                // 普通的 (int)obj 写成 unbox 加 ldobj，obj is int 写成 isinst：三种写法都要有装着这个类型的对象才走得到成功的那条路。
                if (instruction is { OpCode.Code: Code.Unbox or Code.Unbox_Any or Code.Isinst, Operand: Mono.Cecil.TypeReference target }) boxed.Add(cecil.Type(target));
            }
            catch (Unsupported) { }
        }
        return new Hints(constants.ToArray(), types) { Boxed = Hints.Boxable(boxed) };
    }

    /// <summary>按 ABI 合成实参：this 为声明类型（或其具体子类）的对象，值类型的 this 为指向数据的指针；其余参数按类型取值。</summary>
    internal static (List<byte[]> Bits, List<StackValue> Values) Arguments(World world, CilInterpreter interpreter, MethodRef method, NativeAbiSignature signature)
    {
        var bits = ArgumentBytes(world, method, signature);
        return (bits, StructAbi.ArgumentTypes(method).Zip(bits, interpreter.FromBytes).ToList());
    }

    internal static List<byte[]> ArgumentBytes(World world, MethodRef method, NativeAbiSignature signature)
    {
        var bits = new List<byte[]>();
        var types = StructAbi.ArgumentTypes(method);
        for (var position = 0; position < types.Length; position++)
        {
            var type = types[position];
            byte[] bytes;
            if (position == 0 && signature.This is not null)
            {
                var value = type is ByRefRef b ? world.ValueStorage(b.Element, "this") : world.Object(type, "this", 0);
                if (value == 0 && type is DefinitionRef { Definition: { IsInterface: false, IsValueType: false } } declared)
                    value = world.Instance(declared, "this", 0);
                if (value == 0) throw new Unsupported($"没有可作为 this 的 {type} 对象");
                bytes = StructAbi.Bytes(value, 8);
            }
            else bytes = world.ValueBytes(type, $"arg{position}");
            bits.Add(bytes);
        }
        return bits;
    }
}
