using Cpp2CS.Input;

namespace Cpp2CS.Judge.Execution;

/// <summary>使用匹配的二进制与元数据检查运行时状态和事件边界。</summary>
internal static class ExecutionUnit
{
    public static int Check(string binary, string metadata)
    {
        var facts = FactsBuilder.Build(binary, metadata, derived: null);
        var index = new WorldIndex(facts, new ManagedTypes(facts.Model, facts.Layouts));
        var checks = new Assertions();
        CheckBudget(checks);
        CheckStopped(index, checks);
        CheckAllocations(index, checks);
        CheckBeyondContents(index, checks);
        CheckMethodRgctx(index, checks);
        CheckGenericVirtual(index, checks);
        CheckIntrinsics(index, checks);
        CheckMemoryImports(index, checks);
        using var machine = new NativeMachine(facts);
        new BuiltinChecks(new UnitJudge(machine, index), facts, index, checks).Run();
        return checks.Finish("执行对照");
    }

    /// <summary>预算只看步数：单组输入用尽只停这一组，整个方法用尽就不再开始新的，时间不影响结论。</summary>
    private static void CheckBudget(Assertions checks)
    {
        var budget = new ExecutionBudget(methodSteps: 100, caseSteps: 40);
        budget.Begin();
        checks.True(budget.Spend(40), "用到单组上限为止都可以");
        checks.True(!budget.Spend(1) && !budget.MethodExhausted, "超过单组上限");
        checks.Equal(ExecutionBudget.CaseReason, budget.Reason, "单组用尽的原因");
        budget.Begin();
        checks.True(budget.Spend(40), "下一组重新计单组的步数");
        budget.Begin();
        checks.True(!budget.Spend(19) && budget.MethodExhausted, "整个方法的步数累计，不随新的一组重置");
        checks.Equal(ExecutionBudget.MethodReason, budget.Reason, "方法用尽优先于单组用尽");
        checks.Equal(100L, budget.Used, "记下用掉的步数");
        try
        {
            budget.Charge(1);
            checks.True(false, "用尽后继续执行应当停下");
        }
        catch (Unsupported e) { checks.Equal(ExecutionBudget.MethodReason, e.Message, "用尽记为不可检查"); }
        try
        {
            new ExecutionBudget(hang: TimeSpan.Zero).Begin();
            checks.True(false, "超过防卡死时限应当中止");
        }
        catch (HangException) { checks.True(true, "防卡死时限不是不可检查，不会记成方法的结论"); }
    }

    /// <summary>CIL 停在半途时照样比较：已有事件或内存不同就是不一致，只有真前缀才不下结论。</summary>
    private static void CheckStopped(WorldIndex index, Assertions checks)
    {
        var world = new World(index, 0, new Hints([], []), null);
        CilSide Side(ulong written, params string[] events)
        {
            var side = new CilSide(world);
            if (written != 0) side.WriteValue(World.HeapBase + 0x100, written, 4);
            foreach (var text in events) side.Event(text);
            return side;
        }
        // 原生依次调用 Foo(e0)、Foo(e1) 后返回；CIL 写错了循环，一直调用 Foo(e0)。
        var native = Side(7, "call Foo(e0)", "call Foo(e1)", "return");
        bool Stopped(CilSide cil) => Trace.StoppedBefore(cil, Trace.Compare(world, native, cil, out var at), at);
        checks.True(!Stopped(Side(7, "call Foo(e0)", "call Foo(e0)", "call Foo(e0)")), "前缀里已经不同：不一致，不能算没跑完");
        checks.True(!Stopped(Side(7, "call Foo(e0)", "call Foo(e1)", "return", "call Foo(e2)")), "CIL 比原生多出事件：不一致");
        checks.True(!Stopped(Side(8, "call Foo(e0)")), "事件相同而内存已经不同：不一致");
        checks.True(Stopped(Side(7, "call Foo(e0)")), "已有的事件与内存都一致：只是还没跑到，不下结论");
        checks.True(Stopped(Side(0)), "一个事件都没有记下：不下结论");
        bool Locals(string left, string right) => Trace.OnlyLocalAddresses(Side(0, "call Foo(e0)", left), Side(0, "call Foo(e0)", right), 1);
        checks.True(Locals("call Bar(0x7200000ffe90, 0x1)", "call Bar(0x720000000030, 0x1)"), "两侧只差局部变量的地址：不下结论");
        checks.True(!Locals("call Bar(0x7200000ffe90, 0x1)", "call Bar(0x720000000030, 0x2)"), "别的实参也不同：不一致");
        checks.True(!Locals("call Bar(0x700000000100)", "call Bar(0x720000000030)"), "一侧是堆上的地址：不一致");
        checks.True(!Locals("call Bar(0x720000100000)", "call Bar(0x720000000030)"), "一侧刚好越过栈区：不一致");
        checks.True(!Locals("call Bar(0x1)", "call Bar(0x1)") && !Trace.OnlyLocalAddresses(Side(0), Side(0), -1), "事件相同，差在内存：不一致");
        // 合成类型时存储区可能换成更大的数组，静态字段的地址要从换过之后的里面取：先合成别的类型到快要换的地方，让取地址时换。
        var large = new World(index, 0, new Hints([], []), null);
        var types = index.Facts.Model.Types.Where(t => t.GenericParameters.Count == 0).Select(t => new DefinitionRef(t, [])).ToLookup(t => t.Definition.Fields.FirstOrDefault(f => f.IsStatic && index.Of(t)?.Field(f) is not null));
        foreach (var type in types[null].TakeWhile(_ => large.RuntimeTop - World.RuntimeBase < 0x3f000)) large.Klass(type);
        var addresses = types.Where(g => g.Key is not null).Select(g => large.StaticAddress(new(g.Key!, g.Single()))).ToArray();
        checks.True(large.RuntimeTop - World.RuntimeBase > 0x41000 && addresses.All(World.Compared), $"合成类型时换了更大的存储区，静态字段照样取得到地址：用了 0x{large.RuntimeTop - World.RuntimeBase:x}");
        index.BeginMethod();
        var first = index.CodeAddress(new MethodRef(index.Types.Object.Definition.Methods[0], [index.Types.Object], []));
        index.CodeAddress(new MethodRef(index.Types.Object.Definition.Methods[0], [index.Types.String], []));
        index.BeginMethod();
        checks.Equal(first, index.CodeAddress(new MethodRef(index.Types.Object.Definition.Methods[0], [index.Types.String], [])), "伪入口每个方法重新编号，与先前判过什么无关");
    }

    /// <summary>分配事件推迟到对象第一次可观察地使用。两侧共用这套判据，互相比较看不出它自己错了，要直接核对。</summary>
    private static void CheckAllocations(WorldIndex index, Assertions checks)
    {
        var type = index.Types.Object;
        const string Created = "new object";
        void Check(string what, string expected, Action<CilSide, ulong, ulong> use)
        {
            var side = new CilSide(new World(index, 0, new Hints([], []), null));
            // 两个对象：只有用到的那个提交。
            var (first, second) = (side.NewObject(type, 0x20, initializes: true), side.NewObject(type, 0x20, initializes: true));
            checks.Equal(0, side.Events.Count, "刚分配时没有事件");
            use(side, first, second);
            side.Event("之后");
            checks.Equal(expected, string.Join("，", side.Events.Select(e => e.Text)), what);
        }
        var field = World.HeapBase + 0x100000;
        Check("一直没有用到", "之后", (_, _, _) => { });
        Check("只读它的内存", "之后", (side, first, _) => side.Read64(first + 8));
        Check("写进它的内存", Created + "，之后", (side, first, _) => side.WriteValue(first + 0x18, 1, 4));
        Check("地址写进堆", Created + "，之后", (side, first, _) => side.WriteValue(field, first, 8));
        Check("里面的地址写进堆", Created + "，之后", (side, first, _) => side.WriteValue(field, first + 0x10, 8));
        Check("刚好越过它的地址写进堆，是后一个对象的", Created + "，之后", (side, first, _) => side.WriteValue(field, first + 0x20, 8));
        Check("无关的值写进堆", "之后", (side, first, _) => side.WriteValue(field, first - 1, 8));
        Check("地址写进自己的栈", "之后", (side, first, _) => side.WriteValue(side.Temporary(8), first, 8));
        Check("作为实参", Created + "，之后", (side, first, _) => side.CommitForCall([BitConverter.GetBytes(first)], []));
        Check("实参指着的内容里有它", Created + "，之后", (side, first, _) => side.CommitForCall([], [first + 8]));
        Check("别的实参", "之后", (side, _, _) => side.CommitForCall([BitConverter.GetBytes(5UL)], [7]));
        Check("后分配的先用到", Created + "，" + Created + "，之后", (side, first, second) => { side.WriteValue(second + 0x18, 1, 4); side.WriteValue(first + 0x18, 1, 4); });
        Check("正常返回", Created + "，" + Created + "，return void，之后", (side, _, _) => side.Return("void"));
        Check("抛出别的异常", "throw System.NullReferenceException，之后", (side, _, _) => side.ThrowObject(side.ExceptionObject(index.Types.Corlib("System.NullReferenceException"))));
    }

    /// <summary>
    /// 先执行的一侧越过运行时区已有内容一点去读，后合成的内容不能落到那里，另一侧在同一地址读到的才相同；离得太远的不下结论。
    /// </summary>
    private static void CheckBeyondContents(WorldIndex index, Assertions checks)
    {
        var world = new World(index, 0, new Hints([], []), null);
        var side = new CilSide(world);
        world.String("占到末尾");
        var end = world.RuntimeTop;
        checks.Equal(0UL, side.Read64(end), "末尾之外读到零");
        checks.True(world.RuntimeTop >= end + 8, "读到的那一段算作已有内容");
        var later = world.String("后来的");
        checks.True(later >= end + 8 && Enumerable.Range(0, 8).All(i => world.Initial(end + (ulong)i) == 0), "以后合成的内容往后放，那里仍是零");
        var top = world.RuntimeTop;
        side.Read64(top - 8);
        checks.Equal(top, world.RuntimeTop, "读已有的内容不占地方");
        try
        {
            side.Read64(top + 0x1000);
            checks.True(false, "离已有内容很远的地方应当不下结论");
        }
        catch (Unsupported) { checks.Equal(top, world.RuntimeTop, "离得太远的不占地方"); }
    }

    /// <summary>接口的泛型虚方法：虚表里取到的实现要对得上请求的接口方法，换成同一个类里别的泛型方法就不下结论。</summary>
    private static void CheckGenericVirtual(WorldIndex index, Assertions checks)
    {
        var world = new World(index, 0, new Hints([], []), null);
        var samples = 0;
        foreach (var type in index.Facts.Model.Types.Where(t => t is { IsInterface: false, GenericParameters.Count: 0 }).Select(t => new DefinitionRef(t, [])))
            foreach (var (contract, offset) in type.Definition.InterfaceOffsets)
            {
                if (contract is not DefinitionRef { Arguments.Count: 0 } itf) continue;
                foreach (var requested in itf.Definition.Methods.Where(m => m.GenericParameters.Count > 0))
                {
                    if (WorldIndex.VTableEntry(type, offset + requested.Slot) is not { } implementation || !implementation.DeclaringType.Equals(type)) continue;
                    var arguments = requested.GenericParameters.Select(_ => (TypeRef)index.Types.Object).ToArray();
                    var asked = world.MethodInfo(new(requested, [], arguments));
                    checks.Equal(new MethodRef(implementation.Method, [], arguments), world.MethodOfInfo(GenericVirtualDispatch.Resolve(world, world.MethodInfo(new(implementation.Method, [], [])), asked)), $"{type} 对 {requested} 的实现");
                    // 同一个类里的另一个虚方法，槽号与接口方法的相同也不算。
                    var other = new MethodDef
                    {
                        Index = -1, Owner = type.Definition, Name = "Other", Token = 0, Attributes = implementation.Method.Attributes, ImplAttributes = implementation.Method.ImplAttributes,
                        Slot = requested.Slot,
                    };
                    checks.True(!GenericVirtualDispatch.Implements(new(other, [], []), new(requested, [], arguments)), $"{type} 里别的方法不是 {requested} 的实现");
                    samples++;
                }
            }
        checks.True(samples > 0, "映像里有接口的泛型虚方法");
    }

    private static void CheckMemoryImports(WorldIndex index, Assertions checks)
    {
        var memory = new CilSide(new World(index, 0, new Hints([], []), null) { Budget = new(long.MaxValue, long.MaxValue) });
        void Reject(string name, ulong destination, ulong sourceOrValue, string direction)
        {
            var writes = memory.WriteLog.Count;
            try
            {
                NativeMachine.MemoryImport(memory, name, destination, sourceOrValue, 1);
                checks.True(false, $"{name} 未拒绝零页{direction}");
            }
            catch (Unsupported e)
            {
                checks.True(e.Message.Contains(name + " " + direction + "地址在零页", StringComparison.Ordinal),
                    $"{name} 应报告零页{direction}");
            }
            checks.Equal(writes, memory.WriteLog.Count, $"{name} 零页拒绝不写入验证堆");
        }

        foreach (var name in new[] { "memcpy", "memmove" })
        {
            Reject(name, 0x1000, 0, "源");
            Reject(name, 0xfff, 0x1000, "目的");
            memory.Write(0x1000, [1, 2, 3, 4]);
            var dst = name == "memcpy" ? 0x2000UL : 0x1001UL;
            checks.Equal(dst, NativeMachine.MemoryImport(memory, name, dst, 0x1000, 4), $"{name} 返回目的地址");
            checks.Equal(0x04030201UL, memory.ReadValue(dst, 4), $"{name} 保留源字节");
        }
        Reject("memset", 0, 1, "目的");
        checks.Equal(0x1000UL, NativeMachine.MemoryImport(memory, "memset", 0x1000, 0, 4), "填充值零合法");
        checks.Equal(0UL, memory.ReadValue(0x1000, 4), "零页以外按长度清零");
        memory.WriteValue(0x1000, 0x1122334455667788, 8);
        checks.Equal(0x1000UL, NativeMachine.MemoryImport(memory, "bzero", i => i switch { 0 => 0x1000, 1 => 4, _ => throw new InvalidOperationException("bzero 只有两个实参") }), "bzero 的长度是第二个实参");
        checks.Equal(0x1122334400000000UL, memory.ReadValue(0x1000, 8), "bzero 只清零给定的长度");

        const ulong target = World.HeapBase + 0x100, source = target + 16;
        void Apply(string name, ulong destination, ulong sourceOrValue, ulong count, ulong expected)
        {
            memory.WriteValue(target, 0xaaaaaaaa, 4);
            memory.WriteValue(source, 0x04030201, 4);
            var result = NativeMachine.MemoryImport(memory, name, destination, sourceOrValue, count);
            checks.Equal(destination, result, $"{name} 长度 {count} 返回目的地址");
            checks.Equal(expected, memory.ReadValue(target, 4), $"{name} 长度 {count} 的目的字节");
            checks.Equal(0x04030201UL, memory.ReadValue(source, 4), $"{name} 保留相邻源区");
        }

        foreach (var name in new[] { "memcpy", "memmove" })
        {
            Apply(name, target, source, 4, 0x04030201);
            Apply(name, target, source, 0, 0xaaaaaaaa);
            Reject(name, target, 0, "源");
            Reject(name, 0xfff, source, "目的");
            Apply(name, target + 1, target, 3, 0xaaaaaaaa);
        }
        Apply("memset", target, 0, 4, 0);
        Apply("memset", target, 0x17f, 3, 0xaa7f7f7f);
        Apply("memset", target, 1, 0, 0xaaaaaaaa);
        Reject("memset", 0xfff, 0, "目的");
        try
        {
            NativeMachine.MemoryImport(memory, "memset", target, 0x7f, 0x8000000000000001);
            checks.True(false, "超长填充不能截成单字节");
        }
        catch (Unsupported e)
        {
            checks.Equal("memset 请求长度超出验证堆容量：0x8000000000000001", e.Message, "超长填充保留原长");
        }
        catch (OverflowException)
        {
            checks.True(false, "超长填充应在分配前拒绝");
        }
        checks.Equal(0xaaaaaaaaUL, memory.ReadValue(target, 4), "超长填充保留原字节");
        CheckImportLengths(memory.World, checks);
    }

    // 上限处逐字节核对大块写入，不为每个字节建立字典项和日志。
    private sealed class ImportBuffer(World world) : Side(world)
    {
        public readonly byte[] Bytes = new byte[World.HeapSize + 2];
        public int Accesses { get; private set; }

        public override void Read(ulong address, Span<byte> bytes)
        {
            Accesses++;
            Bytes.AsSpan((int)(address - 0x1000), bytes.Length).CopyTo(bytes);
        }

        protected override void Store(ulong address, ReadOnlySpan<byte> bytes)
        {
            Accesses++;
            bytes.CopyTo(Bytes.AsSpan((int)(address - 0x1000)));
        }
    }

    private static void CheckImportLengths(World world, Assertions checks)
    {
        var memory = new ImportBuffer(world);
        const ulong dst = 0x1001, src = 0x1000;
        const int size = (int)World.HeapSize;
        var expected = new byte[memory.Bytes.Length];
        foreach (var name in new[] { "memcpy", "memmove", "memset" })
        {
            for (var i = 0; i < expected.Length; i++) expected[i] = (byte)i;
            expected.CopyTo(memory.Bytes, 0);
            var arg = name == "memset" ? dst : src;
            if (name == "memset") expected.AsSpan(1, size).Fill((byte)(arg & 0xff));
            else expected.AsSpan(0, size).CopyTo(expected.AsSpan(1));
            checks.Equal(dst, NativeMachine.MemoryImport(memory, name, dst, arg, World.HeapSize), $"{name} 接受验证堆容量");
            checks.True(memory.Bytes.AsSpan().SequenceEqual(expected), $"{name} 上限处的重叠区和两侧字节");

            foreach (var count in new[] { World.HeapSize + 1, 0x7fffffffUL, 0x80000000UL, 0x80000001UL,
                         0x8000000000000000UL, 0x8000000000000001UL, ulong.MaxValue })
            {
                var accesses = memory.Accesses;
                var before = GC.GetAllocatedBytesForCurrentThread();
                try
                {
                    NativeMachine.MemoryImport(memory, name, dst, name == "memset" ? 0x7fUL : src, count);
                    checks.True(false, $"{name} 未拒绝超长请求 0x{count:x}");
                    break; // 首例未拒绝时不再尝试更大的分配。
                }
                catch (Unsupported e)
                {
                    var allocated = GC.GetAllocatedBytesForCurrentThread() - before;
                    checks.Equal($"{name} 请求长度超出验证堆容量：0x{count:x}", e.Message, "超长诊断");
                    checks.Equal(accesses, memory.Accesses, $"{name} 超长时不读写");
                    checks.True(allocated < size, $"{name} 超长时分配了 {allocated} 字节");
                }
            }
        }
    }

    private static void CheckIntrinsics(WorldIndex index, Assertions checks)
    {
        var types = index.Types;
        var length = types.CorlibMethod("System.String", "get_Length");
        checks.True(length != null, "存在字符串长度访问器");
        if (length == null) return;
        var ordinary = MethodRef.Open(types.String.Definition.Methods.First(m => m.Name == ".ctor"));
        checks.Equal(ContractIntrinsic.StringLength, ContractIntrinsics.Classify(length, types), "字符串长度按契约计算");
        checks.True(ContractIntrinsics.CanEnter([length], ordinary.Method, types), "登记的内建入口执行机器码");
        checks.True(!ContractIntrinsics.CanEnter([length], length.Method, types), "被测方法自身保留调用");
        checks.True(!ContractIntrinsics.CanEnter([length, ordinary], types.Object.Definition.Methods.First(), types), "混合折叠入口保留普通候选");
        checks.True(!ContractIntrinsics.CanEnter([], ordinary.Method, types), "没有登记入口");
        checks.Equal(ContractIntrinsic.None, ContractIntrinsics.Classify(ordinary, types), "普通方法不走内建");
        var math = types.Corlib("System.Math").Definition.Methods;
        // 裁剪过的映像里不一定每个函数都在，取在的那些。
        MethodDef[] Of(params string[] names) => [.. math.Where(m => names.Contains(m.Name) && m.Parameters.Count > 0 && m.Parameters[0].Type.Equals(types.Double)).DistinctBy(m => m.Name)];
        var (rounding, others) = (Of("Round", "Floor", "Ceiling", "Truncate", "Sqrt", "Abs", "ModF"), Of("Sin", "Cos", "Pow", "Exp", "Log", "Acos", "Atan", "Tan"));
        checks.True(rounding.Length > 0 && others.Length > 1, "映像里有取整与三角、指数函数");
        foreach (var method in rounding) checks.True(ContractIntrinsics.ComputesOnly([method], types), $"{method.Name} 的实现体只做数值计算");
        foreach (var method in others) checks.True(!ContractIntrinsics.ComputesOnly([method], types), $"{method.Name} 按调用比较");
        checks.True(!ContractIntrinsics.ComputesOnly([rounding[0], others[0]], types), "混有按调用比较的函数时不算");
        checks.True(!ContractIntrinsics.ComputesOnly([rounding[0], length.Method], types), "混有别的内部调用时不算");
        checks.True(!ContractIntrinsics.ComputesOnly([length.Method], types), "Math 之外的内建不算");
        checks.True(!ContractIntrinsics.ComputesOnly([], types), "没有对应的内部调用");
        foreach (var method in math.Where(m => m.Name == "Truncate"))
        {
            var expected = method.Parameters is [var p] && p.Type.Equals(types.Double) ? ContractIntrinsic.Truncate : ContractIntrinsic.None;
            checks.Equal(expected, ContractIntrinsics.Classify(MethodRef.Open(method), types), "区分截断重载");
        }
    }

    private static void CheckMethodRgctx(WorldIndex index, Assertions checks)
    {
        var registrations = index.Facts.Registrations;
        var body = registrations.Entries.First(e => e.Kind == EntryKind.GenericMethod && e is { Method: not null, Address: > 16 });
        CodeEntry[] shared = [body with { Address = body.Address - 16, Kind = EntryKind.ReversePInvoke }, body with { Address = body.Address - 8, Kind = EntryKind.GenericAdjustorThunk }, body];
        checks.Equal(body.Address, WorldIndex.BodiesFirst(shared).First().Address, "方法的入口取本体，不取反向包装与调整桩");
        var sample = (from entry in registrations.Entries
                      let m = entry.Method
                      where m is { IsClosed: true, MethodArguments.Count: > 0 }
                      let slots = registrations.Rgctx.GetValueOrDefault((m.Method.Owner.Assembly, m.Method.Token))
                      where slots != null
                      from i in Enumerable.Range(0, slots.Length)
                      where slots[i] is { Kind: RgctxKind.Class, Value: GenericParameterRef { IsMethod: true } }
                      let type = m.Concrete((TypeRef)slots[i].Value!)
                      where type is DefinitionRef && !SharedTypes.IsVariableSized(type)
                      select (Method: m, Slot: i, Type: type)).FirstOrDefault();
        checks.True(sample.Method != null, "存在按方法实参取类的登记槽");
        if (sample.Method == null) return;

        foreach (var seed in new[] { 0, 1 })
        {
            var world = new World(index, seed, new Hints([], []), null);
            var side = new CilSide(world);
            world.Active = side;
            var info = world.MethodInfo(sample.Method);
            var slot = info + index.Offsets.MethodRgctxData;
            checks.Equal(seed == 0, side.Read64(slot) != 0, "只预填热态");
            checks.True(!world.TryInitMethodRgctx(info + 1), "拒绝非 MethodInfo 地址");
            checks.True(!world.TryInitMethodRgctx(world.MethodInfo(sample.Method with { MethodArguments = [] })), "拒绝没有方法实参的定义");
            checks.True(world.TryInitMethodRgctx(info), "初始化已登记的泛型实例");
            var array = side.Read64(slot);
            checks.True(array != 0 && sample.Type.Equals(world.TypeOfKlass(side.Read64(array + (ulong)sample.Slot * 8))), "类槽指向实参对应的类");
            checks.True(world.TryInitMethodRgctx(info) && side.Read64(slot) == array, "重复初始化保留数组");
            checks.True(side.Events.Count == 0 && side.Written.Count == 0, "初始化不记可观察事件或写入");

            var again = new World(index, seed, new Hints([], []), null);
            var (method, rgctx) = (again.MethodInfo(sample.Method), 0UL);
            ulong Published() => BitConverter.ToUInt64(again.RuntimeBytes[(int)(method + index.Offsets.MethodRgctxData - World.RuntimeBase)..]);
            var hot = Published();
            checks.True(again.InitMethodRgctx(method) && (rgctx = Published()) != 0, "执行中初始化");
            again.ForgetInitializedRgctx();
            checks.Equal(hot, Published(), "再执行一次之前回到原来的冷热");
            checks.True(again.InitMethodRgctx(method) && Published() == rgctx, "再初始化得到同一张表");
        }
    }
}
