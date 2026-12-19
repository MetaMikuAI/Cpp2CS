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
        CheckMethodRgctx(index, checks);
        CheckIntrinsics(index, checks);
        CheckMemoryImports(index, checks);
        return checks.Finish("执行对照");
    }

    private static void CheckMemoryImports(WorldIndex index, Assertions checks)
    {
        var memory = new CilSide(new World(index, 0, new Hints([], []), null));
        void Reject(string name, ulong destination, ulong sourceOrValue, string direction)
        {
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
        foreach (var method in types.Corlib("System.Math").Definition.Methods.Where(m => m.Name == "Truncate"))
        {
            var expected = method.Parameters is [var p] && p.Type.Equals(types.Double) ? ContractIntrinsic.Truncate : ContractIntrinsic.None;
            checks.Equal(expected, ContractIntrinsics.Classify(MethodRef.Open(method), types), "区分截断重载");
        }
    }

    private static void CheckMethodRgctx(WorldIndex index, Assertions checks)
    {
        var registrations = index.Facts.Registrations;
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
            var slot = info + RuntimeLayout.MethodRgctxData;
            checks.Equal(seed == 0, side.Read64(slot) != 0, "只预填热态");
            checks.True(!world.TryInitMethodRgctx(info + 1), "拒绝非 MethodInfo 地址");
            checks.True(!world.TryInitMethodRgctx(world.MethodInfo(sample.Method with { MethodArguments = [] })), "拒绝没有方法实参的定义");
            checks.True(world.TryInitMethodRgctx(info), "初始化已登记的泛型实例");
            var array = side.Read64(slot);
            checks.True(array != 0 && sample.Type.Equals(world.TypeOfKlass(side.Read64(array + (ulong)sample.Slot * 8))), "类槽指向实参对应的类");
            checks.True(world.TryInitMethodRgctx(info) && side.Read64(slot) == array, "重复初始化保留数组");
            checks.True(side.Events.Count == 0 && side.Written.Count == 0, "初始化不记可观察事件或写入");
        }
    }
}
