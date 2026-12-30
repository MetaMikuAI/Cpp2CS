using Cpp2CS.Facts;
using Cpp2CS.Model;
using Mono.Cecil.Cil;

namespace Cpp2CS.Judge.Execution;

/// <summary>
/// 编译器内建按契约计算，不产生调用事件。每一个都拿映像里的机器码核对：正确的写法要一致，写错一处要看得出。
/// 样本方法三个平台都有；找不到就是用例失效，要报出来。
/// </summary>
internal sealed class BuiltinChecks(UnitJudge judge, ProgramFacts facts, WorldIndex index, Assertions checks)
{
    private ManagedTypes Types => index.Types;

    public void Run()
    {
        foreach (var shape in new[] { "As(o)", "As(&)", "AsRef(*)", "AsRef(&)", "AsPointer(&)", "SizeOf()", "Add(&i)", "AddByteOffset(&i)" }) Unsafe(shape);
        FirstElement("System.Array", "GetRawSzArrayData");
        FirstElement("System.String", "GetRawStringData");
        if (Find("System.Runtime.CompilerServices.RuntimeHelpers", "get_OffsetToStringData") is { } offset)
        {
            var world = new World(index, 0, new Hints([], []), null);
            checks.True(world.ConstantReturn(offset, Types.Int32) is { } bytes && BitConverter.ToInt32(bytes) == facts.RuntimeLayout.StringChars, "字符串首字符的偏移按运行时常量返回");
            checks.True(Types.CorlibMethod("System.String", "get_Length") is { } length && world.ConstantReturn(length, Types.Int32) is null, "别的方法照常按种子合成返回值");
        }
        ByReference();
        Unbox();
        BoxedInputs();
        BoxedInstances();
        TestedThenUnboxed();
        Offsets();
        LocalStorage();
        ComputedNaN();
        Unidentified();
        Misnamed();
        LocalAddress();
        Repeated();
        CleanHeap();
        InnerAllocation();
        DelegateConstruction();
        BarrierBeforeUse();
        FoldedIntrinsic();
        FoldedException();
        RaisedByLibrary();
        FoldedForwarder();
        ForwardingChain();
        UnreadReference();
        UnreadReceiver();
        DelegateOutputs();
        StringConstruction();
        ConstrainedDispatch();
        HandleReceiver();
        InjectedCall();
        SiblingCall();
        ResolvedInternalCall();
    }

    /// <summary>
    /// 原生调用 M；CIL 调用外层方法 P，P 的方法体里直接写着 M_Injected。P 的机器码里展开了 M 时原生也走进 M 的机器码比较。
    /// 语料里没有这样的 P，借一个签名合适的方法，机器码调用了谁由用例说明。
    /// </summary>
    private void InjectedCall()
    {
        const string Hash = "UnityEngine.Hash128";
        if (Find(Hash, "ToString") is not { } tested || Find(Hash, "Hash128ToStringImpl") is not { } kept || Find(Hash, "Hash128ToStringImpl_Injected") is not { } injected) return;
        // 有的目标把 M 也展开进了被测方法，原生直接调用里面的那个，用不着走进去。
        var keeps = false;
        foreach (var reference in facts.Scan.Of(facts.Code.EntryIndex(index.CodeAddress(tested)))) keeps |= reference.Target == index.CodeAddress(kept);
        if (!keeps) return;
        if (Find("System.Reflection.AssemblyName", "get_Name") is not { } outer) return;
        // through 为 null 时，里面的调用直接写在被测方法自己的方法体里。
        UnitBody Body(MethodRef? through, bool other = false, bool twice = false) => new(tested, (b, il) =>
        {
            void Write(ILProcessor to)
            {
                var type = b.Type(new DefinitionRef(kept.Method.Owner, []));
                var copy = new VariableDefinition(type);
                to.Body.Variables.Add(copy);
                if (!other)
                {
                    to.Emit(OpCodes.Ldarg_0);
                    to.Emit(OpCodes.Ldobj, type);
                    to.Emit(OpCodes.Stloc, copy);
                }
                if (twice) { to.Emit(OpCodes.Ldloca, copy); to.Emit(OpCodes.Call, b.Method(injected)); to.Emit(OpCodes.Pop); }
                to.Emit(OpCodes.Ldloca, copy);
                to.Emit(OpCodes.Call, b.Method(injected));
                to.Emit(OpCodes.Ret);
            }
            if (through is null) { Write(il); return; }
            il.Emit(OpCodes.Ldarg_0);
            il.Emit(OpCodes.Call, b.Method(through));
            il.Emit(OpCodes.Ret);
            Write(b.Publish(b.Method(through)));
        });
        Wrong(Body(outer), "外层方法的机器码里没有展开被调的那个");
        judge.Calls(outer, injected);
        var right = judge.Run(Body(outer));
        checks.True(right.Verdict == ExecutionVerdict.Verified && right.Detail.Contains("原生走进登记的方法才一致"), $"外层的方法里展开了被调的那个，应当一致：{right.Verdict.Label()} {right.Matches}/{right.TotalCases} {right.Detail}");
        Wrong(Body(outer, other: true), "交给里面那个的实参错了");
        Wrong(Body(outer, twice: true), "多调用了一次里面的那个");
        Wrong(Body(null), "被测方法自己的方法体里写错了一层");
        judge.MaxSteps = 0;
        var limited = judge.Run(Body(outer));
        judge.MaxSteps = 64;
        checks.True(limited.Verdict == ExecutionVerdict.NotCheckable, $"走进去的次数到了上限，不下结论：{limited.Verdict.Label()} {limited.Detail}");
        judge.Calls(outer, injected, kept);
        Wrong(Body(outer), "外层方法的机器码自己也调用被调的那个，说明没有展开");
    }

    /// <summary>
    /// 做法相近的两个方法调用里面的同一个，只差拿结果同哪个常数比：写错成另一个，不能因为里面的调用相同就走进去，输入多半区分不出那个常数。
    /// </summary>
    private void SiblingCall()
    {
        const string Handle = "System.RuntimeTypeHandle";
        if (Find("System.RuntimeType", "IsByRefImpl") is not { } tested || Find(Handle, "GetCorElementType") is not { } inner || Find(Handle, "IsPointer") is not { } sibling) return;
        Wrong(new(tested, (b, il) =>
        {
            il.Emit(OpCodes.Ldarg_0);
            il.Emit(OpCodes.Call, b.Method(sibling));
            il.Emit(OpCodes.Ret);
            var to = b.Publish(b.Method(sibling));
            to.Emit(OpCodes.Ldarg_0);
            to.Emit(OpCodes.Call, b.Method(inner));
            to.Emit(OpCodes.Ldc_I4, 0xf);
            to.Emit(OpCodes.Ceq);
            to.Emit(OpCodes.Ret);
        }), "写成了做法相近的另一个方法");
        // 产物里没有那个方法的方法体时，单独执行看到的头一个事件也相同：按别的实例执行只能不下结论，写错了也看不出来，但不能算一致。
        if (Find(Handle, "IsByRef") is not { } other) return;
        UnitBody Unwritten() => new(sibling, (b, il) =>
        {
            il.Emit(OpCodes.Ldarg_0);
            il.Emit(OpCodes.Call, b.Method(other));
            il.Emit(OpCodes.Ret);
        });
        Wrong(Unwritten(), "写成了做法相近、没有方法体的另一个方法");
        var blind = judge.Run(Unwritten(), other: true);
        checks.True(blind.Verdict == ExecutionVerdict.NotCheckable && blind.Matches == 0, $"写成了做法相近、没有方法体的另一个方法，按别的实例执行时不下结论：{blind.Verdict.Label()} {blind.Matches}/{blind.TotalCases} {blind.Detail}");
    }

    /// <summary>引擎的内部调用按注册名解析一次、存进槽里再间接调用：记成对同名方法的调用。</summary>
    private void ResolvedInternalCall()
    {
        const string Transform = "UnityEngine.Transform";
        if (Find(Transform, "get_position") is not { } position || Find(Transform, "get_position_Injected") is not { } right || Find(Transform, "get_rotation_Injected") is not { } wrong) return;
        UnitBody Body(MethodRef resolved) => new(position, (b, il) =>
        {
            var (result, other) = (b.Local(position.Method.ReturnType), b.Local(((ByRefRef)resolved.Method.Parameters[0].Type).Element));
            il.Emit(OpCodes.Ldarg_0);
            il.Emit(OpCodes.Ldloca, resolved == right ? result : other);
            il.Emit(OpCodes.Call, b.Method(resolved));
            il.Emit(OpCodes.Ldloc, result);
            il.Emit(OpCodes.Ret);
        });
        Right(Body(right), "按名字解析的内部调用");
        Wrong(Body(wrong), "写成了另一个内部调用");
        checks.Equal<MethodRef?>(right, index.InternalCall("UnityEngine.Transform::get_position_Injected(UnityEngine.Vector3&)"), "注册名对上唯一的方法");
        checks.True(index.InternalCall("UnityEngine.Transform::get_position_Injected()") is null, "形参个数不同的不算");
        checks.True(index.InternalCall("UnityEngine.Transform::get_position(UnityEngine.Vector3&)") is null, "同名的普通方法不算");
    }

    /// <summary>句柄自己的实例方法：接收者是句柄所在的位置，读字段得到里面的值，不是这个位置的地址。</summary>
    private void HandleReceiver()
    {
        if (Find("System.RuntimeTypeHandle", "get_Value") is not { } get || get.Method.Owner.Fields.FirstOrDefault(f => !f.IsStatic) is not { } value) return;
        UnitBody Body(bool reads) => new(get, (b, il) =>
        {
            il.Emit(OpCodes.Ldarg_0);
            if (reads) il.Emit(OpCodes.Ldfld, b.Field(new(value, get.DeclaringType)));
            il.Emit(OpCodes.Ret);
        });
        Right(Body(true), "从接收者里读出句柄的值");
        Wrong(Body(false), "返回的是接收者的地址");
    }

    /// <param name="covered">机器码要基本走到，免得样本根本没有用到这个内建；接收者的输入总不为空，检查它的分支走不到。</param>
    private void Right(UnitBody body, string what, ulong? entry = null, bool contracts = false, bool covered = true)
    {
        var outcome = judge.Run(body, extra: 96, entry: entry, contracts: contracts);
        checks.True(outcome.Verdict == ExecutionVerdict.Verified && (!covered || outcome.Coverage > 0.9), $"{what}，写对时应当一致：{outcome.Verdict.Label()} {outcome.Matches}/{outcome.TotalCases} 覆盖 {outcome.Coverage:F2} {outcome.Detail}");
    }

    private void Wrong(UnitBody body, string what, ulong? entry = null, bool contracts = false)
    {
        var outcome = judge.Run(body, extra: 96, entry: entry, contracts: contracts);
        checks.True(outcome.Verdict == ExecutionVerdict.Mismatch, $"{what}，应当不一致：{outcome.Verdict.Label()} {outcome.Matches}/{outcome.TotalCases} {outcome.Detail}");
    }

    private MethodRef? Find(string type, string name, Func<MethodDef, bool>? matches = null)
    {
        var method = facts.Model.Types.Where(t => t.FullName == type).SelectMany(t => t.Methods).FirstOrDefault(m => m.Name == name && m.Address != 0 && matches?.Invoke(m) != false);
        checks.True(method is not null, $"映像里有样本方法 {type}.{name}");
        return method is null ? null : new(method, [], []);
    }

    /// <summary>调用自己：CIL 一侧按契约计算，原生一侧执行它的机器码。adjust 把结果改错。</summary>
    private static UnitBody Forward(MethodRef method, Action<ILProcessor>? adjust = null) => new(method, (b, il) =>
    {
        if (!method.Method.IsStatic) il.Emit(OpCodes.Ldarg_0);
        for (var i = 0; i < method.Method.Parameters.Count; i++) il.Emit(OpCodes.Ldarg, b.Definition.Parameters[i]);
        il.Emit(OpCodes.Call, b.Method(method));
        adjust?.Invoke(il);
        il.Emit(OpCodes.Ret);
    });

    private static void PlusOne(ILProcessor il)
    {
        il.Emit(OpCodes.Ldc_I4_1);
        il.Emit(OpCodes.Conv_I);
        il.Emit(OpCodes.Add);
    }

    private void Unsafe(string shape)
    {
        var entries = facts.Registrations.Entries.Where(e => e.Address != 0 && e.Method is { Method.Owner.FullName: "System.Runtime.CompilerServices.Unsafe", IsClosed: true } m
            && UnsafeMembers.Known(m.Method) && UnsafeMembers.Shape(m.Method) == shape && !m.MethodArguments.Any(SharedTypes.IsFullyShared)
            // 取 ulong 的重载在库里有真正的方法体，经 IntPtr 转一次，多一个调用事件；调用它的地方仍然换成内建，与取 IntPtr 的相同。
            && !m.Method.Parameters.Any(p => p.Type.Equals(Types.Corlib("System.UInt64")))).DistinctBy(e => e.Method).ToArray();
        checks.True(entries.Length > 0, $"映像里有 Unsafe.{shape} 的实例");
        // 元素个数可以是 int，也可以是 IntPtr：前者有符号扩展，后者直接是 64 位。
        if (shape == "Add(&i)")
            foreach (var count in new[] { Types.Int32, Types.Corlib("System.IntPtr") })
                checks.True(entries.Any(e => e.Method!.Method.Parameters[1].Type.Equals(count)), $"映像里有元素个数是 {count} 的 Unsafe.Add");
        foreach (var entry in entries)
        {
            Right(Forward(entry.Method!), $"{entry.Method}", entry.Address, contracts: true);
            // 写错：返回的对象换成空引用，返回的地址或大小多一。
            Wrong(Forward(entry.Method!, shape == "As(o)" ? il => { il.Emit(OpCodes.Pop); il.Emit(OpCodes.Ldnull); } : shape == "SizeOf()" ? il => { il.Emit(OpCodes.Ldc_I4_1); il.Emit(OpCodes.Add); } : PlusOne), $"{entry.Method} 的结果写错", entry.Address, contracts: true);
        }
        // 按元素加与按字节加不能混。
        if (shape == "Add(&i)" && entries.FirstOrDefault(e => Types.Size(e.Method!.MethodArguments[0]) != 1) is { Method: { } add } wide
            && add.Method.Owner.Methods.FirstOrDefault(m => UnsafeMembers.Shape(m) == "AddByteOffset(&i)") is { } offset)
            Wrong(new(add, (b, il) =>
            {
                il.Emit(OpCodes.Ldarg_0);
                il.Emit(OpCodes.Ldarg_1);
                il.Emit(OpCodes.Conv_I);
                il.Emit(OpCodes.Call, b.Method(new(offset, [], add.MethodArguments)));
                il.Emit(OpCodes.Ret);
            }), $"{add} 写成按字节加", wide.Address, contracts: true);
    }

    /// <summary>首元素的引用：接收者为空时抛空引用。</summary>
    private void FirstElement(string type, string name)
    {
        if (Find(type, name) is not { } method) return;
        Right(Forward(method), $"{type}.{name}", contracts: true, covered: false);
        Wrong(Forward(method, PlusOne), $"{type}.{name} 的地址写错", contracts: true);
        var vehicle = Types.CorlibMethod("System.String", "get_Length")!;
        var body = new UnitBody(vehicle, (b, il) =>
        {
            il.Emit(OpCodes.Ldnull);
            il.Emit(OpCodes.Call, b.Method(method));
            il.Emit(OpCodes.Pop);
            il.Emit(OpCodes.Ldc_I4_0);
            il.Emit(OpCodes.Ret);
        });
        var world = new World(index, 0, new Hints([], []), null);
        checks.Equal("throw System.NullReferenceException", new CilInterpreter(body.Model(), index).Run(world, body.Definition, vehicle, [StackValue.O(world.String("abc"))]).Result, $"空的接收者上取 {name}");
    }

    /// <summary>ByReference 自己的机器码只抛 NotSupportedException，要在用到它的方法里核对。</summary>
    private void ByReference()
    {
        MethodRef? Instance(string owner, string name, Func<MethodDef, bool> matches)
        {
            var entry = facts.Registrations.Entries.FirstOrDefault(e => e.Address != 0 && e.Method is { IsClosed: true } m && m.Method.Owner.FullName == owner && m.Method.Name == name && matches(m.Method)
                && !SharedTypes.IsFullyShared(m.DeclaringType) && !m.MethodArguments.Any(SharedTypes.IsFullyShared));
            checks.True(entry is not null, $"映像里有样本方法 {owner}.{name}");
            return entry?.Method;
        }
        (FieldRef Pointer, FieldRef Length, DefinitionRef Reference) Parts(DefinitionRef span)
        {
            var pointer = new FieldRef(span.Definition.Fields.Single(f => f.Name == "_pointer"), span);
            return (pointer, new(span.Definition.Fields.Single(f => f.Name == "_length"), span), (DefinitionRef)pointer.Field.Type.Substitute(span.Arguments, []));
        }
        if (Instance("System.Runtime.InteropServices.MemoryMarshal", "GetReference", m => m.Parameters.Count == 1) is { } get)
        {
            var parts = Parts((DefinitionRef)get.Concrete(get.Method.Parameters[0].Type));
            var value = new MethodRef(parts.Reference.Definition.Methods.Single(m => m.Name == "get_Value"), parts.Reference.Arguments, []);
            UnitBody Get(bool wrong) => new(get, (b, il) =>
            {
                il.Emit(OpCodes.Ldarga, b.Definition.Parameters[0]);
                il.Emit(OpCodes.Ldflda, b.Field(parts.Pointer));
                il.Emit(OpCodes.Call, b.Method(value));
                if (wrong) PlusOne(il);
                il.Emit(OpCodes.Ret);
            });
            var entry = facts.Registrations.Entries.First(e => e.Method == get && e.Address != 0).Address;
            Right(Forward(get), "取 Span 首元素的引用", entry, contracts: true);
            Wrong(Forward(get, PlusOne), "取 Span 首元素的引用写错地址", entry, contracts: true);
            Right(Get(false), "ByReference.Value", entry);
            Wrong(Get(true), "ByReference.Value 的结果写错", entry);
        }
        if (Instance("System.Span", ".ctor", m => m.Parameters is [{ Type: ByRefRef }, _]) is { } create)
        {
            var parts = Parts((DefinitionRef)create.DeclaringType);
            var constructor = new MethodRef(parts.Reference.Definition.Methods.Single(m => m.Name == ".ctor"), parts.Reference.Arguments, []);
            UnitBody Create(bool wrong) => new(create, (b, il) =>
            {
                il.Emit(OpCodes.Ldarg_0);
                il.Emit(OpCodes.Ldarg_1);
                if (wrong) PlusOne(il);
                il.Emit(OpCodes.Newobj, b.Method(constructor));
                il.Emit(OpCodes.Stfld, b.Field(parts.Pointer));
                il.Emit(OpCodes.Ldarg_0);
                il.Emit(OpCodes.Ldarg_2);
                il.Emit(OpCodes.Stfld, b.Field(parts.Length));
                il.Emit(OpCodes.Ret);
            });
            var entry = facts.Registrations.Entries.First(e => e.Method == create && e.Address != 0).Address;
            Right(Create(false), "ByReference 的构造", entry);
            Wrong(Create(true), "ByReference 的构造写错地址", entry);
        }
    }

    private void Unbox()
    {
        if (Find("System.Int32", "Equals", m => m.Parameters is [{ Type: var p }] && p.Equals(Types.Object)) is { } equals)
        {
            // checks：先检查类型，不是 int 就返回 false。added：拆出来的值多加多少。other：再当成别的类型拆一次。
            UnitBody Equals(bool checks, int added = 0, TypeRef? other = null) => new(equals, (b, il) =>
            {
                var different = il.Create(OpCodes.Ldc_I4_0);
                if (checks)
                {
                    il.Emit(OpCodes.Ldarg_1);
                    il.Emit(OpCodes.Isinst, b.Type(Types.Int32));
                    il.Emit(OpCodes.Brfalse, different);
                }
                il.Emit(OpCodes.Ldarg_0);
                il.Emit(OpCodes.Ldind_I4);
                il.Emit(OpCodes.Ldarg_1);
                il.Emit(OpCodes.Unbox_Any, b.Type(Types.Int32));
                il.Emit(OpCodes.Ldc_I4, added);
                il.Emit(OpCodes.Add);
                if (other is not null)
                {
                    il.Emit(OpCodes.Ldarg_1);
                    il.Emit(OpCodes.Unbox_Any, b.Type(other));
                    il.Emit(OpCodes.Pop);
                }
                il.Emit(OpCodes.Ceq);
                il.Emit(OpCodes.Ret);
                il.Append(different);
                il.Emit(OpCodes.Ret);
            });
            Right(Equals(checks: true), "unbox.any 值类型");
            Wrong(Equals(checks: true, added: 1), "unbox.any 值类型：读出的值写错");
            Wrong(Equals(checks: false), "unbox.any 值类型：空引用和别的类型要抛异常");
            Wrong(Equals(checks: true, other: Types.Corlib("System.Int64")), "unbox.any 值类型：装箱的类型不同要抛异常");
        }
        UnboxEnum();
        checks.True(CilInterpreter.Unboxes(new ArrayRef(Types.Int32, 1), Types.Int32) && !CilInterpreter.Unboxes(new ArrayRef(Types.Corlib("System.Int64"), 1), Types.Int32) && !CilInterpreter.Unboxes(new ArrayRef(new ArrayRef(Types.Int32, 1), 1), Types.Int32),
            "拆箱比的是 element_class：int[] 能拆成 int，别的数组不能");
        ConstrainedEntry();
        if (Find("Corpus.Construction", "TaggedFrom") is { } tagged && Find("Corpus.Tagged", ".ctor") is { } create)
        {
            var box = new DefinitionRef(facts.Model.Types.Single(t => t.FullName == "Corpus.Box"), []);
            UnitBody From(OpCode cast) => new(tagged, (b, il) =>
            {
                il.Emit(OpCodes.Ldarg_0);
                il.Emit(OpCodes.Ldarg_1);
                il.Emit(cast, b.Type(box));
                il.Emit(OpCodes.Newobj, b.Method(create));
                il.Emit(OpCodes.Ret);
            });
            Right(From(OpCodes.Unbox_Any), "unbox.any 引用类型");
            Wrong(From(OpCodes.Isinst), "unbox.any 引用类型：转换失败要抛异常");
        }
    }

    /// <summary>约束到值类型的 callvirt 直接落到它的实现上，写了方法体就能进入。</summary>
    private void ConstrainedEntry()
    {
        if (Find("System.Int32", "Equals", m => m.Parameters is [{ Type: var p }] && p.Equals(Types.Object)) is not { } equals || Find("System.Int32", "Equals", m => m.Parameters is [{ Type: var p }] && p.Equals(Types.Int32)) is not { } own) return;
        var declared = new MethodRef(facts.Model.Types.Single(t => t.FullName == "System.IEquatable`1" || t.FullName == "System.IEquatable").Methods.Single(m => m.Name == "Equals"), [Types.Int32], []);
        UnitBody Equals(bool same) => new(equals, (b, il) =>
        {
            var different = il.Create(OpCodes.Ldc_I4_0);
            il.Emit(OpCodes.Ldarg_1);
            il.Emit(OpCodes.Isinst, b.Type(Types.Int32));
            il.Emit(OpCodes.Brfalse, different);
            il.Emit(OpCodes.Ldarg_0);
            il.Emit(OpCodes.Ldarg_1);
            il.Emit(OpCodes.Unbox_Any, b.Type(Types.Int32));
            il.Emit(OpCodes.Constrained, b.Type(Types.Int32));
            il.Emit(OpCodes.Callvirt, b.Method(declared));
            il.Emit(OpCodes.Ret);
            il.Append(different);
            il.Emit(OpCodes.Ret);
            var body = b.Publish(b.Method(own));
            body.Emit(OpCodes.Ldarg_0);
            body.Emit(OpCodes.Ldind_I4);
            body.Emit(OpCodes.Ldarg_1);
            body.Emit(OpCodes.Ceq);
            if (!same) { body.Emit(OpCodes.Ldc_I4_0); body.Emit(OpCodes.Ceq); }
            body.Emit(OpCodes.Ret);
        });
        Right(Equals(true), "约束到值类型的调用，进入它的实现");
        Wrong(Equals(false), "约束到值类型的调用，实现写反了");
    }

    /// <summary>枚举与底层类型可以互拆：装箱的是枚举，拆成 int 也取出它的值。</summary>
    private void UnboxEnum()
    {
        if (Find("System.Runtime.Serialization.SerializationInfo", "GetInt32") is not { } get || Find("System.Runtime.Serialization.SerializationInfo", "GetElement") is not { } element
            || Find("System.Type", "GetTypeFromHandle") is not { } handle || facts.Model.Types.FirstOrDefault(t => t.FullName == "System.Runtime.Serialization.IFormatterConverter")?.Methods.FirstOrDefault(m => m.Name == "ToInt32") is not { } convert) return;
        var enumeration = new DefinitionRef(facts.Model.Types.Single(t => t.FullName == "System.Runtime.Serialization.Formatters.Binary.InternalPrimitiveTypeE"), []);
        checks.Equal(Types.Int32, ManagedTypes.Underlying(enumeration), "样本枚举的底层类型是 int");
        // strict：装箱的必须正好是 int。最后两条执行不到，只为让输入里有装箱的枚举和 long。
        UnitBody Get(bool strict) => new(get, (b, il) =>
        {
            var (type, value) = (b.Local(Types.Corlib("System.Type")), b.Local(Types.Object));
            var (other, unbox) = (il.Create(OpCodes.Ldarg_0), il.Create(OpCodes.Ldloc, value));
            il.Emit(OpCodes.Ldarg_0);
            il.Emit(OpCodes.Ldarg_1);
            il.Emit(OpCodes.Ldloca, type);
            il.Emit(OpCodes.Call, b.Method(element));
            il.Emit(OpCodes.Stloc, value);
            il.Emit(OpCodes.Ldloc, type);
            il.Emit(OpCodes.Ldtoken, b.Type(Types.Int32));
            il.Emit(OpCodes.Call, b.Method(handle));
            il.Emit(OpCodes.Bne_Un, other);
            if (strict)
            {
                il.Emit(OpCodes.Ldloc, value);
                il.Emit(OpCodes.Brfalse, unbox);
                il.Emit(OpCodes.Ldloc, value);
                il.Emit(OpCodes.Isinst, b.Type(Types.Int32));
                il.Emit(OpCodes.Brtrue, unbox);
                il.Emit(OpCodes.Newobj, b.Method(new(Types.Corlib("System.InvalidCastException").Definition.Methods.First(m => m is { Name: ".ctor", Parameters.Count: 0 }), [], [])));
                il.Emit(OpCodes.Throw);
            }
            il.Append(unbox);
            il.Emit(OpCodes.Unbox_Any, b.Type(Types.Int32));
            il.Emit(OpCodes.Ret);
            il.Append(other);
            il.Emit(OpCodes.Ldfld, b.Field(new(get.Method.Owner.Fields.Single(f => f.Name == "m_converter"), get.DeclaringType)));
            il.Emit(OpCodes.Ldloc, value);
            il.Emit(OpCodes.Callvirt, b.Method(new(convert, [], [])));
            il.Emit(OpCodes.Ret);
            il.Emit(OpCodes.Unbox_Any, b.Type(enumeration));
            il.Emit(OpCodes.Unbox_Any, b.Type(Types.Corlib("System.Int64")));
        });
        // 要同时碰上“类型是 int”和“装的是枚举”，多跑几组。
        foreach (var strict in new[] { false, true })
        {
            var outcome = judge.Run(Get(strict), cases: 512);
            checks.True(outcome.Verdict == (strict ? ExecutionVerdict.Mismatch : ExecutionVerdict.Verified), $"unbox.any 把装箱的枚举拆成底层类型{(strict ? "，只认类型正好相同的，应当不一致" : "，写对时应当一致")}：{outcome.Verdict.Label()} {outcome.Matches}/{outcome.TotalCases} {outcome.Detail}");
        }
    }

    /// <summary>装箱的值是 object、ValueType 和它实现的接口的实例，不是别的类型的；isinst 与原生的类型检查 helper 用同一个判断，不能把它当成什么都不是。</summary>
    private void BoxedInstances()
    {
        var vehicle = Types.CorlibMethod("System.String", "get_Length")!;
        foreach (var (target, expected) in new[] { ("System.Object", true), ("System.ValueType", true), ("System.IComparable", true), ("System.Int32", true), ("System.String", false), ("System.Int64", false), ("System.Enum", false) })
        {
            var type = Types.Corlib(target);
            var body = new UnitBody(vehicle, (b, il) =>
            {
                il.Emit(OpCodes.Ldc_I4_1);
                il.Emit(OpCodes.Box, b.Type(Types.Int32));
                il.Emit(OpCodes.Isinst, b.Type(type));
                il.Emit(OpCodes.Ldnull);
                il.Emit(OpCodes.Cgt_Un);
                il.Emit(OpCodes.Ret);
            });
            var world = new World(index, 0, new Hints([], []), null);
            checks.Equal($"return 0x{(expected ? 1 : 0)}", new CilInterpreter(body.Model(), index).Run(world, body.Definition, vehicle, [StackValue.O(world.String("abc"))]).Result, $"装箱的 int 是不是 {target}");
        }
        checks.True(index.IsInstance(Types.String, Types.Object) && !index.IsInstance(Types.Object, Types.String), "引用类型照旧");
        DefinitionRef Nullable(TypeRef of) => new(Types.Corlib("System.Nullable").Definition, [of]);
        checks.True(index.IsInstance(Types.Int32, Nullable(Types.Int32)) && !index.IsInstance(Types.Int32, Nullable(Types.Corlib("System.Int64"))) && !index.IsInstance(Types.String, Nullable(Types.Int32)),
            "装箱的 int 是 Nullable<int> 的实例，不是 Nullable<long> 的");
    }

    /// <summary>装箱输入：凡是装箱值放得进去的声明类型都要有，不只是 object。</summary>
    private void BoxedInputs()
    {
        var vehicle = Types.CorlibMethod("System.String", "get_Length")!;
        CilInterpreter Interpreter(int added, out Mono.Cecil.MethodDefinition definition)
        {
            var body = new UnitBody(vehicle, (b, il) =>
            {
                il.Emit(OpCodes.Ldarg_0);
                il.Emit(OpCodes.Unbox_Any, b.Type(Types.Int32));
                il.Emit(OpCodes.Ldc_I4, added);
                il.Emit(OpCodes.Add);
                il.Emit(OpCodes.Ret);
            });
            definition = body.Definition;
            return new(body.Model(), index);
        }
        foreach (var declared in new[] { "System.Object", "System.ValueType", "System.IComparable" })
        {
            var differs = 0;
            for (var seed = 0; seed < 32; seed++)
            {
                string? Run(int added)
                {
                    var world = new World(index, seed, new Hints([], []) { Boxed = [Types.Int32] }, null);
                    return Interpreter(added, out var definition).Run(world, definition, vehicle, [StackValue.O(world.Value(Types.Corlib(declared), "arg0", 0))]).Result;
                }
                if (Run(1) != Run(2)) differs++;
            }
            checks.True(differs >= 8, $"形参是 {declared}，拆箱后加一与加二应当看得出不同：{differs}/32");
        }
        var nullable = new DefinitionRef(Types.Corlib("System.Nullable").Definition, [Types.Int32]);
        var both = new UnitBody(vehicle, (b, il) =>
        {
            il.Emit(OpCodes.Unbox_Any, b.Type(nullable));
            il.Emit(OpCodes.Unbox_Any, b.Type(Types.Int32));
        });
        checks.True(ExecutionCheck.HintsOf(both.Definition, both.Model()).Boxed is [var only] && only.Equals(Types.Int32), "没有装箱的 Nullable，装的是里面的值");
    }

    /// <summary>先用 isinst 判断、再用 unbox 取值的写法：要有装着这个类型的对象，拆箱之后写错了才看得出来。</summary>
    private void TestedThenUnboxed()
    {
        if (Find("System.Int32", "Equals", m => m.Parameters is [{ Type: DefinitionRef { Definition.FullName: "System.Object" } }]) is not { } equals) return;
        UnitBody Body(int added) => new(equals, (b, il) =>
        {
            var differs = il.Create(OpCodes.Ldc_I4_0);
            il.Emit(OpCodes.Ldarg_1);
            il.Emit(OpCodes.Isinst, b.Type(Types.Int32));
            il.Emit(OpCodes.Brfalse, differs);
            il.Emit(OpCodes.Ldarg_0);
            il.Emit(OpCodes.Ldind_I4);
            il.Emit(OpCodes.Ldarg_1);
            il.Emit(OpCodes.Unbox, b.Type(Types.Int32));
            il.Emit(OpCodes.Ldind_I4);
            il.Emit(OpCodes.Ldc_I4, added);
            il.Emit(OpCodes.Add);
            il.Emit(OpCodes.Ceq);
            il.Emit(OpCodes.Ret);
            il.Append(differs);
            il.Emit(OpCodes.Ret);
        });
        Right(Body(0), "先判断类型再拆箱");
        Wrong(Body(1), "先判断类型再拆箱，拆出来的值多加了一");
    }

    /// <summary>引用加偏移不能越出 CIL 自己的局部变量：写到外面再读回来，两侧看上去相同，也不能算一致。</summary>
    private void LocalStorage()
    {
        var length = Types.CorlibMethod("System.String", "get_Length")!;
        var nowhere = judge.Run(new UnitBody(length, (b, il) =>
        {
            void At()
            {
                il.Emit(OpCodes.Ldc_I4, 0x4000);
                il.Emit(OpCodes.Conv_U);
            }
            At();
            il.Emit(OpCodes.Ldarg_0);
            il.Emit(OpCodes.Ldfld, b.Field(new(Types.String.Definition.Fields.Single(f => !f.IsStatic && f.Type.Equals(Types.Int32)), Types.String)));
            il.Emit(OpCodes.Stind_I4);
            At();
            il.Emit(OpCodes.Ldind_I4);
            il.Emit(OpCodes.Ret);
        }));
        checks.True(nowhere.Verdict == ExecutionVerdict.NotCheckable, $"写到没有内容的地址再读回，应当不下结论：{nowhere.Verdict.Label()} {nowhere.Matches}/{nowhere.TotalCases}");
        UnitBody Through(int offset, bool unsafely) => new(length, (b, il) =>
        {
            var (value, next) = (b.Local(Types.Corlib("System.UInt64")), b.Local(Types.Corlib("System.UInt64")));
            void At()
            {
                il.Emit(OpCodes.Ldloca, value);
                il.Emit(OpCodes.Ldc_I4, offset);
                if (unsafely) il.Emit(OpCodes.Call, b.Method(new(Types.Corlib("System.Runtime.CompilerServices.Unsafe").Definition.Methods.First(m => UnsafeMembers.Shape(m) == "AddByteOffset(&i)" && m.Parameters[1].Type.Equals(Types.Corlib("System.IntPtr"))), [], [Types.Corlib("System.UInt64")])));
                else il.Emit(OpCodes.Add);
            }
            il.Emit(OpCodes.Ldloca, next);
            il.Emit(OpCodes.Pop);
            At();
            il.Emit(OpCodes.Ldarg_0);
            il.Emit(OpCodes.Ldfld, b.Field(new(Types.String.Definition.Fields.Single(f => !f.IsStatic && f.Type.Equals(Types.Int32)), Types.String)));
            il.Emit(OpCodes.Stind_I4);
            At();
            il.Emit(OpCodes.Ldind_I4);
            il.Emit(OpCodes.Ret);
        });
        foreach (var unsafely in new[] { false, true })
        {
            Right(Through(4, unsafely), "写到局部变量里面再读回");
            foreach (var offset in new[] { 6, 8, 16, 32, 64, -4, -16, -32, -64 })
            {
                var outcome = judge.Run(Through(offset, unsafely));
                checks.True(outcome.Verdict == ExecutionVerdict.NotCheckable, $"写到局部变量之外（偏移 {offset}）再读回，应当不下结论：{outcome.Verdict.Label()} {outcome.Matches}/{outcome.TotalCases} {outcome.Detail}");
            }
        }
    }

    /// <summary>
    /// 0/0 和负数开平方得到的 NaN 用目标机器的默认 NaN：写进内存后要与原生逐字节相同，两种机器差一个符号位。输入里的 NaN 原样传播。
    /// </summary>
    private void ComputedNaN()
    {
        var vehicle = Types.CorlibMethod("System.String", "get_Length")!;
        var squareRoot = new MethodRef(Types.Corlib("System.Math").Definition.Methods.Single(m => m.Name == "Sqrt"), [], []);
        string? Stored(Architecture architecture, Action<UnitBody, ILProcessor> compute)
        {
            var body = new UnitBody(vehicle, (b, il) =>
            {
                var value = b.Local(Types.Corlib("System.Single"));
                compute(b, il);
                il.Emit(OpCodes.Conv_R4);
                il.Emit(OpCodes.Stloc, value);
                il.Emit(OpCodes.Ldloca, value);
                il.Emit(OpCodes.Ldind_I4);
                il.Emit(OpCodes.Ret);
            });
            var world = new World(index, 0, new Hints([], []), null);
            var interpreter = new CilInterpreter(body.Model(), index) { DefaultNaN = NativePlatformFactory.DefaultNaN(architecture) };
            return interpreter.Run(world, body.Definition, vehicle, [StackValue.O(world.String("abc"))]).Result;
        }
        void Divide(ILProcessor il, float left, float right)
        {
            il.Emit(OpCodes.Ldc_R4, left);
            il.Emit(OpCodes.Ldc_R4, right);
            il.Emit(OpCodes.Div);
        }
        foreach (var (architecture, expected) in new[] { (Architecture.Arm64, "return 0x7fc00000"), (Architecture.X64, "return 0xffc00000") })
        {
            checks.Equal(expected, Stored(architecture, (_, il) => Divide(il, 0, 0)), $"{architecture} 上的 0/0");
            checks.Equal(expected, Stored(architecture, (b, il) =>
            {
                il.Emit(OpCodes.Ldc_R8, -1.0);
                il.Emit(OpCodes.Call, b.Method(squareRoot));
            }), $"{architecture} 上的负数开平方");
            checks.Equal("return 0xffc00123", Stored(architecture, (_, il) => Divide(il, BitConverter.UInt32BitsToSingle(0xffc00123), 1)), $"{architecture} 上输入的 NaN 原样传播");
        }
    }

    /// <summary>
    /// 原生调用的是没有登记的副本，CIL 写成登记的方法，又没有它的方法体可以进入：拿登记的机器码核对身份。
    /// 写成别的方法、实参写错，都仍要看得出来。样本的副本里有内存屏障或别的调用，漏了核对就一定对不上。
    /// </summary>
    private void Unidentified()
    {
        var comparer = new DefinitionRef(Types.Corlib("System.Collections.Generic.EqualityComparer").Definition, [Types.Object]);
        var entry = facts.Registrations.Entries.FirstOrDefault(e => e.Address != 0 && e.Method is { Method: { Name: "IndexOfImpl", Owner.FullName: "System.Array" }, MethodArguments: [var element] } && element.Equals(Types.Object));
        checks.True(entry is not null, "映像里有样本方法 Array.IndexOfImpl<object>");
        if (entry?.Method is { } indexOf)
        {
            MethodRef Member(string name) => new(comparer.Definition.Methods.Single(m => m.Name == name), comparer.Arguments, []);
            UnitBody IndexOf(string source) => new(indexOf, (b, il) =>
            {
                il.Emit(OpCodes.Call, b.Method(Member(source)));
                foreach (var parameter in b.Definition.Parameters) il.Emit(OpCodes.Ldarg, parameter);
                il.Emit(OpCodes.Callvirt, b.Method(Member("IndexOf")));
                il.Emit(OpCodes.Ret);
            });
            Right(IndexOf("get_Default"), "调用没有登记的副本", entry.Address, covered: false);
            Wrong(IndexOf("CreateComparer"), "副本写成了另一个方法", entry.Address);
        }
        if (Find("System.IO.StreamWriter", "Write", m => m.Parameters is [{ Type: ArrayRef }]) is { } write && Find("System.IO.StreamWriter", "WriteSpan") is { } span)
        {
            var text = (DefinitionRef)span.Method.Parameters[0].Type;
            var convert = new MethodRef(text.Definition.Methods.Single(m => m.Name == "op_Implicit" && m.Parameters is [{ Type: ArrayRef }]), text.Arguments, []);
            UnitBody Write(MethodRef target, int newLine) => new(write, (b, il) =>
            {
                il.Emit(OpCodes.Ldarg_0);
                il.Emit(OpCodes.Ldarg_1);
                il.Emit(OpCodes.Call, b.Method(convert));
                if (target == span) il.Emit(OpCodes.Ldc_I4, newLine);
                else il.Emit(OpCodes.Pop);
                il.Emit(OpCodes.Call, b.Method(target));
                if (target != span) il.Emit(OpCodes.Pop);
                il.Emit(OpCodes.Ret);
            });
            // 事件、内存、返回都相同，但有的基本块没有走到：不能算全部一致。
            var limited = judge.Run(Write(span, 0), extra: 96);
            checks.True(limited.Verdict == ExecutionVerdict.Partial && limited.Matches == limited.TotalCases && limited.Detail.Contains("没有证明是同一个方法"), $"副本认对了，没有走全，应当是部分一致：{limited.Verdict.Label()} {limited.Detail}");
            Wrong(Write(span, 1), "副本认对了，实参写错");
            // 只有接收者一个实参，与副本收到的相同：只有执行两份机器码才看得出不是同一个方法。
            if (Find("System.IO.StreamWriter", "get_LeaveOpen") is { } other) Wrong(Write(other, 0), "副本写成了实参看不出差别的另一个方法");
        }
    }

    /// <summary>
    /// 每次执行开始时堆是空的。前一次在堆上登记的填充要是留着，后一次同一地址上别的对象的真实字节会被当成填充，写错了也看不出来；
    /// 前一次写过的内容留着，读到没有分配的地方就会读出东西。
    /// </summary>
    private void CleanHeap()
    {
        var world = new World(index, 0, new Hints([], []), null);
        int Hidden() => Enumerable.Range(0, 64).Count(i => !world.Observable(World.HeapBase + (ulong)i));
        void Fill() => world.RegisterObject(World.HeapBase, new DefinitionRef(Types.Corlib("System.Nullable").Definition, [Types.Int32]));
        var length = Types.CorlibMethod("System.String", "get_Length")!;
        Fill();
        checks.True(Hidden() > 0, "可空的 int 有填充字节");
        judge.Native(length, world);
        checks.Equal(0, Hidden(), "再执行一次原生之前，堆上登记的填充要去掉");
        Fill();
        var body = new UnitBody(length, (_, il) => { il.Emit(OpCodes.Ldc_I4_0); il.Emit(OpCodes.Ret); });
        new CilInterpreter(body.Model(), index).Run(world, body.Definition, length, [StackValue.O(world.String("abc"))]);
        checks.Equal(0, Hidden(), "解释 CIL 之前也一样");
        if (Find("System.Text.StringBuilder", ".ctor", m => m.Parameters.Count == 0) is not { } create) return;
        byte[] Heap(NativeSide side) { var bytes = new byte[0x100]; side.Read(World.HeapBase, bytes); return bytes; }
        checks.True(Heap(judge.Native(create, new World(index, 0, new Hints([], []), null))).Any(b => b != 0), "构造函数在堆上分配了数组");
        checks.True(Heap(judge.Native(length, new World(index, 0, new Hints([], []), null))).All(b => b == 0), "再执行别的方法时，堆上没有上一次的内容");
    }

    /// <summary>
    /// 构造函数里又分配了一个对象，外层对象到存进字段时才第一次用到：原生先记里面的、后记外面的。CIL 进入构造函数时也要这样记，没进入时照旧。
    /// 样本里的构造函数没有内联，把它当成没有登记，原生就照机器码走进去，与内联的一样。
    /// </summary>
    private void InnerAllocation()
    {
        const string Lifetime = "System.Runtime.Remoting.Lifetime.";
        if (Find(Lifetime + "LifetimeServices", ".cctor") is not { } services || Find(Lifetime + "LeaseManager", ".ctor") is not { } manager
            || Find("System.Collections.ArrayList", ".ctor", m => m.Parameters.Count == 0) is not { } list || Find("System.TimeSpan", "FromSeconds") is not { } seconds || Find("System.TimeSpan", "FromMinutes") is not { } minutes) return;
        var initialize = Types.CorlibMethod("System.Runtime.CompilerServices.RuntimeHelpers", "RunClassConstructor", Types.RuntimeTypeHandle)!;
        static FieldRef Field(MethodRef method, string name) => new(method.Method.Owner.Fields.Single(f => f.Name == name), method.DeclaringType);
        UnitBody Body(bool baseFirst) => new(services, (b, il) =>
        {
            il.Emit(OpCodes.Newobj, b.Method(manager));
            il.Emit(OpCodes.Stsfld, b.Field(Field(services, "_leaseManager")));
            // 值类型的静态方法不触发静态构造，机器码里另有一次显式的初始化。
            il.Emit(OpCodes.Ldtoken, b.Type(seconds.DeclaringType));
            il.Emit(OpCodes.Call, b.Method(initialize));
            foreach (var (method, value, field) in new[] { (seconds, 10.0, "_leaseManagerPollTime"), (minutes, 5.0, "_leaseTime"), (minutes, 2.0, "_renewOnCallTime"), (minutes, 2.0, "_sponsorshipTimeout") })
            {
                il.Emit(OpCodes.Ldc_R8, value);
                il.Emit(OpCodes.Call, b.Method(method));
                il.Emit(OpCodes.Stsfld, b.Field(Field(services, field)));
            }
            il.Emit(OpCodes.Ret);
            var inner = b.Publish(b.Method(manager));
            void Base()
            {
                inner.Emit(OpCodes.Ldarg_0);
                inner.Emit(OpCodes.Call, b.Method(Types.CorlibMethod("System.Object", ".ctor")!));
            }
            if (baseFirst) Base();
            inner.Emit(OpCodes.Ldarg_0);
            inner.Emit(OpCodes.Newobj, b.Method(list));
            inner.Emit(OpCodes.Stfld, b.Field(Field(manager, "_objects")));
            if (!baseFirst) Base();
            inner.Emit(OpCodes.Ret);
        });
        Right(Body(false), "没有进入构造函数时，分配照旧记在调用它之前");
        var walked = judge.Unregistered(manager);
        var right = walked.Run(Body(false));
        checks.True(right.Verdict == ExecutionVerdict.Verified, $"原生走进构造函数，里面的分配记在外层对象之前，应当一致：{right.Verdict.Label()} {right.Matches}/{right.TotalCases} {right.Detail}");
        var wrong = walked.Run(Body(true));
        checks.True(wrong.Verdict == ExecutionVerdict.Mismatch && wrong.Matches == 0, $"先把外层对象交给基类构造函数，再分配里面的，次序变了，应当不一致：{wrong.Verdict.Label()} {wrong.Matches}/{wrong.TotalCases} {wrong.Detail}");
    }

    /// <summary>
    /// 委托的构造函数没有 CIL 方法体，原生又可能把它展开在调用方里：首差落在这次构造上时执行它登记的机器码，字段逐个比较。
    /// 样本里的构造函数没有内联，把它当成没有登记，原生就照机器码走进去。
    /// </summary>
    private void DelegateConstruction()
    {
        const string Console = "System.Console.WindowsConsole";
        if (Find(Console, ".cctor") is not { } create || Find(Console + ".WindowsCancelHandler", ".ctor") is not { } constructor || Find(Console, "DoWindowsConsoleCancelEvent") is not { } handler
            || create.Method.Owner.Methods.FirstOrDefault(m => m.IsStatic && m != handler.Method && m != create.Method && m.Address != 0) is not { } another) return;
        FieldRef Field(string name) => new(create.Method.Owner.Fields.Single(f => f.Name == name), create.DeclaringType);
        UnitBody Body(MethodRef bound) => new(create, (b, il) =>
        {
            il.Emit(OpCodes.Ldc_I4_0);
            il.Emit(OpCodes.Stsfld, b.Field(Field("ctrlHandlerAdded")));
            il.Emit(OpCodes.Ldnull);
            il.Emit(OpCodes.Ldftn, b.Method(bound));
            il.Emit(OpCodes.Newobj, b.Method(constructor));
            il.Emit(OpCodes.Stsfld, b.Field(Field("cancelHandler")));
            il.Emit(OpCodes.Ret);
        });
        Right(Body(handler), "委托的构造函数是一次调用");
        var walked = judge.Unregistered(constructor);
        var right = walked.Run(Body(handler));
        checks.True(right.Verdict == ExecutionVerdict.Verified, $"原生走进委托的构造函数，各字段写得一样，应当一致：{right.Verdict.Label()} {right.Matches}/{right.TotalCases} {right.Detail}");
        var wrong = walked.Run(Body(new(another, [], [])));
        checks.True(wrong.Verdict == ExecutionVerdict.Mismatch && wrong.Matches == 0, $"绑定的是另一个方法，应当不一致：{wrong.Verdict.Label()} {wrong.Matches}/{wrong.TotalCases} {wrong.Detail}");
    }

    /// <summary>
    /// 分配到第一次用到之间的屏障，与这次分配没有可观察的先后：写在构造函数里还是写在 newobj 前面都一致。
    /// 屏障与对象里的写入仍有先后，挪到写入之后就是不一致。
    /// </summary>
    private void BarrierBeforeUse()
    {
        const string Task = "System.Threading.Tasks.Task";
        if (Find(Task + ".<>c", "<.cctor>b__271_0") is not { } create || Find(Task + ".ContingentProperties", ".ctor") is not { } constructor || Find("System.Threading.Thread", "MemoryBarrier") is not { } barrier) return;
        var countdown = new FieldRef(constructor.Method.Owner.Fields.Single(f => f.Name == "m_completionCountdown"), constructor.DeclaringType);
        UnitBody Body(int place) => new(create, (b, il) =>
        {
            void Barrier(ILProcessor at, int here) { if (place == here) at.Emit(OpCodes.Call, b.Method(barrier)); }
            Barrier(il, 0);
            il.Emit(OpCodes.Newobj, b.Method(constructor));
            Barrier(il, 3);
            il.Emit(OpCodes.Ret);
            var inner = b.Publish(b.Method(constructor));
            Barrier(inner, 1);
            inner.Emit(OpCodes.Ldarg_0);
            inner.Emit(OpCodes.Ldc_I4_1);
            inner.Emit(OpCodes.Stfld, b.Field(countdown));
            Barrier(inner, 2);
            inner.Emit(OpCodes.Ldarg_0);
            inner.Emit(OpCodes.Call, b.Method(Types.CorlibMethod("System.Object", ".ctor")!));
            inner.Emit(OpCodes.Ret);
        });
        Right(Body(1), "屏障在构造函数里、写入之前");
        Right(Body(0), "屏障在分配之前");
        Wrong(Body(2), "屏障挪到写入之后");
        Wrong(Body(3), "屏障挪到构造之后");
        Wrong(Body(4), "没有屏障");
    }

    /// <summary>异常的无参构造不记事件。它的入口上还折叠着别的异常带参数的构造函数、又排在前面时，照样认得出是哪一个。</summary>
    private void FoldedException()
    {
        if (Find("System.Reflection.MemberInfo", "get_MetadataToken") is not { } tested || Find("System.InvalidOperationException", ".ctor", m => m.Parameters.Count == 0) is not { } plain
            || Find("System.ArgumentException", ".ctor", m => m.Parameters.Count == 1) is not { } other || Find("System.InvalidCastException", ".ctor", m => m.Parameters.Count == 0) is not { } another) return;
        UnitBody Body(MethodRef constructor) => new(tested, (b, il) =>
        {
            il.Emit(OpCodes.Newobj, b.Method(constructor));
            il.Emit(OpCodes.Throw);
        });
        Right(Body(plain), "抛出无参构造的异常");
        var folded = judge.Folded(plain, other, first: true);
        var right = folded.Run(Body(plain));
        checks.True(right.Verdict == ExecutionVerdict.Verified, $"入口上还有别的异常带参数的构造函数，应当一致：{right.Verdict.Label()} {right.Matches}/{right.TotalCases} {right.Detail}");
        var wrong = folded.Run(Body(another));
        checks.True(wrong.Verdict == ExecutionVerdict.Mismatch, $"抛出的是另一种异常，应当不一致：{wrong.Verdict.Label()} {wrong.Matches}/{wrong.TotalCases} {wrong.Detail}");
    }

    /// <summary>
    /// 数组下标越界由运行时直接抛出。CIL 自己判断、再调用库里专门抛这种异常的方法，产物里没有它的方法体：机器码说明它只做这一件事时是同一回事。
    /// 判断写错、抛的是带消息的别的异常、调用的方法并不抛出，或者会返回、只是这一次的实参让它抛出时仍是不一致。
    /// </summary>
    private void RaisedByLibrary()
    {
        const string Helper = "System.ThrowHelper";
        if (Find("System.ParamsArray", "GetAtSlow") is not { } tested || Find(Helper, "ThrowIndexOutOfRangeException", m => m.Parameters.Count == 0) is not { } raise
            || Find(Helper, "CreateIndexOutOfRangeException", m => m.Parameters.Count == 0) is not { } create || Find(Helper, "ThrowArgumentException_DestinationTooShort", m => m.Parameters.Count == 0) is not { } other) return;
        FieldRef Part(string name) => new(tested.Method.Owner.Fields.Single(f => f.Name == name), tested.DeclaringType);
        UnitBody Body(MethodRef thrower, bool inverted = false, MethodRef? onNull = null) => new(tested, (b, il) =>
        {
            var (values, index) = (b.Local(new ArrayRef(Types.Object, 1)), b.Local(Types.Int32));
            foreach (var (at, name) in new[] { (1, "_arg1"), (2, "_arg2") })
            {
                var next = il.Create(OpCodes.Nop);
                il.Emit(OpCodes.Ldarg_1);
                il.Emit(OpCodes.Ldc_I4, at);
                il.Emit(OpCodes.Bne_Un, next);
                il.Emit(OpCodes.Ldarg_0);
                il.Emit(OpCodes.Ldfld, b.Field(Part(name)));
                il.Emit(OpCodes.Ret);
                il.Append(next);
            }
            var inside = il.Create(OpCodes.Ldloc, values);
            il.Emit(OpCodes.Ldarg_0);
            il.Emit(OpCodes.Ldfld, b.Field(Part("_args")));
            il.Emit(OpCodes.Stloc, values);
            il.Emit(OpCodes.Ldarg_1);
            il.Emit(OpCodes.Stloc, index);
            if (onNull is not null)
            {
                var present = il.Create(OpCodes.Nop);
                il.Emit(OpCodes.Ldloc, values);
                il.Emit(OpCodes.Brtrue, present);
                il.Emit(OpCodes.Ldloca, b.Local(tested.DeclaringType));
                il.Emit(OpCodes.Ldnull);
                il.Emit(OpCodes.Call, b.Method(onNull));
                il.Append(present);
            }
            il.Emit(OpCodes.Ldloc, index);
            il.Emit(OpCodes.Ldloc, values);
            il.Emit(OpCodes.Ldlen);
            il.Emit(OpCodes.Conv_I4);
            il.Emit(inverted ? OpCodes.Bge_Un : OpCodes.Blt_Un, inside);
            il.Emit(OpCodes.Call, b.Method(thrower));
            if (!ManagedTypes.IsVoid(thrower.Method.ReturnType)) il.Emit(OpCodes.Pop);
            il.Append(inside);
            il.Emit(OpCodes.Ldloc, index);
            il.Emit(OpCodes.Ldelem_Ref);
            il.Emit(OpCodes.Ret);
        });
        Right(Body(raise), "运行时抛出的越界写成调用只抛这种异常的库方法");
        Wrong(Body(raise, inverted: true), "判断写反了");
        Wrong(Body(create), "调用的方法只造出异常、并不抛出");
        Wrong(Body(other), "调用的方法抛的是另一种带消息的异常");
        if (Find("System.ParamsArray", ".ctor", m => m.Parameters is [{ Type: ArrayRef }]) is { } fill) Wrong(Body(raise, onNull: fill), "调用的方法会返回，只是空引用让它抛出");
    }

    /// <summary>
    /// 取 Span 首元素的引用与普通方法折叠在一个入口上，原生调用了它。CIL 在同一处按契约取出同一个引用，说的是同一件事；
    /// 直接读字段得到同一个引用，就是少写了一次调用，结果相同也不一致。
    /// </summary>
    private void FoldedIntrinsic()
    {
        var compare = facts.Model.Types.Where(t => t.FullName == "System.String").SelectMany(t => t.Methods).FirstOrDefault(m => m is { Name: "CompareOrdinal", Parameters: [{ Type: DefinitionRef { Definition.Name: "ReadOnlySpan`1" or "ReadOnlySpan" } }, _], Address: not 0 });
        var sequence = facts.Model.Types.Where(t => t.FullName == "System.SpanHelpers").SelectMany(t => t.Methods).FirstOrDefault(m => m is { Name: "SequenceCompareTo", GenericParameters.Count: 0 } && m.Parameters is [{ Type: ByRefRef { Element: var element } }, ..] && element.Equals(Types.Char));
        checks.True(compare is not null && sequence is not null, "映像里有样本方法 String.CompareOrdinal");
        if (compare is null || sequence is null || Find("System.Threading.Tasks.Task", "get_Options") is not { } ordinary) return;
        var span = (DefinitionRef)compare.Parameters[0].Type;
        var get = facts.Registrations.Entries.FirstOrDefault(e => e.Address != 0 && e.Method is { Method: { Name: "GetReference", Owner.FullName: "System.Runtime.InteropServices.MemoryMarshal" } m } method && method.Concrete(m.Parameters[0].Type).Equals(span))?.Method;
        checks.True(get is not null, "映像里有取字符 Span 首元素引用的实例");
        if (get is null) return;
        FieldRef Part(string name) => new(span.Definition.Fields.Single(f => f.Name == name), span);
        var reference = (DefinitionRef)Part("_pointer").Field.Type.Substitute(span.Arguments, []);
        var value = new MethodRef(reference.Definition.Methods.Single(m => m.Name == "get_Value"), reference.Arguments, []);
        var held = new FieldRef(reference.Definition.Fields.Single(f => !f.IsStatic), reference);
        // 每一路依次取几次引用：G 是 GetReference，V 是 ByReference.Value，F 是直接读里面的字段，后面的数字是第几个实参。
        UnitBody Compare(params string[] ways) => new(new(compare, [], []), (b, il) =>
        {
            for (var i = 0; i < 2; i++)
            {
                for (var at = 0; at < ways[i].Length; at += 2)
                {
                    if (at > 0) il.Emit(OpCodes.Pop);
                    var span = b.Definition.Parameters[ways[i][at + 1] - '0'];
                    if (ways[i][at] == 'G')
                    {
                        il.Emit(OpCodes.Ldarg, span);
                        il.Emit(OpCodes.Call, b.Method(get));
                        continue;
                    }
                    il.Emit(OpCodes.Ldarga, span);
                    il.Emit(OpCodes.Ldflda, b.Field(Part("_pointer")));
                    if (ways[i][at] == 'V') il.Emit(OpCodes.Call, b.Method(value));
                    else il.Emit(OpCodes.Ldfld, b.Field(held));
                }
                il.Emit(OpCodes.Ldarga, b.Definition.Parameters[i]);
                il.Emit(OpCodes.Ldfld, b.Field(Part("_length")));
            }
            il.Emit(OpCodes.Call, b.Method(new MethodRef(sequence, [], [])));
            il.Emit(OpCodes.Ret);
        });
        Right(Compare("G0", "G1"), "入口上只有内建时照机器码走");
        var folded = judge.Folded(get, ordinary);
        void Expect(ExecutionVerdict verdict, string what, params string[] ways)
        {
            var outcome = folded.Run(Compare(ways), extra: 96);
            // 少算一次的，每一组输入都要看出来：两个 Span 指着同一处时，算过一次也不能抵两次调用。
            checks.True(outcome.Verdict == verdict && (ways.Sum(w => w.Count(c => c is 'G' or 'V')) == 2 || outcome.Matches == 0), $"折叠的入口上还有普通方法，{what}，应当{(verdict == ExecutionVerdict.Verified ? "一致" : "不一致")}：{outcome.Verdict.Label()} {outcome.Matches}/{outcome.TotalCases} {outcome.Detail}");
        }
        Expect(ExecutionVerdict.Verified, "两处都写成取首元素的引用", "G0", "G1");
        Expect(ExecutionVerdict.Verified, "写成取里面 ByReference 的值，算的是同一个引用", "V0", "V1");
        Expect(ExecutionVerdict.Mismatch, "都直接读字段，少了两次调用", "F0", "F1");
        Expect(ExecutionVerdict.Mismatch, "第二处直接读字段，少了一次调用", "G0", "F1");
        Expect(ExecutionVerdict.Mismatch, "第二处改成对第一个实参再取一次", "G0", "G0F1");
    }

    /// <summary>
    /// 只转手调用另一个方法的包装与那个方法折叠在一起，返回类型却不同（枚举与整数）：两侧的调用事件相同，返回的值按类型给出，就不同了。
    /// 分歧在调用上，进入包装的方法体就能看出是同一次调用；包装没有方法体可以进入时仍是不一致。
    /// </summary>
    private void FoldedForwarder()
    {
        const string Info = "System.Reflection.MonoMethodInfo";
        if (Find("System.Reflection.RuntimeMethodInfo", "get_Attributes") is not { } attributes || Find(Info, "GetAttributes") is not { } wrapper) return;
        var inner = facts.Model.Types.Where(t => t.FullName == Info).SelectMany(t => t.Methods).FirstOrDefault(m => m.Name == "get_method_attributes");
        checks.True(inner is not null, "映像里有样本方法 get_method_attributes");
        if (inner is null) return;
        UnitBody Body(bool published) => new(attributes, (b, il) =>
        {
            il.Emit(OpCodes.Ldarg_0);
            il.Emit(OpCodes.Ldfld, b.Field(new(attributes.Method.Owner.Fields.Single(f => f.Name == "mhandle"), attributes.DeclaringType)));
            il.Emit(OpCodes.Call, b.Method(wrapper));
            il.Emit(OpCodes.Ret);
            if (!published) return;
            var forward = b.Publish(b.Method(wrapper));
            forward.Emit(OpCodes.Ldarg_0);
            forward.Emit(OpCodes.Call, b.Method(new MethodRef(inner, [], [])));
            forward.Emit(OpCodes.Ret);
        });
        var merged = judge.Merged(wrapper, new(inner, [], []));
        var right = merged.Run(Body(true));
        checks.True(right.Verdict == ExecutionVerdict.Verified, $"包装与里面的方法折叠在一起，进入包装的方法体，应当一致：{right.Verdict.Label()} {right.Matches}/{right.TotalCases} {right.Detail}");
        // 按别的实例执行、产物里没有包装的方法体：包装登记的机器码单独执行，头一个事件就是原生在这里的事件，说明是展开了，不下结论。
        var alone = judge.Run(Body(false), other: true);
        checks.True(alone.Verdict == ExecutionVerdict.NotCheckable && judge.Run(Body(false)).Verdict == ExecutionVerdict.Mismatch, $"原生展开了没有方法体的包装，按别的实例执行时不下结论，平时不一致：{alone.Verdict.Label()} {alone.Matches}/{alone.TotalCases} {alone.Detail}");
        var changed = judge.Run(new(attributes, (b, il) =>
        {
            il.Emit(OpCodes.Ldc_I4_7);
            il.Emit(OpCodes.Conv_I);
            il.Emit(OpCodes.Call, b.Method(wrapper));
            il.Emit(OpCodes.Ret);
        }), other: true);
        checks.True(changed.Verdict == ExecutionVerdict.Mismatch, $"实参写错时头一个事件不同，仍是不一致：{changed.Verdict.Label()} {changed.Matches}/{changed.TotalCases} {changed.Detail}");
        var wrong = merged.Run(Body(false));
        checks.True(wrong.Verdict == ExecutionVerdict.Mismatch, $"包装没有方法体可以进入，返回的值不同，应当不一致：{wrong.Verdict.Label()} {wrong.Matches}/{wrong.TotalCases} {wrong.Detail}");
    }

    /// <summary>
    /// 一串只转手调用下一个的方法，原生里压没了：首差逐层落在里面的调用上，一层层进入，到底才看得出一致。
    /// 层数到了上限时不下结论；最里面多做了一次调用时仍是不一致。
    /// </summary>
    private void ForwardingChain()
    {
        const string Info = "System.Reflection.MonoMethodInfo";
        if (Find("System.Reflection.RuntimeMethodInfo", "get_Attributes") is not { } attributes || Find(Info, "GetAttributes") is not { } wrapper
            || facts.Model.Types.Where(t => t.FullName == Info).SelectMany(t => t.Methods).FirstOrDefault(m => m.Name == "get_method_attributes") is not { } inner) return;
        const int Needed = CilInterpreter.MaxDepth + 2;
        var links = facts.Model.Types.Where(t => !t.IsValueType && t.GenericParameters.Count == 0 && !t.Methods.Any(m => m.Name == ".cctor")).SelectMany(t => t.Methods)
            .Where(m => m.IsStatic && m.Address != 0 && m.Parameters.Count == 0 && m.GenericParameters.Count == 0 && ManagedTypes.IsVoid(m.ReturnType)).Take(Needed).Select(m => new MethodRef(m, [], [])).ToArray();
        checks.True(links.Length == Needed, $"映像里有足够多的无参静态方法：{links.Length}");
        if (links.Length < Needed) return;
        var merged = judge.Merged(wrapper, new(inner, [], []));
        // 样本方法照 FoldedForwarder 写成一致的，前面加上 length 层转手的调用；extra 时最里面再调用一个没有方法体的。
        string Verdict(int length, bool extra) => merged.Run(new(attributes, (b, il) =>
        {
            if (length > 0) il.Emit(OpCodes.Call, b.Method(links[0]));
            il.Emit(OpCodes.Ldarg_0);
            il.Emit(OpCodes.Ldfld, b.Field(new(attributes.Method.Owner.Fields.Single(f => f.Name == "mhandle"), attributes.DeclaringType)));
            il.Emit(OpCodes.Call, b.Method(wrapper));
            il.Emit(OpCodes.Ret);
            var forward = b.Publish(b.Method(wrapper));
            forward.Emit(OpCodes.Ldarg_0);
            forward.Emit(OpCodes.Call, b.Method(new MethodRef(inner, [], [])));
            forward.Emit(OpCodes.Ret);
            for (var i = 0; i < length; i++)
            {
                var link = b.Publish(b.Method(links[i]));
                if (i + 1 < length || extra) link.Emit(OpCodes.Call, b.Method(links[i + 1]));
                link.Emit(OpCodes.Ret);
            }
        })).Verdict.Label();
        checks.Equal(ExecutionVerdict.Verified.Label(), Verdict(0, false), "没有这一串时一致");
        checks.Equal(ExecutionVerdict.Verified.Label(), Verdict(6, false), "转手六层，应当一致");
        checks.Equal(ExecutionVerdict.Verified.Label(), Verdict(CilInterpreter.MaxDepth, false), "正好到上限，应当一致");
        checks.Equal(ExecutionVerdict.NotCheckable.Label(), Verdict(CilInterpreter.MaxDepth + 1, false), "超过上限，不下结论");
        checks.Equal(ExecutionVerdict.Mismatch.Label(), Verdict(6, true), "最里面多调用了一次，应当不一致");
    }

    /// <summary>被调方完全不读的 ref 实参：原生代码不在那里放地址，寄存器里是残值。其余都一致时最高是部分一致；别的实参不同仍是不一致。</summary>
    private void UnreadReference()
    {
        const string Owner = "System.Reflection.RuntimeAssembly";
        MethodRef? Named(string first) => Find(Owner, "LoadWithPartialNameInternal", m => m.Parameters is [{ Type: var type }, _, { Type: ByRefRef }] && type.ToString().EndsWith(first, StringComparison.Ordinal));
        if (Named("AssemblyName") is not { } outer || Named("tring") is not { } inner || Find("System.Object", "ToString") is not { } text) return;
        var mark = ((ByRefRef)inner.Method.Parameters[2].Type).Element;
        ExecutionCheck.Outcome Outcome(bool evidence) => judge.Run(new(outer, (b, il) =>
        {
            var unread = b.Local(mark);
            il.Emit(OpCodes.Ldarg_0);
            il.Emit(OpCodes.Callvirt, b.Method(text));
            il.Emit(evidence ? OpCodes.Ldarg_1 : OpCodes.Ldnull);
            il.Emit(OpCodes.Ldloca, unread);
            il.Emit(OpCodes.Call, b.Method(inner));
            il.Emit(OpCodes.Ret);
        }));
        var loose = Outcome(true);
        checks.True(loose.Verdict == ExecutionVerdict.Partial && loose.Matches == loose.TotalCases && loose.Detail.Contains("被调方不读的 ref 实参两侧不同"),
            $"只有不读的 ref 实参不同，应当部分一致：{loose.Verdict.Label()} {loose.Matches}/{loose.TotalCases} {loose.Detail}");
        checks.Equal(ExecutionVerdict.Mismatch.Label(), Outcome(false).Verdict.Label(), "另一个实参也不同，应当不一致");
    }

    /// <summary>值类型实例方法的接收者也是按引用传的：机器码不读它时，给的是哪个变量不比较，另外记下来；读它的方法照常比较内容。</summary>
    private void UnreadReceiver()
    {
        const string Owner = "System.Runtime.CompilerServices.AsyncMethodBuilderCore";
        if (Find(Owner, "OutputAsyncCausalityEvents") is not { } ignores || Find(Owner, "GetCompletionAction") is not { } reads) return;
        var vehicle = Types.CorlibMethod("System.String", "get_Length")!;
        (string Event, string Given) Called(MethodRef callee, bool filled)
        {
            var body = new UnitBody(vehicle, (b, il) =>
            {
                var core = b.Local(callee.DeclaringType);
                if (filled)
                {
                    il.Emit(OpCodes.Ldloca, core);
                    il.Emit(OpCodes.Ldarg_0);
                    il.Emit(OpCodes.Stfld, b.Field(new(callee.Method.Owner.Fields.First(f => !f.IsStatic && ManagedTypes.IsReferenceType(f.Type)), callee.DeclaringType)));
                }
                il.Emit(OpCodes.Ldloca, core);
                foreach (var parameter in callee.Method.Parameters)
                    if (parameter.Type is ByRefRef { Element: var element }) il.Emit(OpCodes.Ldloca, b.Local(element));
                    else il.Emit(OpCodes.Ldnull);
                il.Emit(OpCodes.Call, b.Method(callee));
                if (!ManagedTypes.IsVoid(callee.Method.ReturnType)) il.Emit(OpCodes.Pop);
                il.Emit(OpCodes.Ldc_I4_0);
                il.Emit(OpCodes.Ret);
            });
            var world = new World(index, 0, new Hints([], []), null);
            var side = new CilInterpreter(body.Model(), index).Run(world, body.Definition, vehicle, [StackValue.O(world.String("abc"))]);
            return (side.Events.Select(e => e.Text).First(t => t.StartsWith("call", StringComparison.Ordinal)), string.Join('；', side.Unread));
        }
        var (empty, given) = (Called(ignores, false), Called(ignores, true));
        checks.True(empty.Event == given.Event && empty.Given.Length > 0 && empty.Given != given.Given, $"机器码不读接收者：调用事件相同，给的是什么另外记下：{empty} {given}");
        checks.True(Called(reads, false).Event != Called(reads, true).Event, "反例：机器码读接收者，内容不同就是不同的调用");
    }

    /// <summary>委托调用经 out 传出的值与普通调用一样合成：不写回的话，读到的是调用之前留在那个变量里的内容，两侧的变量各是各的。</summary>
    private void DelegateOutputs()
    {
        // 映像里没有带 out 形参的委托：拿一个只有引用形参的，把第二个形参当成 out。
        if (facts.Model.Types.FirstOrDefault(t => t.FullName == "System.AssemblyLoadEventHandler")?.Methods.FirstOrDefault(m => m.Name == "Invoke") is not { Parameters: [var sender, var taken] } invoke) { checks.True(false, "映像里有样本委托"); return; }
        var vehicle = Types.CorlibMethod("System.String", "get_Length")!;
        try
        {
            Declare(taken with { Type = new ByRefRef(taken.Type), Attributes = System.Reflection.ParameterAttributes.Out });
            var body = new UnitBody(vehicle, (b, il) =>
            {
                var result = b.Local(taken.Type);
                il.Emit(OpCodes.Ldarg_0);
                il.Emit(OpCodes.Ldnull);
                il.Emit(OpCodes.Ldloca, result);
                il.Emit(OpCodes.Callvirt, b.Method(new(invoke, [], [])));
                il.Emit(OpCodes.Ldloc, result);
                il.Emit(OpCodes.Ldnull);
                il.Emit(OpCodes.Cgt_Un);
                il.Emit(OpCodes.Ret);
            });
            // 各个种子合成的对象有空有不空，有一个不空就分得出写没写回。
            (string Expected, string? Actual)[] seen = [.. Enumerable.Range(0, 8).Select(seed =>
            {
                var world = new World(index, seed, new Hints([], []), null);
                var side = new CilInterpreter(body.Model(), index).Run(world, body.Definition, vehicle, [StackValue.O(world.Object(new DefinitionRef(invoke.Owner, []), "委托", 0))]);
                return ($"return 0x{(world.CallWriteBytes(0, 2, taken.Type).Any(x => x != 0) ? 1 : 0)}", side.Result);
            })];
            checks.True(seen.All(s => s.Expected == s.Actual) && seen.Any(s => s.Expected != "return 0x0"), $"委托的 out 实参读回合成的值：{string.Join("；", seen)}");
        }
        finally { Declare(taken); }
        // 模型是只读的，只在这里改一下形参的声明，用完放回去。
        void Declare(ParameterDef second) => typeof(MethodDef).GetProperty(nameof(MethodDef.Parameters))!.SetValue(invoke, new[] { sender, second });
    }

    /// <summary>newobj 字符串是对 CreateString 的调用：原生把它展开时，首差落在这里，同样进入它的方法体从头比较；没有发布的方法体时不进入。</summary>
    private void StringConstruction()
    {
        bool Arrays(MethodDef m) => m.Parameters is [{ Type: ArrayRef }, _, _];
        if (Find("System.String", "CreateString", Arrays) is not { } create || Find("System.String", "Ctor", Arrays) is not { } inner
            || Types.String.Definition.Methods.FirstOrDefault(m => m.Name == ".ctor" && Arrays(m)) is not { } constructor) return;
        var vehicle = Types.CorlibMethod("System.String", "get_Length")!;
        (bool Entered, string First) Built(bool published)
        {
            var body = new UnitBody(vehicle, (b, il) =>
            {
                il.Emit(OpCodes.Ldnull);
                il.Emit(OpCodes.Ldc_I4_1);
                il.Emit(OpCodes.Ldc_I4_2);
                il.Emit(OpCodes.Newobj, b.Method(new(constructor, [], [])));
                il.Emit(OpCodes.Pop);
                il.Emit(OpCodes.Ldc_I4_0);
                il.Emit(OpCodes.Ret);
                if (!published) return;
                var forward = b.Publish(b.Method(create));
                forward.Emit(OpCodes.Ldarg_1);
                forward.Emit(OpCodes.Ldarg_2);
                forward.Emit(OpCodes.Ldarg_3);
                forward.Emit(OpCodes.Call, b.Method(inner));
                forward.Emit(OpCodes.Ret);
            });
            var interpreter = new CilInterpreter(body.Model(), index);
            CilSide Run() { var world = new World(index, 0, new Hints([], []), null); return interpreter.Run(world, body.Definition, vehicle, [StackValue.O(world.String("abc"))]); }
            var first = Run();
            // 只看进不进得去：原生一侧没有事件。
            var entered = interpreter.Retry(first, new NativeSide(first.World, null!), 0, out _);
            return (entered, Run().Events[0].Text);
        }
        string At(MethodRef method) => $"call 0x{index.CodeAddress(method):x}(";
        check(Built(published: true) is (true, var walked) && walked.StartsWith(At(inner), StringComparison.Ordinal), "有方法体：进入以后看到的是里面的调用");
        check(Built(published: false) is (false, var kept) && kept.StartsWith(At(create), StringComparison.Ordinal), "反例：没有发布的方法体，仍是对它的调用");
        void check(bool condition, string message) => checks.True(condition, $"newobj 字符串：{message}");
    }

    /// <summary>约束到引用类型的虚调用，对象是装箱的值：按运行时类型分派，不触发它的类初始化。约束到这个值类型时是直接调用，照规则触发。</summary>
    private void ConstrainedDispatch()
    {
        var hash = Types.CorlibMethod("System.Object", "GetHashCode")!;
        var vehicle = Types.CorlibMethod("System.String", "get_Length")!;
        var sample = Types.CorlibDefinition("System.HashCode")?.Methods.FirstOrDefault(m => m is { Name: "GetHashCode", Parameters.Count: 0 });
        checks.True(sample is not null, "映像里有样本方法 System.HashCode.GetHashCode");
        if (sample is null) return;
        var type = new DefinitionRef(sample.Owner, []);
        CilSide Call(World world, TypeRef constraint, ulong argument)
        {
            var body = new UnitBody(vehicle, (b, il) =>
            {
                il.Emit(OpCodes.Ldarg_0);
                if (ManagedTypes.IsReferenceType(constraint))
                {
                    var held = b.Local(constraint);
                    il.Emit(OpCodes.Stloc, held);
                    il.Emit(OpCodes.Ldloca, held);
                }
                il.Emit(OpCodes.Constrained, b.Type(constraint));
                il.Emit(OpCodes.Callvirt, b.Method(hash));
                il.Emit(OpCodes.Ret);
            });
            return new CilInterpreter(body.Model(), index).Run(world, body.Definition, vehicle, [StackValue.O(argument)]);
        }
        var cold = 0;
        for (var seed = 0; seed < 64; seed++)
        {
            var world = new World(index, seed, new Hints([], []) { Boxed = [type] }, null);
            var argument = world.Value(Types.Object, "arg0", 0);
            if (argument == 0 || !type.Equals(new CilSide(world).TypeOf(argument)) || !world.Uninitialized(type)) continue;
            cold++;
            checks.True(Call(world, Types.Object, argument).Events.All(e => !e.Text.StartsWith("cctor", StringComparison.Ordinal)), $"种子 {seed}：装箱的值经虚分派调用，不触发类初始化");
            checks.Equal(ClassInitialization.TriggersOnCall(new MethodRef(sample, [], []), vehicle, facts.Model.MetadataVersion),
                Call(world, type, argument + RuntimeLayout.ObjectHeaderSize).Events.Any(e => e.Text.StartsWith("cctor", StringComparison.Ordinal)), $"种子 {seed}：直接调用值类型的实现，照规则触发");
        }
        checks.True(cold > 0, "有装着还没初始化的值类型的输入");
    }

    /// <summary>核对身份要把同一组输入的原生再执行几次。方法的泛型上下文没有初始化时，两次都要从没有初始化走起，结果相同。</summary>
    private void Repeated()
    {
        var (ran, differences, helpers, walked) = (0, new List<string>(), new HashSet<ulong>(), new HashSet<ulong>());
        var generic = facts.Registrations.Entries.Where(e => e.Address != 0 && e.Method is { IsClosed: true, MethodArguments.Count: > 0 } m && !m.MethodArguments.Any(SharedTypes.IsFullyShared)
            && facts.Registrations.Rgctx.ContainsKey((m.Method.Owner.Assembly, m.Method.Token))).DistinctBy(e => e.Address).Take(400).Select(e => (Method: e.Method!, e.Address));
        // 这个类里有方法调用没有内联的判空。
        var plain = facts.Model.Types.Where(t => t.FullName == "System.Runtime.Serialization.Formatters.Binary.__BinaryParser").SelectMany(t => t.Methods).Where(m => m.Address != 0).Select(m => (Method: new MethodRef(m, [], []), m.Address));
        foreach (var (method, address) in generic.Concat(plain))
        {
            var (first, difference) = judge.Twice(new(method, (_, il) => il.Emit(OpCodes.Ret)), address, seed: 1, walked, helpers);
            if (first) ran++;
            if (difference is not null) differences.Add($"{method}：{difference}");
        }
        checks.True(ran > 50, $"原生执行得出结果的有 {ran} 个");
        checks.Equal("", string.Join("；", differences.Take(3)), $"同一组输入再执行一次原生，结果相同（{differences.Count} 个不同）");
        // 运行时的 helper 不是任何托管方法的副本：走进去照机器码执行，但不拿来核对身份。
        checks.True(helpers.Count > 0 && walked.Count > 0 && !walked.Overlaps(helpers) && walked.All(a => facts.Code.RegionOf(a) == CodeRegion.Managed && facts.Helpers.FrozenAt(a) is null or { Kind: HelperKind.Unknown }),
            $"走进的运行时 helper {helpers.Count} 个，都不算没有身份的函数；没有登记的托管函数 {walked.Count} 个");
    }

    /// <summary>
    /// 原生调用的函数没有登记，CIL 写成了另一个方法，抽到的输入上两份机器码走法又都相同：只能是部分一致，不能算全部一致。
    /// 返回的值不同时，哪怕后面走的是同一条路也是不一致。
    /// </summary>
    private void Misnamed()
    {
        // 样本方法只有一次调用，实参就是它自己的形参。
        void Forwarding(string owner, string name, string target, string right, string wrong, string reason)
        {
            if (Find(owner, name) is not { } tested || Find(target, right) is not { } original || Find(target, wrong) is not { } other) return;
            UnitBody Body(MethodRef called) => new(tested, (b, il) =>
            {
                il.Emit(OpCodes.Ldarg_0);
                il.Emit(OpCodes.Call, b.Method(called));
                il.Emit(OpCodes.Ret);
            });
            var hidden = judge.Unregistered(original);
            var (correct, mistaken) = (hidden.Run(Body(original), extra: 96), hidden.Run(Body(other), extra: 96));
            checks.True(correct.Verdict == ExecutionVerdict.Verified, $"{name}：入口没有登记，写成原来的方法，两份机器码是同一份，应当一致：{correct.Verdict.Label()} {correct.Matches}/{correct.TotalCases} {correct.Detail}");
            checks.True(mistaken.Verdict == ExecutionVerdict.Partial && mistaken.Matches == mistaken.TotalCases && mistaken.Detail.Contains(reason),
                $"{name}：写成 {wrong}，每一组都走得相同，也只能是部分一致：{mistaken.Verdict.Label()} {mistaken.Matches}/{mistaken.TotalCases} {mistaken.Detail}");
        }
        Forwarding("System.RuntimeType", "IsByRefImpl", "System.RuntimeTypeHandle", "IsByRef", "IsArray", "单独执行就不同");
        Forwarding("UnityEngine.MonoBehaviour", "print", "UnityEngine.Debug", "Log", "LogError", "没有走全");

        // 每一次都在里面抛空引用，两份机器码看不出差别。
        const string Task = "System.Threading.Tasks.Task", Debugger = "System.Threading.Tasks.DebuggerSupport";
        if (Find(Task, "FinishStageThree") is { DeclaringType: DefinitionRef task } && Find(Debugger, "AddToActiveTasks") is { } add && Find(Debugger, "AddToActiveTasksNonInlined") is { } adding && Find(Debugger, "RemoveFromActiveTasksNonInlined") is { } removing)
        {
            UnitBody Add(MethodRef called) => new(add, (b, il) =>
            {
                var end = il.Create(OpCodes.Ret);
                il.Emit(OpCodes.Ldsfld, b.Field(new(task.Definition.Fields.Single(f => f.Name == "s_asyncDebuggingEnabled"), task)));
                il.Emit(OpCodes.Brfalse, end);
                il.Emit(OpCodes.Ldarg_0);
                il.Emit(OpCodes.Call, b.Method(called));
                il.Append(end);
            });
            var hidden = judge.Unregistered(adding);
            // 到了次数上限：没有核对完，不是不一致。
            var stopped = hidden.Run(Add(adding), identified: 0);
            checks.True(stopped.Verdict is ExecutionVerdict.Partial && stopped.Detail.Contains("次数超过上限") && !stopped.Detail.Contains("不一致"), $"AddToActiveTasks：核对次数到了上限，应当不下结论：{stopped.Verdict.Label()} {stopped.Detail}");
            var (correct, mistaken) = (hidden.Run(Add(adding), extra: 96), hidden.Run(Add(removing), extra: 96));
            checks.True(correct.Verdict == ExecutionVerdict.Verified, $"AddToActiveTasks：写成原来的方法，应当一致：{correct.Verdict.Label()} {correct.Detail}");
            checks.True(mistaken.Verdict == ExecutionVerdict.Partial && mistaken.Detail.Contains("没有走全"), $"AddToActiveTasks：写成 Remove，每次都抛空引用，不能算全部一致：{mistaken.Verdict.Label()} {mistaken.Matches}/{mistaken.TotalCases} {mistaken.Detail}");
        }

        // 两个泛型方法在这组输入上走法相同，隐藏的 MethodInfo 却是另一个的：已经看到的差别照样算，不能变成没有结论。
        var find = facts.Registrations.Entries.FirstOrDefault(e => e.Address != 0 && e.Method is { Method: { Name: "IndexOf", Owner.FullName: "System.Collections.Generic.List", Parameters.Count: 1 }, TypeArguments: [var t] } && t.Equals(Types.Object));
        checks.True(find is not null, "映像里有样本方法 List<object>.IndexOf");
        if (find?.Method is { } search)
        {
            MethodRef Range(string name) => new(Types.Corlib("System.Array").Definition.Methods.Single(m => m.Name == name && m.GenericParameters.Count == 1 && m.Parameters.Count == 4), [], [Types.Object]);
            FieldRef ListField(string name) => new(search.Method.Owner.Fields.Single(f => f.Name == name), search.DeclaringType);
            UnitBody Search(string name) => new(search, (b, il) =>
            {
                il.Emit(OpCodes.Ldarg_0);
                il.Emit(OpCodes.Ldfld, b.Field(ListField("_items")));
                il.Emit(OpCodes.Ldarg_1);
                il.Emit(OpCodes.Ldc_I4_0);
                il.Emit(OpCodes.Ldarg_0);
                il.Emit(OpCodes.Ldfld, b.Field(ListField("_size")));
                il.Emit(OpCodes.Call, b.Method(Range(name)));
                il.Emit(OpCodes.Ret);
            });
            var hidden = judge.Unregistered(Range("IndexOf"));
            var (correct, mistaken) = (hidden.Run(Search("IndexOf"), entry: find.Address), hidden.Run(Search("LastIndexOf"), entry: find.Address));
            checks.True(correct.Verdict == ExecutionVerdict.Verified, $"List.IndexOf：写成原来的方法，应当一致：{correct.Verdict.Label()} {correct.Matches}/{correct.TotalCases} {correct.Detail}");
            checks.True(mistaken.Verdict == ExecutionVerdict.Mismatch && mistaken.Matches == 0 && !mistaken.Detail.Contains("不可检查"), $"List.IndexOf：写成 LastIndexOf，每一组都应当不一致：{mistaken.Verdict.Label()} {mistaken.Matches}/{mistaken.TotalCases} {mistaken.Detail}");
        }

        // 同一个没有登记的函数，一处写成一个方法，另一处写成另一个。
        const string Table = "Mono.Globalization.Unicode.MSCompatUnicodeTable";
        if (Find("Mono.Globalization.Unicode.SimpleCollator", "Level1") is { } level && Find(Table, "Level1") is { } one && Find(Table, "Level2") is { } two)
        {
            UnitBody Level(MethodRef low, MethodRef high) => new(level, (b, il) =>
            {
                var above = il.Create(OpCodes.Ldarg_1);
                il.Emit(OpCodes.Ldarg_1);
                il.Emit(OpCodes.Ldc_I4, 0x3000);
                il.Emit(OpCodes.Bge, above);
                il.Emit(OpCodes.Ldarg_1);
                il.Emit(OpCodes.Call, b.Method(low));
                il.Emit(OpCodes.Ret);
                il.Append(above);
                il.Emit(OpCodes.Call, b.Method(high));
                il.Emit(OpCodes.Ret);
            });
            var hidden = judge.Unregistered(one);
            var (correct, mistaken) = (hidden.Run(Level(one, one), extra: 96), hidden.Run(Level(one, two), extra: 96));
            checks.True(correct.Verdict == ExecutionVerdict.Verified, $"SimpleCollator.Level1：两处都写成原来的方法，应当一致：{correct.Verdict.Label()} {correct.Matches}/{correct.TotalCases} {correct.Detail}");
            checks.True(mistaken.Verdict == ExecutionVerdict.Mismatch, $"SimpleCollator.Level1：同一个函数写成两个方法，应当不一致：{mistaken.Verdict.Label()} {mistaken.Matches}/{mistaken.TotalCases} {mistaken.Detail}");
        }

        // 读出来只用来判断一位，另一个属性把别的位去掉了：走同一条路，返回的值不同。
        if (Find(Task, "FinishStageThree") is not { } finish || Find(Task, "get_Options") is not { } options || Find(Task, "get_CreationOptions") is not { } creation
            || Find(Task, "FinishContinuations") is not { } continuations || Find(Task, "ProcessChildCompletion") is not { } completion || Find("System.Threading.Thread", "MemoryBarrier") is not { } barrier) return;
        FieldRef Field(string name) => new(finish.Method.Owner.Fields.Single(f => f.Name == name), finish.DeclaringType);
        UnitBody Finish(MethodRef read) => new(finish, (b, il) =>
        {
            var rest = il.Create(OpCodes.Ldarg_0);
            void Load(string field)
            {
                il.Emit(OpCodes.Ldarg_0);
                il.Emit(OpCodes.Ldfld, b.Field(Field(field)));
            }
            il.Emit(OpCodes.Ldarg_0);
            il.Emit(OpCodes.Ldnull);
            il.Emit(OpCodes.Stfld, b.Field(Field("m_action")));
            Load("m_parent");
            il.Emit(OpCodes.Brfalse, rest);
            Load("m_parent");
            il.Emit(OpCodes.Call, b.Method(read));
            il.Emit(OpCodes.Ldc_I4_8);
            il.Emit(OpCodes.And);
            il.Emit(OpCodes.Brtrue, rest);
            Load("m_stateFlags");
            il.Emit(OpCodes.Call, b.Method(barrier));
            il.Emit(OpCodes.Ldc_I4_4);
            il.Emit(OpCodes.And);
            il.Emit(OpCodes.Brfalse, rest);
            Load("m_parent");
            il.Emit(OpCodes.Ldarg_0);
            il.Emit(OpCodes.Callvirt, b.Method(completion));
            il.Append(rest);
            il.Emit(OpCodes.Call, b.Method(continuations));
            il.Emit(OpCodes.Ret);
        });
        var unregistered = judge.Unregistered(options);
        var same = unregistered.Run(Finish(options), extra: 96);
        checks.True(same.Verdict == ExecutionVerdict.Verified, $"FinishStageThree：写成原来的属性，应当一致：{same.Verdict.Label()} {same.Matches}/{same.TotalCases} {same.Detail}");
        var different = unregistered.Run(Finish(creation), extra: 96);
        checks.True(different.Verdict == ExecutionVerdict.Mismatch, $"FinishStageThree：写成返回值不同的另一个属性，应当不一致：{different.Verdict.Label()} {different.Matches}/{different.TotalCases} {different.Detail}");
    }

    /// <summary>
    /// 两侧把各自局部变量的地址当指针传给同一个方法：地址本来就不同，不下结论。被调方发布了方法体也不能进去，原生没有走进去，进去之后必然对不上。
    /// 传的不是同一个方法仍是不一致。
    /// </summary>
    private void LocalAddress()
    {
        if (Find("Mono.Security.BitConverterLE", "GetBytes", m => m.Parameters is [{ Type: var p }] && Types.Size(p) == 4) is not { } get
            || Find("Mono.Security.BitConverterLE", "GetUIntBytes") is not { } four || Find("Mono.Security.BitConverterLE", "GetULongBytes") is not { } eight) return;
        UnitBody Bytes(MethodRef target) => new(get, (b, il) =>
        {
            il.Emit(OpCodes.Ldarga, b.Definition.Parameters[0]);
            il.Emit(OpCodes.Conv_U);
            il.Emit(OpCodes.Call, b.Method(target));
            il.Emit(OpCodes.Ret);
            var inner = b.Publish(b.Method(target));
            inner.Emit(OpCodes.Ldnull);
            inner.Emit(OpCodes.Ret);
        });
        var outcome = judge.Run(Bytes(four));
        checks.True(outcome.Verdict == ExecutionVerdict.NotCheckable, $"局部变量的地址当指针传，应当不下结论：{outcome.Verdict.Label()} {outcome.Matches}/{outcome.TotalCases} {outcome.Detail}");
        Wrong(Bytes(eight), "局部变量的地址传给了另一个方法");
    }

    /// <summary>引用加减整数：int32 先符号扩展，native int 直接加。拿 Unsafe.Add 与 AddByteOffset 的机器码核对。</summary>
    private void Offsets()
    {
        var entry = facts.Registrations.Entries.FirstOrDefault(e => e.Address != 0 && e.Method is { Method.Owner.FullName: "System.Runtime.CompilerServices.Unsafe", IsClosed: true } m
            && UnsafeMembers.Shape(m.Method) == "Add(&i)" && m.Method.Parameters[1].Type.Equals(Types.Int32) && Types.Size(m.MethodArguments[0]) == 1);
        checks.True(entry is not null, "映像里有按一个字节加的 Unsafe.Add");
        if (entry?.Method is not { } add) return;
        UnitBody Offset(OpCode? widen, OpCode operation) => new(add, (_, il) =>
        {
            il.Emit(OpCodes.Ldarg_0);
            il.Emit(OpCodes.Ldarg_1);
            if (widen is { } conversion) il.Emit(conversion);
            il.Emit(operation);
            il.Emit(OpCodes.Ret);
        });
        // 越过合成内容去读：另一侧那里可能已经合成了类型名、方法名，读到零也不能当真。
        var beyond = judge.Run(new UnitBody(add, (_, il) =>
        {
            il.Emit(OpCodes.Ldarg_0);
            il.Emit(OpCodes.Ldc_I4, 0x100000);
            il.Emit(OpCodes.Add);
            il.Emit(OpCodes.Ldind_U1);
            il.Emit(OpCodes.Pop);
            il.Emit(OpCodes.Ldarg_0);
            il.Emit(OpCodes.Ldarg_1);
            il.Emit(OpCodes.Add);
            il.Emit(OpCodes.Ret);
        }), entry: entry.Address);
        checks.True(beyond.Verdict == ExecutionVerdict.NotCheckable, $"读还没有合成的运行时区，应当不下结论：{beyond.Verdict.Label()} {beyond.Matches}/{beyond.TotalCases}");
        Right(Offset(null, OpCodes.Add), "引用加 int32", entry.Address);
        Right(Offset(OpCodes.Conv_I, OpCodes.Add), "引用加 native int", entry.Address);
        Wrong(Offset(OpCodes.Conv_U, OpCodes.Add), "偏移按无符号扩展", entry.Address);
        Wrong(Offset(null, OpCodes.Sub), "加写成减", entry.Address);
    }
}
