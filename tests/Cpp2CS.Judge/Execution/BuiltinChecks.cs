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
        foreach (var shape in new[] { "As(o)", "As(&)", "AsRef(*)", "AsRef(&)", "SizeOf()", "Add(&i)", "AddByteOffset(&i)" }) Unsafe(shape);
        FirstElement("System.Array", "GetRawSzArrayData");
        FirstElement("System.String", "GetRawStringData");
        ByReference();
        Unbox();
        Offsets();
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
        var method = facts.Model.Types.FirstOrDefault(t => t.FullName == type)?.Methods.FirstOrDefault(m => m.Name == name && m.Address != 0 && matches?.Invoke(m) != false);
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
        Right(Offset(null, OpCodes.Add), "引用加 int32", entry.Address);
        Right(Offset(OpCodes.Conv_I, OpCodes.Add), "引用加 native int", entry.Address);
        Wrong(Offset(OpCodes.Conv_U, OpCodes.Add), "偏移按无符号扩展", entry.Address);
        Wrong(Offset(null, OpCodes.Sub), "加写成减", entry.Address);
    }
}
