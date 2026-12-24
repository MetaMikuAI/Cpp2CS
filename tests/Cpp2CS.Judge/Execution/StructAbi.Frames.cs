using Cpp2CS.Model;

namespace Cpp2CS.Judge.Execution;

internal sealed partial class StructAbi
{
    /// <summary>
    /// ECMA-335 I.12.4.1.5.2：通过托管指针传递存储位置，调用可以写回。
    /// 将显式 Out 与值类型构造器 this 的后值作为独立的桩输出，和返回值一样按签名/调用序号合成；
    /// 不读取被测方法或被调方法的指令，不猜普通 ref 是否修改，也不把填充当字段。
    /// </summary>
    public void WriteBack(Side side, MethodRef method, int ordinal, IReadOnlyList<byte[]> arguments)
    {
        if (side.ResizeArray(method, arguments)) return;
        var parameters = ArgumentTypes(method);
        for (var i = 0; i < parameters.Length; i++)
        {
            var parameter = i - (method.Method.IsStatic ? 0 : 1);
            var writes = parameter < 0 ? method.Method.Name == ".ctor" && method.Method.Owner.IsValueType
                : (method.Method.Parameters[parameter].Attributes & System.Reflection.ParameterAttributes.Out) != 0;
            if (!writes || parameters[i] is not ByRefRef byref) continue;
            var address = Bits(arguments[i]);
            var value = side.World.CallWriteBytes(ordinal, i, byref.Element);
            foreach (var leaf in Classifier.Leaves(byref.Element))
                side.Write(address + (ulong)leaf.Offset, value.AsSpan(leaf.Offset, leaf.Size));
        }
    }

    /// <summary>
    /// ECMA-335 I.12.1.6.1 / I.12.4.1.5.2：局部变量的地址由实现选择，ref 传递的是存储位置。
    /// 方法级桩不保留 ref；比较输入叶子与别名关系，不能比较两台执行器的物理栈地址。
    /// 显式 Out 且非 In 的参数不消费初值，保留位置身份并由 WriteBack 提供后值。
    /// 按值参数副本同属私有栈存储，可被提升为新的局部；堆/静态地址保持精确比较。规则只依赖签名、实际地址和独立布局。
    /// 被调原生代码不读的 ref 实参记成 0，给的是什么另外记在 Side.Unread 里。
    /// </summary>
    public ulong[] ObservableArguments(Side side, MethodRef method, IReadOnlyList<TypeRef> types, IReadOnlyList<byte[]> bytes) =>
        ObservableArguments(side, method, types, bytes, out _);

    public ulong[] ObservableArguments(Side side, MethodRef method, IReadOnlyList<TypeRef> types, IReadOnlyList<byte[]> bytes, out int[] argOffsets)
    {
        var unread = UnreadReferences(method);
        side.Unread.AddRange(unread.Select(i => Given(((ByRefRef)types[i]).Element, Bits(bytes[i]))));
        // 局部的地址由实现选择，比的是里面的内容。
        string Given(TypeRef element, ulong address)
        {
            if (address - World.StackBase >= World.StackSize) return $"0x{address:x}";
            var content = new byte[side.World.StorageSize(element)];
            side.Read(address, content);
            return $"局部 {System.Convert.ToHexString(content)}";
        }
        var ranges = types.Select((t, i) => (Type: t, Index: i)).Where(v => v.Type is ByRefRef && !unread.Contains(v.Index))
            .Select(v => (v.Type, v.Index, Address: Bits(bytes[v.Index])))
            .Where(v => v.Address - World.StackBase < World.StackSize)
            .Select(v => (v.Index, v.Address, Size: side.World.StorageSize(((ByRefRef)v.Type).Element))).ToArray();
        var groups = ranges.Select((_, i) => i).ToArray();
        int Root(int i) => groups[i] == i ? i : groups[i] = Root(groups[i]);
        for (var i = 0; i < ranges.Length; i++)
        for (var j = 0; j < i; j++)
            if (ranges[i].Address < ranges[j].Address + (ulong)ranges[j].Size && ranges[j].Address < ranges[i].Address + (ulong)ranges[i].Size)
                groups[Root(i)] = Root(j);
        var result = new List<ulong>();
        argOffsets = new int[types.Count + 1];
        for (var i = 0; i < types.Count; i++)
        {
            argOffsets[i] = result.Count;
            if (unread.Contains(i))
            {
                result.Add(0);
                continue;
            }
            var parameter = i - (method.Method.IsStatic ? 0 : 1);
            var outputOnly = parameter >= 0 && types[i] is ByRefRef
                && (method.Method.Parameters[parameter].Attributes & (System.Reflection.ParameterAttributes.In | System.Reflection.ParameterAttributes.Out))
                    == System.Reflection.ParameterAttributes.Out;
            var slot = Array.FindIndex(ranges, r => r.Index == i);
            if (slot < 0)
            {
                if (outputOnly) result.Add(side.ArgumentPointer(Bits(bytes[i])));
                else result.AddRange(ObservableArgument(side, types[i], bytes[i]));
                continue;
            }
            var root = Root(slot);
            var members = Enumerable.Range(0, ranges.Length).Where(j => Root(j) == root).ToArray();
            var first = members.Min(j => ranges[j].Index);
            var start = members.Min(j => ranges[j].Address);
            result.Add(0xf330000000000000UL | (ulong)first << 32 | (ranges[slot].Address - start));
            if (outputOnly) continue;
            var type = ((ByRefRef)types[i]).Element;
            var content = new byte[side.World.StorageSize(type)];
            side.Read(ranges[slot].Address, content);
            result.AddRange(Observable(type, content));
        }
        argOffsets[types.Count] = result.Count;
        return result.ToArray();
    }
}
