namespace Cpp2CS.Managed.Analysis;

/// <summary>逐叶子检查每次读取前的必定初始化。布局和被追踪的存储由调用方给出。</summary>
internal static class DefiniteInitialization
{
    internal static IEnumerable<T> Uninitialized<T>(ManagedBody body, IReadOnlySet<T> all,
        Func<ManagedValue, IEnumerable<T>> under) where T : notnull
    {
        if (body.Blocks.Count == 0) yield break;
        IEnumerable<T> Reads(ManagedValue value)
        {
            var own = under(value).ToArray();
            return own.Length > 0 ? own : ManagedValues.Children(value).SelectMany(Reads);
        }
        // 取局部或嵌套值类型字段的地址只定位存储；引用接收者、数组、索引及间接指针仍须求值。
        static IEnumerable<ManagedValue> Locate(ManagedValue target) => target switch
        {
            FieldValue { Accessor: null, Receiver: AddressValue a } => Locate(a.Target),
            IndirectValue { Address: AddressValue a } => Locate(a.Target),
            _ => ManagedValues.Children(target),
        };
        var incoming = body.Blocks.SelectMany(b => b.Statements.SelectMany(ManagedValues.Edges)
            .Select(edge => (From: b.Address, Edge: edge))).ToLookup(p => p.Edge.Target);
        var handlers = body.Regions.ToLookup(r => r.HandlerEntry);
        var inputs = body.Blocks.ToDictionary(b => b.Address, _ => new HashSet<T>(all));
        var outputs = body.Blocks.ToDictionary(b => b.Address, _ => new HashSet<T>(all));

        void Apply(HashSet<T> state, ManagedStatement statement)
        {
            var target = statement is ManagedStore store ? store.Target : ManagedValues.Definition(statement);
            if (target is not null) state.UnionWith(under(target));
        }
        HashSet<T> Input(ulong address)
        {
            if (address == body.Blocks[0].Address) return [];
            HashSet<T>? merged = null;
            void Meet(HashSet<T> state)
            {
                if (merged is null) merged = new(state);
                else merged.IntersectWith(state);
            }
            foreach (var (from, edge) in incoming[address])
            {
                var state = new HashSet<T>(outputs[from]);
                foreach (var copy in edge.Copies) state.UnionWith(under(copy.Target));
                Meet(state);
            }
            // 异常可能出现在 try 块中任意写入前；普通入边不能覆盖这条路径。
            foreach (var handler in handlers[address])
            {
                if (handler.Try.Count == 0) return [];
                foreach (var guarded in handler.Try) Meet(inputs.GetValueOrDefault(guarded) ?? []);
            }
            return merged ?? [];
        }
        bool changed;
        do
        {
            changed = false;
            foreach (var block in body.Blocks)
            {
                var state = Input(block.Address);
                if (!state.SetEquals(inputs[block.Address])) { inputs[block.Address] = new(state); changed = true; }
                foreach (var statement in block.Statements) Apply(state, statement);
                if (!state.SetEquals(outputs[block.Address])) { outputs[block.Address] = state; changed = true; }
            }
        } while (changed);
        foreach (var block in body.Blocks)
        {
            var state = new HashSet<T>(inputs[block.Address]);
            foreach (var statement in block.Statements)
            {
                // 边上全部源都在该边的任一目标生效前求值。
                var values = ManagedValues.Inputs(statement, Locate).Concat(ManagedValues.CopiedValues(statement));
                foreach (var read in values.SelectMany(Reads))
                    if (!state.Contains(read)) yield return read;
                Apply(state, statement);
            }
        }
    }
}
