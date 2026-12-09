using System.Collections.Concurrent;
using Cpp2CS.Ir;
using Cpp2CS.Machine.Flow;

namespace Cpp2CS.Front.Arm64;

public sealed partial class CodeScan
{
    private readonly ConcurrentDictionary<ulong, Lazy<CodeRef[]>> fixedReferences = new();

    /// <summary>实际 CFG 的所有来路均给出同一地址时才返回该定址引用。未知基址不会成为全局无别名证据。</summary>
    public IReadOnlyList<CodeRef> FixedDataReferences(ulong entry) =>
        fixedReferences.GetOrAdd(entry, address => new(() => ResolveReferences(address))).Value;

    private CodeRef[] ResolveReferences(ulong entry)
    {
        if (Map.At(entry) is not { } range || range.Start != entry) return [];
        var machine = new Arm64Machine(Map);
        var function = new CfgBuilder(machine, Map).Build(entry, range);
        // CFG 不完整时，即使当前已知前驱给出同一地址，也不能据此绑定访存。
        if (function.Problems.Count != 0 || function.UnresolvedIndirectJumps != 0) return [];
        var incoming = new EntryConstants(machine, entry);
        var result = new List<CodeRef>();
        foreach (var block in function.Blocks)
        {
            var state = new SymbolicState(machine.Convention, captureLoads: true);
            foreach (var statement in block.Statements)
            {
                var transfer = statement;
                foreach (var operand in ExprMap.Operands(statement))
                    foreach (var load in ExprMap.Walk(operand).OfType<Load>())
                    {
                        var reference = Add(load.Address, load.Width / 8, RefKind.Load, statement.Address);
                        // 只读重定位字可给出下一条解引用的实际地址。可写槽的内容仍是这次 load 的独立观察。
                        if (statement is Assign direct && ReferenceEquals(direct.Value, load) && reference?.LoadedPointer(Map.Image) is { } pointer)
                            transfer = direct with { Value = new Const(pointer, load.Width) };
                    }
                if (statement.MemoryWrite is { } write) Add(write.Address, write.Width / 8, RefKind.Store, statement.Address);
                else if (statement is OrderedAccess read) Add(read.Pointer, read.Width / 8, RefKind.Load, read.Address);
                else if (statement is Assign assign && assign.Target.Bank == Bank.Gpr && assign.Value.Width == 64
                    && Map.Word(assign.Address) is { } word && (A64.IsAdr(word) || A64.IsAddImmediate64(word)))
                    Add(assign.Value, 0, A64.IsAdr(word) ? RefKind.Adr : RefKind.Address, assign.Address);
                state.Step(transfer);
            }

            CodeRef? Add(Expr address, int size, RefKind kind, ulong site)
            {
                var resolved = Fold.Simplify(ExprMap.Map(state.Eval(address),
                    e => e is Read register ? incoming.Resolve(register, block) : null));
                if (resolved is Const { Width: 64 } value)
                {
                    var reference = new CodeRef(site, value.Value, kind, checked((byte)size));
                    result.Add(reference);
                    return reference;
                }
                return null;
            }
        }
        return result.OrderBy(r => r.Site).ToArray();
    }
}
