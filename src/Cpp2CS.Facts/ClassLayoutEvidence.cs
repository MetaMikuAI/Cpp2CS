namespace Cpp2CS.Facts;

/// <summary>
/// 托管代码对 Il2CppClass 的实际读取，用来核对选中的运行时结构布局；键为偏移与宽度（字节），值为读取处数。
/// TypeInfo 槽位里的指针就是 Il2CppClass*。生成代码在取得它之后内联了类初始化检查、类型转换和静态字段访问，
/// 三者读取的宽度不同，因此按宽度就能分出读的是哪个字段。
/// </summary>
public sealed record ClassLayoutEvidence(IReadOnlyDictionary<(long Offset, int Size), int> Reads)
{
    private const int Window = 16;

    /// <summary>从 TypeInfo 槽位得到的指针：槽位本身的地址，或槽位里的 Il2CppClass*。</summary>
    private readonly record struct Pointer(bool Class, long Offset);

    /// <summary>
    /// 与布局表不符之处，为空表示相符；没有读取可以核对的字段也算不符。
    /// 布局不同时同一字段的读取一起移位，不会只偏几处，所以过半落在表中的位置即为相符。
    /// </summary>
    public IReadOnlyList<string> Conflicts(RuntimeStructLayout layout)
    {
        var conflicts = new List<string>();
        Expect(1, ("typeHierarchyDepth", layout.ClassTypeHierarchyDepth));
        Expect(4, ("cctor_finished_or_no_cctor", layout.ClassCctorFinishedOrNoCctor));
        Expect(8, ("static_fields", layout.ClassStaticFields), ("element_class", layout.ClassElementClass));
        return conflicts;

        void Expect(int size, params (string Name, int Offset)[] fields)
        {
            var reads = Reads.Where(r => r.Key.Size == size).ToArray();
            var total = reads.Sum(r => r.Value);
            var matched = fields.Sum(f => Reads.GetValueOrDefault((f.Offset, size)));
            if (matched * 2 > total) return;
            var expected = string.Join("、", fields.Select(f => $"{f.Name}（+0x{f.Offset:x}）"));
            conflicts.Add(total == 0 ? $"没有按 {size} 字节读取 Il2CppClass 的代码，无法核对 {expected}"
                : $"按 {size} 字节读取 Il2CppClass 的 {total} 处中有 {matched} 处落在 {expected}，最多的是 {Most(reads)}");
        }
    }

    public override string ToString() => string.Join("；", Reads.GroupBy(r => r.Key.Size).OrderBy(g => g.Key).Select(g => $"{g.Key} 字节 {Most(g)}"));

    private static string Most(IEnumerable<KeyValuePair<(long Offset, int Size), int>> reads) =>
        string.Join("、", reads.OrderByDescending(r => r.Value).ThenBy(r => r.Key.Offset).Take(3).Select(r => $"+0x{r.Key.Offset:x}（{r.Value} 处）"));

    public static ClassLayoutEvidence Collect(ICodeMap map, ICodeScan scan, UsageSlots usages, IMachine machine)
    {
        var reads = new Dictionary<(long Offset, int Size), int>();
        for (var i = 0; i < map.Functions.Count; i++)
        {
            if (map.Functions[i].Region != CodeRegion.Managed) continue;
            foreach (var reference in scan.Of(i))
                if (HoldsClass(map.Image, usages, reference) is { } holdsClass)
                    Follow(machine, reference.Site, map.Functions[i].End, holdsClass, reads);
        }
        return new(reads);
    }

    /// <summary>引用取得 TypeInfo 槽位里的指针时为 true，取得槽位的地址（直接构造，或经 GOT 读出）时为 false，与 TypeInfo 槽位无关时为 null。</summary>
    private static bool? HoldsClass(ImageDocument image, UsageSlots usages, CodeRef reference)
    {
        if (reference.Kind is not (RefKind.Load or RefKind.Address)) return null;
        if (usages.At(reference.Target) is { } slot) return slot.Usage.Kind == UsageKind.TypeInfo ? reference.Kind == RefKind.Load : null;
        return reference is { Kind: RefKind.Load, Size: 8 } && image.RelocatedPointer(reference.Target) is { } pointee
            && usages.At(pointee)?.Usage.Kind == UsageKind.TypeInfo ? false : null;
    }

    /// <summary>从取得指针的指令起沿直线代码走，记录经它读取类的偏移。条件分支只看不跳转的一侧，遇到调用或无条件转移停止。</summary>
    private static void Follow(IMachine machine, ulong site, ulong end, bool holdsClass, Dictionary<(long Offset, int Size), int> reads)
    {
        var held = new Dictionary<Storage, Pointer>();
        var statements = new List<Stmt>();
        Pointer? Of(Expr value) => value switch
        {
            Read { Width: 64 } read => held.TryGetValue(read.Storage, out var known) ? known : null,
            Binary { Op: BinOp.Add, Left: var left, Right: Const offset } => Of(left) is { } known ? known with { Offset = known.Offset + (long)offset.Value } : null,
            Load { Width: 64 } load => Of(load.Address) is { Class: false, Offset: 0 } ? new Pointer(true, 0) : null,
            _ => null,
        };
        var pc = site;
        for (var i = 0; i < Window && pc < end; i++)
        {
            statements.Clear();
            var length = machine.Lift(pc, statements);
            if (length == 0) return;
            foreach (var statement in statements)
            {
                if (statement is Call or Jump or IndirectJump or Return) return;
                foreach (var operand in ExprMap.Operands(statement))
                    foreach (var part in ExprMap.Walk(operand))
                        if (part is Load load && Of(load.Address) is { Class: true } at)
                            reads[(at.Offset, load.Width / 8)] = reads.GetValueOrDefault((at.Offset, load.Width / 8)) + 1;
                if (statement is not Assign assign) continue;
                var value = pc != site ? Of(assign.Value) : assign.Target.Bank == Bank.Gpr ? new Pointer(holdsClass, 0) : null;
                if (value is { } known) held[assign.Target] = known;
                else held.Remove(assign.Target);
            }
            if (held.Count == 0) return;
            pc += (ulong)length;
        }
    }
}
