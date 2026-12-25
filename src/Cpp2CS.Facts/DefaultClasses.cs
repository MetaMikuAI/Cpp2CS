using System.Collections.Frozen;

namespace Cpp2CS.Facts;

/// <summary>
/// 运行时的默认类表 il2cpp_defaults。较新的生成代码直接从表里取 System.Type 等核心类，不经过元数据槽位。
/// 表在运行时启动时逐项填写：按命名空间与名字取得核心库的一个类，写进固定的地址。各项放在哪里由这段代码读出，不依赖版本。
/// </summary>
public sealed class DefaultClasses
{
    /// <summary>少于这么多项就不是那张表：别处也有按名字取一两个类存起来的代码。</summary>
    private const int Fewest = 16;
    /// <summary>表里一定有的一项，用来找到填表的函数。</summary>
    private const string Landmark = "MulticastDelegate";

    public static readonly DefaultClasses Empty = new(FrozenDictionary<ulong, TypeRef>.Empty);

    /// <summary>表项地址 → 启动之后那里存放的类。泛型定义不列出：它不是任何一个实例。</summary>
    public IReadOnlyDictionary<ulong, TypeRef> Slots { get; }

    public DefaultClasses(IReadOnlyDictionary<ulong, TypeRef> slots) => Slots = slots;

    public TypeRef? At(ulong address) => Slots.GetValueOrDefault(address);

    public static DefaultClasses Build(ProgramModel model, ICodeMap map, ICodeScan scan, IMachine machine)
    {
        var corlib = model.Types.Where(t => t.Assembly == "mscorlib.dll" && t.DeclaringType is null).GroupBy(t => (t.Namespace, t.Name)).ToDictionary(g => g.Key, g => g.First());
        var found = new List<Dictionary<ulong, TypeDef?>>();
        for (var i = 0; i < map.Functions.Count; i++)
            foreach (var reference in scan.Of(i))
                if (reference.Kind == RefKind.Address && map.Image.SectionAt(reference.Target) is { Executable: false } && ImageStrings.CString(map.Image, reference.Target) == Landmark)
                {
                    var filled = Fill(map.Image, machine, map.Functions[i].Start, map.Functions[i].End, corlib);
                    if (filled.Count >= Fewest) found.Add(filled);
                    break;
                }
        // 只有一处填表；有几处时分不清哪一处是启动时执行的。
        return found is [var only] ? new(only.Where(p => p.Value is { GenericParameters.Count: 0 }).ToFrozenDictionary(p => p.Key, p => (TypeRef)new DefinitionRef(p.Value!, []))) : Empty;
    }

    /// <summary>沿函数从头到尾走一遍，记下“取得的类写进固定地址”。值为 null 表示同一处写过不同的类。</summary>
    private static Dictionary<ulong, TypeDef?> Fill(ImageDocument image, IMachine machine, ulong start, ulong end, IReadOnlyDictionary<(string, string), TypeDef> corlib)
    {
        var body = new List<(ulong Address, Stmt[] Statements)>();
        var targets = new HashSet<ulong>();
        var lifted = new List<Stmt>();
        for (var pc = start; pc < end;)
        {
            lifted.Clear();
            var length = machine.Lift(pc, lifted);
            if (length == 0) break;
            foreach (var statement in lifted)
                if (statement is Branch branch) targets.Add(branch.Target);
                else if (statement is Jump jump) targets.Add(jump.Target);
            body.Add((pc, [.. lifted]));
            pc += (ulong)length;
        }

        var convention = machine.Convention;
        var constants = new Dictionary<Storage, ulong>();
        var classes = new Dictionary<Storage, TypeDef>();
        var filled = new Dictionary<ulong, TypeDef?>();
        ulong? Value(Expr value) => value switch
        {
            Const known => known.Value,
            Read { Width: 64 } read => constants.TryGetValue(read.Storage, out var known) ? known : null,
            Binary { Op: BinOp.Add, Width: 64 } sum => Value(sum.Left) + Value(sum.Right),
            // 经 GOT 取得的地址。
            Load { Width: 64 } load when Value(load.Address) is { } slot => image.RelocatedPointer(slot),
            _ => null,
        };
        foreach (var (address, statements) in body)
        {
            // 从别处跳来的地方，寄存器里不一定还是刚才的值。
            if (targets.Contains(address)) (constants, classes) = ([], []);
            foreach (var statement in statements)
                switch (statement)
                {
                    case Call:
                        string? Argument(int ordinal) => constants.TryGetValue(convention.IntegerArguments[ordinal], out var text) ? ImageStrings.CString(image, text) : null;
                        var named = Argument(1) is { } space && Argument(2) is { } name ? corlib.GetValueOrDefault((space, name)) : null;
                        foreach (var register in constants.Keys.Where(r => !convention.PreservedIntegers.Contains(r)).ToArray()) constants.Remove(register);
                        foreach (var register in classes.Keys.Where(r => !convention.PreservedIntegers.Contains(r)).ToArray()) classes.Remove(register);
                        if (named is not null) classes[convention.IntegerResults[0]] = named;
                        break;
                    case Store { Value: Read { Width: 64 } value } store when classes.TryGetValue(value.Storage, out var type) && Value(store.Target) is { } slot:
                        filled[slot] = filled.TryGetValue(slot, out var earlier) && earlier != type ? null : type;
                        break;
                    case Assign assign:
                        var constant = Value(assign.Value);
                        var held = assign.Value is Read { Width: 64 } copied ? classes.GetValueOrDefault(copied.Storage) : null;
                        constants.Remove(assign.Target);
                        classes.Remove(assign.Target);
                        if (constant is { } known) constants[assign.Target] = known;
                        if (held is not null) classes[assign.Target] = held;
                        break;
                    case Jump or IndirectJump or Return:
                        (constants, classes) = ([], []);
                        break;
                }
        }
        return filled;
    }
}
