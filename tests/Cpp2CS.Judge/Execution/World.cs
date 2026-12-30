using System.Buffers.Binary;
using System.Reflection;
using System.Text;
using Cpp2CS.Facts;
using Cpp2CS.Model;

namespace Cpp2CS.Judge.Execution;

/// <summary>合成环境不足以执行（缺类型、不支持的 helper 等）：该用例判为不可检查。</summary>
internal class Unsupported(string reason) : Exception(reason);

/// <summary>隐藏的 MethodInfo 实参属于另一个方法：被调方不是想的那个。</summary>
internal sealed class AnotherMethod(string reason) : Unsupported(reason);

/// <summary>
/// 跨用例共用的索引：地址 ↔ 方法、无代码方法的伪入口、抽象类型的具体实现候选。伪入口按首次使用的顺序分配，同一次运行内确定。
/// </summary>
internal sealed class WorldIndex
{
    private readonly Dictionary<ulong, List<MethodRef>> byAddress = new();
    private readonly Dictionary<MethodRef, ulong> addresses = new();
    private readonly Dictionary<MethodRef, ulong> fake = new();
    private readonly Dictionary<ulong, MethodRef> fakeMethods = new();
    private const int MaxCorlibCandidates = 12;
    private readonly Dictionary<TypeRef, DefinitionRef[]> concrete = new();
    private readonly Dictionary<TypeRef, DefinitionRef[]> candidates = new();
    private readonly Dictionary<(TypeRef, TypeRef), TypeRef[]> hintCandidates = new();
    private readonly Dictionary<TypeRef, DefinitionRef[]> covariantElements = new();
    private readonly Dictionary<DefinitionRef, bool> buildable = new();
    private readonly Dictionary<DefinitionRef, (int RefFields, int TotalFields, int InstanceSize)> complexity = new();

    /// <summary>这个文件的 Unity 版本对应的运行时结构偏移。</summary>
    public VersionOffsets Offsets { get; }

    public WorldIndex(ProgramFacts facts, ManagedTypes types, IReadOnlySet<TypeDef>? initializedTypes = null)
    {
        Facts = facts;
        Types = types;
        memoryBarrier = types.CorlibMethod("System.Threading.Thread", "MemoryBarrier") is { Method.IsStatic: true } barrier
            ? barrier.Method : null;
        Abi = facts.Base.Abi;
        StructAbi = new StructAbi(this);
        Offsets = RuntimeLayout.Of(facts);
        EagerTypes = initializedTypes ?? EagerClassConstruction.Read(facts);
        void Add(ulong address, MethodRef method)
        {
            if (!byAddress.TryGetValue(address, out var list)) byAddress.Add(address, list = []);
            if (!list.Contains(method)) list.Add(method);
            addresses.TryAdd(method, address);
        }
        foreach (var method in facts.Model.Methods.Where(m => m.Address != 0)) Add(method.Address, new MethodRef(method, [], []));
        foreach (var entry in BodiesFirst(facts.Registrations.Entries)) Add(entry.Address, entry.Method!);
    }

    /// <summary>登记着方法的入口，本体在前：反向包装和调整桩也登记着同一个方法，但不是它的方法体，有本体时方法的入口取本体。</summary>
    internal static IEnumerable<CodeEntry> BodiesFirst(IEnumerable<CodeEntry> entries) =>
        entries.Where(e => e.Method is not null && e.Address != 0).OrderBy(e => e.Kind is not (EntryKind.Method or EntryKind.GenericMethod));

    private readonly Dictionary<TypeDef, TypeLayout?> layouts = new();

    /// <summary>类型的布局。每组输入都要重新合成类型，非泛型的布局在本线程留一份，不必每次去取共用缓存的锁。</summary>
    public TypeLayout? Of(DefinitionRef type)
    {
        if (type.Arguments.Count > 0) return Facts.Layouts.Of(type);
        if (!layouts.TryGetValue(type.Definition, out var layout)) layouts.Add(type.Definition, layout = Facts.Layouts.Of(type));
        return layout;
    }

    // 同一托管入口的折叠方法共享栅栏语义。未登记的零地址不代表同一入口。
    private readonly MethodDef? memoryBarrier;
    public bool IsMemoryBarrier(ulong address) => address != 0 && address == memoryBarrier?.Address;
    public bool IsMemoryBarrier(MethodRef callee) => callee.Method == memoryBarrier
        || addresses.TryGetValue(callee, out var address) && IsMemoryBarrier(address);

    public ProgramFacts Facts { get; }
    public ManagedTypes Types { get; }
    public IManagedAbi Abi { get; }
    public StructAbi StructAbi { get; }
    public IReadOnlySet<TypeDef> EagerTypes { get; }

    private Dictionary<(string Type, string Name), MethodDef[]>? internalCalls;

    /// <summary>
    /// 内部调用的注册名（<c>命名空间.外层/类型::方法(形参类型,…)</c>）说的是哪个方法：类型、方法名、形参个数都相同，而且只有一个。分不清或没有时为 null。
    /// </summary>
    public MethodRef? InternalCall(string name)
    {
        if (name.IndexOf("::", StringComparison.Ordinal) is not (> 0 and var colons)) return null;
        internalCalls ??= Facts.Model.Methods.Where(m => (m.ImplAttributes & MethodImplAttributes.InternalCall) != 0)
            .GroupBy(m => (m.Owner.FullName, m.Name)).ToDictionary(g => g.Key, g => g.ToArray());
        var open = name.IndexOf('(', colons);
        var method = open < 0 ? name[(colons + 2)..] : name[(colons + 2)..open];
        if (!internalCalls.TryGetValue((name[..colons].Replace('/', '.').Replace('+', '.'), method), out var named)) return null;
        if (open >= 0)
        {
            var parameters = name[(open + 1)..].TrimEnd(')');
            var count = parameters.Length == 0 ? 0 : parameters.Count(c => c == ',') + 1;
            named = named.Where(m => m.Parameters.Count == count).ToArray();
        }
        return named is [{ GenericParameters.Count: 0, Owner.GenericParameters.Count: 0 } only] ? new(only, [], []) : null;
    }

    /// <summary>开始对照一个方法：伪入口重新编号。编号出现在诊断里，不能随本线程先前判过哪些方法而变。</summary>
    public void BeginMethod()
    {
        fake.Clear();
        fakeMethods.Clear();
    }

    /// <summary>
    /// 方法的代码地址。泛型实例先找自身，再找共享实现（引用类型的实参换成 System.Object，IL2CPP 的共享规则）；
    /// 都没有（抽象、未生成的实例）时分配伪入口。
    /// </summary>
    public ulong CodeAddress(MethodRef method)
    {
        if (Registered(method) is { } registered) return registered;
        if (fake.TryGetValue(method, out var address)) return address;
        address = World.CodeBase + 0x100 + (ulong)fake.Count * 4;
        if (address >= World.CodeBase + World.DelegateTraps) throw new Unsupported("伪入口区已满");
        fake.Add(method, address);
        fakeMethods.Add(address, method);
        return address;
    }

    /// <summary>登记过的代码地址，自身的或共享实现的；没有时为 null。</summary>
    public ulong? Registered(MethodRef method) => addresses.TryGetValue(method, out var address) || Shared(method) is { } shared && addresses.TryGetValue(shared, out address) ? address : null;

    /// <summary>
    /// 共享形式：引用类型的实参换成 System.Object，枚举换成同底层类型的 System.Int32Enum 等（IL2CPP 合成的共享枚举），
    /// 值类型泛型实例的实参递归处理；与原方法相同时为 null。
    /// </summary>
    private MethodRef? Shared(MethodRef method)
    {
        TypeRef Canonical(TypeRef type) => ManagedTypes.IsReferenceType(type) ? Types.Object
            : type is DefinitionRef { Definition.IsEnum: true } e ? Types.Corlib($"System.{ManagedTypes.PrimitiveName(ManagedTypes.Underlying(e))}Enum")
            : type is DefinitionRef { Arguments.Count: > 0 } d ? d with { Arguments = d.Arguments.Select(Canonical).ToArray() } : type;
        var shared = method with { TypeArguments = method.TypeArguments.Select(Canonical).ToArray(), MethodArguments = method.MethodArguments.Select(Canonical).ToArray() };
        return shared.Equals(method) ? null : shared;
    }

    /// <summary>type 的虚表第 slot 项，按 type 的实参实例化；槽位为空时为 null。</summary>
    public static MethodRef? VTableEntry(DefinitionRef type, int slot) =>
        slot < type.Definition.VTable.Count && type.Definition.VTable[slot] is { } entry ? Instantiate(entry, type) : null;

    /// <summary>
    /// 虚表条目在 within 中的实例：元数据以 MethodDef 编码的条目没有类实参，取 within 继承链上该所有者的实例；
    /// 以 MethodRef 编码的条目的实参按 within 的泛型参数代入。
    /// </summary>
    public static MethodRef Instantiate(MethodRef method, DefinitionRef within)
    {
        if (method.TypeArguments.Count == 0 && method.Method.Owner.GenericParameters.Count > 0)
        {
            for (TypeRef? current = within; current is DefinitionRef c; current = c.Definition.BaseType?.Substitute(c.Arguments, []))
                if (c.Definition == method.Method.Owner) return method with { TypeArguments = c.Arguments };
            throw new Unsupported($"无法在 {within} 中实例化 {method}");
        }
        return method with { TypeArguments = method.TypeArguments.Select(a => a.Substitute(within.Arguments, [])).ToArray() };
    }

    /// <summary>
    /// 运行时类型是 type 的对象能不能当成 target 用。对象头里是值类型时它是装箱的值，也是 object、ValueType 和它实现的接口的实例；
    /// 装箱的 T 又是 Nullable&lt;T&gt; 的实例（ECMA-335 III.4.6）。
    /// </summary>
    public bool IsInstance(TypeRef type, TypeRef target) =>
        Types.IsAssignable(type, target) || !ManagedTypes.IsReferenceType(type) && (Types.IsBoxAssignable(type, target)
            || target is DefinitionRef { Definition.FullName: "System.Nullable", Arguments: [var inner] } && inner.Equals(type));

    /// <summary>单元用：把一个入口当成没有登记，原生调用它时照机器码走进去。方法到入口的对应不变。</summary>
    internal void Unregister(ulong address) => byAddress.Remove(address);

    /// <summary>单元用：把一个方法的入口换到另一个方法的入口上，原来的入口不再登记。</summary>
    internal void Merge(MethodRef method, MethodRef into)
    {
        Unregister(CodeAddress(method));
        addresses[method] = CodeAddress(into);
    }

    /// <summary>单元用：再登记一个方法在这个入口上，与链接器把相同的机器码折叠在一起一样。</summary>
    internal void Fold(ulong address, MethodRef method, bool first) => byAddress[address] = first ? [method, .. MethodsAt(address)] : [.. MethodsAt(address), method];

    /// <summary>地址上的方法（ICF 合并的全部所有者，或伪入口对应的方法）。</summary>
    public IReadOnlyList<MethodRef> MethodsAt(ulong address) =>
        fakeMethods.TryGetValue(address, out var method) ? [method] : byAddress.TryGetValue(address, out var list) ? list : [];

    /// <summary>
    /// 作为 type 类型输入对象的候选（只增不减，选候选时即排除不可合成的类）：
    /// - 声明类型为 System.Object 时维持既有规则（排除 string 与 mscorlib 其余类，保留 System.Object 自身）；
    /// - 声明类型为抽象类、接口或其他类型时不再排除 mscorlib，保留全部可合成的非 mscorlib 候选，
    ///   并按字段复杂度（引用字段数、总字段数、实例大小、原元数据序）确定性补充至多 MaxCorlibCandidates 个可合成的 mscorlib 候选。
    /// </summary>
    public DefinitionRef[] Candidates(TypeRef type)
    {
        if (candidates.TryGetValue(type, out var found)) return found;
        if (type.Equals(Types.Object))
        {
            found = Concrete(type)
                .Where(c => (!c.Equals(Types.String) && c.Definition.Assembly != "mscorlib.dll" || c.Equals(Types.Object)) && IsBuildable(c))
                .ToArray();
        }
        else
        {
            found = SelectCandidates(Concrete(type));
        }
        candidates.Add(type, found);
        return found;
    }

    /// <summary>
    /// 引用数组协变输入的可选真子类元素类型（仅引用类型元素，排除声明元素类型自身及不可合成类型）。
    /// </summary>
    public DefinitionRef[] CovariantArrayElements(TypeRef elementType)
    {
        if (covariantElements.TryGetValue(elementType, out var found)) return found;
        if (!ManagedTypes.IsReferenceType(elementType))
        {
            covariantElements.Add(elementType, []);
            return [];
        }
        IEnumerable<DefinitionRef> pool = elementType.Equals(Types.Object)
            ? Candidates(elementType).Prepend(Types.String)
            : Candidates(elementType);
        found = pool.Where(c => !c.Equals(elementType) && IsBuildable(c)).Distinct().ToArray();
        covariantElements.Add(elementType, found);
        return found;
    }

    private DefinitionRef[] SelectCandidates(IEnumerable<DefinitionRef> source)
    {
        var nonCorlib = new List<DefinitionRef>();
        var corlib = new List<(DefinitionRef Type, (int RefFields, int TotalFields, int InstanceSize) Cost, int Order)>();
        var order = 0;
        foreach (var c in source)
        {
            order++;
            if (!IsBuildable(c)) continue;
            if (c.Definition.Assembly != "mscorlib.dll") nonCorlib.Add(c);
            else corlib.Add((c, Complexity(c), order));
        }
        if (corlib.Count > MaxCorlibCandidates)
        {
            corlib.Sort(static (a, b) =>
            {
                var cmp = a.Cost.RefFields.CompareTo(b.Cost.RefFields);
                if (cmp != 0) return cmp;
                cmp = a.Cost.TotalFields.CompareTo(b.Cost.TotalFields);
                if (cmp != 0) return cmp;
                cmp = a.Cost.InstanceSize.CompareTo(b.Cost.InstanceSize);
                if (cmp != 0) return cmp;
                return a.Order.CompareTo(b.Order);
            });
            corlib.RemoveRange(MaxCorlibCandidates, corlib.Count - MaxCorlibCandidates);
        }
        foreach (var item in corlib) nonCorlib.Add(item.Type);
        return nonCorlib.ToArray();
    }

    /// <summary>判断候选类是否具备完整布局与可合成字段，在选候选阶段即剔除不可构造类型。</summary>
    public bool IsBuildable(DefinitionRef type)
    {
        if (buildable.TryGetValue(type, out var cached)) return cached;
        // 每条字段路径都要求可构造。每个闭合类型在本次检查中展开一次，任一失败直接传至根。
        // 环中的中间结果依赖尚未检查完的字段，只有根的最终结论可以跨检查复用。
        return buildable[type] = CheckBuildable(type, []);
    }

    private bool CheckBuildable(DefinitionRef type, HashSet<TypeRef> visited)
    {
        if (!visited.Add(type)) return true;
        if (type.Equals(Types.String)) return true;
        if (type.Definition.Name == "<Module>") return false;
        if (!HasKlassLayout(type)) return false;
        if (DelegateModel.Invoke(type) is not null) return true;
        for (TypeRef? current = type; current is DefinitionRef c; current = c.Definition.BaseType?.Substitute(c.Arguments, []))
        {
            var layout = Facts.Layouts.Of(c);
            if (layout is null) return false;
            foreach (var slot in layout.Fields)
            {
                var fieldType = slot.Type.Substitute(c.Arguments, []);
                if (!IsBuildableField(fieldType, visited)) return false;
            }
        }
        return true;
    }

    // 布局关系可以成环，例如类型实现自己的嵌套接口。与 Klass 一样按闭合类型去重，
    // 单独记录已检查的布局，避免字段构造的 visited 提前跳过根类型或漏查其他分支。
    private bool HasKlassLayout(DefinitionRef root)
    {
        var pending = new Stack<DefinitionRef>();
        var seen = new HashSet<DefinitionRef>();
        pending.Push(root);
        while (pending.TryPop(out var type))
        {
            if (!seen.Add(type)) continue;
            if (Facts.Layouts.Of(type) is null) return false;
            var underlying = ManagedTypes.Underlying(type);
            if (!underlying.Equals(type) && (underlying is not DefinitionRef ud || Facts.Layouts.Of(ud) is null))
                return false;
            if (type.Definition.DeclaringType is { } outer)
                pending.Push(new DefinitionRef(outer, type.Arguments.Take(outer.GenericParameters.Count).ToArray()));
            if (type.Definition.BaseType?.Substitute(type.Arguments, []) is DefinitionRef baseType)
                pending.Push(baseType);
            foreach (var pair in type.Definition.InterfaceOffsets)
            {
                if (pair.Interface.Substitute(type.Arguments, []) is not DefinitionRef iface || Facts.Layouts.Of(iface) is null)
                    return false;
                if (iface.Definition.DeclaringType is { } io)
                    pending.Push(new DefinitionRef(io, iface.Arguments.Take(io.GenericParameters.Count).ToArray()));
            }
        }
        return true;
    }

    private bool IsBuildableField(TypeRef fieldType, HashSet<TypeRef> visited)
    {
        switch (Types.Kind(fieldType))
        {
            case TypeKind.Bool or TypeKind.Int or TypeKind.Float or TypeKind.Double:
                return Types.Size(fieldType) > 0;
            case TypeKind.Pointer:
                if (fieldType is ByRefRef b) return IsBuildableField(b.Element, visited);
                return fieldType is PointerRef || Types.Size(fieldType) > 0;
            case TypeKind.Struct:
                if (fieldType is not DefinitionRef sd || Types.Size(sd) <= 0 || Facts.Layouts.Of(sd) is not { } sl)
                    return false;
                if (!visited.Add(sd)) return true;
                return HasKlassLayout(sd) && sl.Fields.All(f => IsBuildableField(f.Type.Substitute(sd.Arguments, []), visited));
            case TypeKind.Reference:
                if (fieldType is ArrayRef arr)
                {
                    if (!arr.IsVector) return false;
                    if (arr.Element is DefinitionRef ed && !HasKlassLayout(ed)) return false;
                    return IsBuildableField(arr.Element, visited);
                }
                if (fieldType is DefinitionRef fd
                    && !fd.Definition.IsInterface
                    && (fd.Definition.Attributes & TypeAttributes.Abstract) == 0
                    && !fd.Equals(Types.Object))
                    return buildable.TryGetValue(fd, out var cached) ? cached : CheckBuildable(fd, visited);
                return true;
            default:
                return false;
        }
    }

    private (int RefFields, int TotalFields, int InstanceSize) Complexity(DefinitionRef type)
    {
        if (complexity.TryGetValue(type, out var cached)) return cached;
        if (type.Equals(Types.String)) return complexity[type] = (0, 0, 0);
        var ownLayout = Facts.Layouts.Of(type);
        var instanceSize = ownLayout?.InstanceSize ?? int.MaxValue;
        if (DelegateModel.Invoke(type) is not null) return complexity[type] = (0, 1, instanceSize);
        var refs = 0;
        var total = 0;
        for (TypeRef? current = type; current is DefinitionRef c; current = c.Definition.BaseType?.Substitute(c.Arguments, []))
        {
            if (Facts.Layouts.Of(c) is not { } layout) break;
            foreach (var slot in layout.Fields)
            {
                total++;
                var ft = slot.Type.Substitute(c.Arguments, []);
                if (ManagedTypes.IsReferenceType(ft)) refs++;
            }
        }
        return complexity[type] = (refs, total, instanceSize);
    }

    /// <summary>
    /// 方法 IL 中出现的类型 hint 用作 declared 类型输入时的候选：hint 是可赋给 declared 的具体类时为它自身；
    /// 是接口或抽象类时为 declared 的候选中可赋给 hint 的（使 isinst 接口的分支也能走到）。
    /// </summary>
    public TypeRef[] HintCandidates(TypeRef declared, TypeRef hint)
    {
        if (hintCandidates.TryGetValue((declared, hint), out var found)) return found;
        if (hint is DefinitionRef { Definition: var h } && (h.IsInterface || (h.Attributes & TypeAttributes.Abstract) != 0))
        {
            found = declared.Equals(Types.Object)
                ? Candidates(declared).Where(c => Types.IsAssignable(c, hint)).ToArray<TypeRef>()
                : SelectCandidates(Concrete(declared).Where(c => Types.IsAssignable(c, hint))).ToArray<TypeRef>();
        }
        else if (hint is DefinitionRef hd && Types.IsAssignable(hd, declared) && IsBuildable(hd))
        {
            found = [hd];
        }
        else
        {
            found = [];
        }
        hintCandidates.Add((declared, hint), found);
        return found;
    }

    private static bool Closed(TypeRef type) => type switch
    {
        GenericParameterRef => false,
        DefinitionRef d => d.Arguments.All(Closed),
        ArrayRef a => Closed(a.Element),
        PointerRef p => Closed(p.Element),
        ByRefRef r => Closed(r.Element),
        _ => true,
    };

    /// <summary>可赋给 type 的具体类：非抽象、非泛型定义的类（按类型序号），以及程序中实际存在的封闭泛型实例（按运行时类型表的顺序）。</summary>
    public DefinitionRef[] Concrete(TypeRef type)
    {
        if (concrete.TryGetValue(type, out var found)) return found;
        static bool IsClass(TypeDef t) => !t.IsInterface && (t.Attributes & TypeAttributes.Abstract) == 0 && !t.IsValueType;
        found = Facts.Model.Types
            .Where(t => IsClass(t) && t.GenericParameters.Count == 0)
            .Select(t => new DefinitionRef(t, []))
            .Concat(Facts.Model.RuntimeTypes.OfType<DefinitionRef>().Where(d => d.Arguments.Count > 0 && IsClass(d.Definition) && Closed(d) && !FieldLayouts.IsFullyShared(d)).Distinct())
            .Where(t => Types.IsAssignable(t, type)).ToArray();
        concrete.Add(type, found);
        return found;
    }
}

/// <summary>SplitMix64 随机数（构造廉价：输入合成每个值都新建一个）。</summary>
internal struct SplitMix(ulong state)
{
    public ulong NextUInt64()
    {
        var z = state += 0x9E3779B97F4A7C15UL;
        z = (z ^ (z >> 30)) * 0xBF58476D1CE4E5B9UL;
        z = (z ^ (z >> 27)) * 0x94D049BB133111EBUL;
        return z ^ (z >> 31);
    }

    /// <summary>[0, n) 中的整数（n 很小，取模的偏差可以忽略）。</summary>
    public int Next(int n) => (int)(NextUInt64() % (ulong)n);
    public int Next(int min, int max) => min + Next(max - min);
    public long NextInt64() => (long)NextUInt64();
    public double NextDouble() => (NextUInt64() >> 11) * (1.0 / (1UL << 53));
}

/// <summary>被测方法 IL 中出现的整数常量（含 ±1 与相反数）与类型，用于引导取值。</summary>
internal sealed record Hints(IReadOnlyList<ulong> Constants, IReadOnlyList<TypeRef> Types)
{
    /// <summary>方法拆箱或判断过的值类型：对象输入里要有它们的装箱值，否则拆箱成功的那条路走不到。</summary>
    public IReadOnlyList<TypeRef> Boxed { get; init; } = [];

    /// <summary>其中能装箱的值类型；没有装箱的 Nullable，装的是里面的值。</summary>
    public static IReadOnlyList<TypeRef> Boxable(IEnumerable<TypeRef> types) => [.. types
        .Select(t => t is DefinitionRef { Definition: { FullName: "System.Nullable" }, Arguments: [var inner] } ? inner : t)
        .Where(t => t is DefinitionRef { Definition.IsValueType: true }).Distinct()];
}

/// <summary>
/// 两侧共用的合成运行时（每个用例一份）：按 IL2CPP 运行时布局在 Runtime 区合成 Il2CppClass、MethodInfo、FieldInfo、字符串、
/// 静态字段块与输入对象图。合成是惰性的、按键记忆的，两侧拿到的地址相同；Runtime 区的这份字节是初始状态，
/// 执行中的写入只落在各侧自己的内存上。执行期间的分配在 Heap 区由各侧按同一规则进行（见 <see cref="Side"/>）。
/// 输入取值由 (用例种子, 键) 的稳定散列决定，与合成顺序无关。
/// </summary>
internal sealed partial class World
{
    public const ulong RuntimeBase = 0x7000_0000_0000, RuntimeSize = 0x100_0000;
    public const ulong HeapBase = 0x7100_0000_0000, HeapSize = 0x100_0000;
    /// <summary>异常对象：不计入比较（判空、越界等检查在原生侧由 helper 直接抛出，没有对应的分配）。</summary>
    public const ulong ExceptionBase = 0x7180_0000_0000, ExceptionSize = 0x10_0000;
    public const ulong StackBase = 0x7200_0000_0000, StackSize = 0x10_0000;
    /// <summary>伪代码区：返回哨兵与无实现方法的伪入口（执行到这里即被钩子截获）。</summary>
    public const ulong CodeBase = 0x7300_0000_0000, CodeSize = 0x10_0000;
    /// <summary>代码区里委托陷阱的起点，之前放没有机器码的方法的伪入口。</summary>
    public const ulong DelegateTraps = 0x80000;
    public const ulong Sentinel = CodeBase;
    public const int MaxDepth = 3;

    /// <summary>Runtime 区已合成部分的字节（按需增长，上限 RuntimeSize）。</summary>
    private byte[] runtime = new byte[0x4_0000];
    private ulong top = RuntimeBase + 0x100;
    private readonly Dictionary<TypeRef, ulong> klasses = new();
    private readonly Dictionary<ulong, TypeRef> klassTypes = new();
    private readonly Dictionary<MethodRef, ulong> methodInfos = new();
    private readonly Dictionary<ulong, MethodRef> methodInfoOwners = new();
    private readonly Dictionary<FieldRef, ulong> fieldInfos = new();
    private readonly Dictionary<string, ulong> strings = new();
    private readonly Dictionary<(int, TypeRef), ulong> returns = new();
    private readonly HashSet<FieldRef> preparedStatics = new();
    private readonly int seed;
    private readonly HashSet<TypeRef> uninitialized = new();

    private readonly TypeRef? initializedOwner;
    private readonly InputOverrides? overrides;

    /// <summary>
    /// hints：被测方法用到的常量与类型（取值时优先尝试，使比较、类型检查的各分支都有机会走到）。
    /// initializedOwner：按 CLR 的保证在被测方法执行时已经（或正在）初始化的类型，不会被选为未初始化。
    /// overrides：定向补跑时的取值覆盖；基础用例传入 null，行为完全不变。
    /// </summary>
    public World(WorldIndex index, int seed, Hints hints, TypeRef? initializedOwner, InputOverrides? overrides = null)
    {
        Index = index;
        this.seed = seed;
        Hints = hints;
        this.initializedOwner = initializedOwner;
        this.overrides = overrides;
    }

    public Hints Hints { get; }

    public WorldIndex Index { get; }
    public ManagedTypes Types => Index.Types;
    private WorldIndex Layouts => Index;
    /// <summary>当前执行侧：合成的字节同时写入它的内存。</summary>
    public Side? Active { get; set; }
    /// <summary>被测方法的执行预算，同一个方法的各组输入共用。</summary>
    public ExecutionBudget Budget { get; init; } = new();
    /// <summary>为这组输入合成运行时类型、方法表等花掉的步数。同一组输入的两侧共用一份，只算一次。</summary>
    public long SynthesisSteps => (long)(top - RuntimeBase) / 128;

    public ulong RuntimeTop => top;
    public ReadOnlySpan<byte> RuntimeBytes => runtime.AsSpan(0, (int)(top - RuntimeBase));

    public static bool Compared(ulong address) =>
        address - RuntimeBase < RuntimeSize || address - HeapBase < HeapSize;

    /// <summary>一次读取最多越过已有内容多远。</summary>
    private const ulong Beyond = 0x100;

    /// <summary>
    /// 先执行的一侧读到了运行时区已有内容的末尾之外。离末尾不远时把那一段也算作已有内容，是零：以后合成的东西往后放，
    /// 另一侧在同一地址读到的还是零。离得太远的给出假，那里以后会放什么说不准。
    /// </summary>
    public bool Claim(ulong address, int size)
    {
        if (address - RuntimeBase >= RuntimeSize || address + (ulong)size <= top) return true;
        if (address + (ulong)size - top > Beyond) return false;
        Reserve((int)(address + (ulong)size - top), 1);
        return true;
    }

    /// <summary>比较时的初始值：Runtime 区取合成内容，Heap 区为 0。</summary>
    public byte Initial(ulong address) => address - RuntimeBase < (ulong)runtime.Length ? runtime[address - RuntimeBase] : (byte)0;

    /// <summary>由（种子, 键）决定的随机数源：FNV-1a 64 位散列作为 SplitMix64 的初始状态（终混避免相近的键得到相关的序列）。</summary>
    public SplitMix Rng(string key)
    {
        var hash = 14695981039346656037UL;
        foreach (var c in seed.ToString(System.Globalization.CultureInfo.InvariantCulture)) hash = (hash ^ c) * 1099511628211UL;
        hash = (hash ^ ':') * 1099511628211UL;
        foreach (var c in key) hash = (hash ^ c) * 1099511628211UL;
        return new SplitMix(hash);
    }

    // —— Runtime 区的分配与写入 ——

    private ulong Reserve(int size, int alignment = 16)
    {
        top = (top + (ulong)alignment - 1) & ~((ulong)alignment - 1);
        var address = top;
        top += (ulong)Math.Max(size, 1);
        if (top - RuntimeBase > RuntimeSize) throw new Unsupported("合成运行时区已满");
        if (top - RuntimeBase > (ulong)runtime.Length) System.Array.Resize(ref runtime, (int)Math.Min(RuntimeSize, Math.Max(top - RuntimeBase, (ulong)runtime.Length * 2)));
        return address;
    }

    private void Put(ulong address, ReadOnlySpan<byte> bytes)
    {
        bytes.CopyTo(runtime.AsSpan((int)(address - RuntimeBase)));
        Active?.Synthesized(address, bytes);
    }

    public void Put64(ulong address, ulong value) { Span<byte> b = stackalloc byte[8]; BinaryPrimitives.WriteUInt64LittleEndian(b, value); Put(address, b); }
    private void Put32(ulong address, uint value) { Span<byte> b = stackalloc byte[4]; BinaryPrimitives.WriteUInt32LittleEndian(b, value); Put(address, b); }
    private void Put16(ulong address, ushort value) { Span<byte> b = stackalloc byte[2]; BinaryPrimitives.WriteUInt16LittleEndian(b, value); Put(address, b); }
    private void Put8(ulong address, byte value) => Put(address, [value]);

    private void PutValue(ulong address, ulong bits, int bytes)
    {
        Span<byte> b = stackalloc byte[8];
        BinaryPrimitives.WriteUInt64LittleEndian(b, bits);
        Put(address, b[..bytes]);
    }

    private ulong CString(string text)
    {
        var bytes = Encoding.UTF8.GetBytes(text + "\0");
        var address = Reserve(bytes.Length, 8);
        Put(address, bytes);
        return address;
    }

    // —— 运行时结构 ——

    /// <summary>klass 对应的托管类型；不是合成的 klass 时为 null。</summary>
    public TypeRef? TypeOfKlass(ulong klass) => klassTypes.GetValueOrDefault(klass);

    /// <summary>类在用例开始时是否尚未运行静态构造（只对有静态构造的类成立）。</summary>
    public bool Uninitialized(TypeRef type)
    {
        Klass(type);
        return uninitialized.Contains(type);
    }

    /// <summary>Il2CppType*：即 &amp;klass->byval_arg。</summary>
    public ulong TypePointer(TypeRef type) => Klass(type) + RuntimeLayout.ClassByvalArg;

    /// <summary>RuntimeTypeHandle（Il2CppType*）对应的类型。</summary>
    public TypeRef TypeOfHandle(ulong handle) =>
        TypeOfKlass(handle - RuntimeLayout.ClassByvalArg) ?? throw new Unsupported($"0x{handle:x} 不是合成的类型句柄");

    public ulong Klass(TypeRef type)
    {
        if (klasses.TryGetValue(type, out var klass)) return klass;
        IReadOnlyList<MethodRef?> vtable;
        DefinitionRef? definition = null;
        switch (type)
        {
            case DefinitionRef d:
                definition = d;
                // 实例化不了的条目留空：用到时原生侧读到 0 而出错，判为不可检查
                vtable = Enumerable.Range(0, d.Definition.VTable.Count).Select(i =>
                {
                    try { return WorldIndex.VTableEntry(d, i); }
                    catch (Unsupported) { return null; }
                }).ToArray();
                break;
            case ArrayRef { IsVector: true }:
                vtable = Types.Corlib("System.Array").Definition.VTable;
                break;
            default:
                throw new Unsupported($"类型 {type} 的 klass");
        }
        klass = Reserve(RuntimeLayout.ClassVtable + vtable.Count * RuntimeLayout.VirtualInvokeDataSize, 8);
        klasses.Add(type, klass);
        klassTypes.Add(klass, type);

        var name = definition?.Definition.Name ?? type.ToString();
        Put64(klass + RuntimeLayout.ClassImage, klass);
        Put64(klass + 0x10, CString(name));
        Put64(klass + 0x18, CString(definition?.Definition.Namespace ?? ""));
        Put8(klass + RuntimeLayout.ClassByvalArg + 0xA, TypeEnum(type));
        Put64(klass + RuntimeLayout.ClassKlass, klass);
        // 提前构造的类型和独立证明无外部效果的类型共用已初始化状态。
        var pending = definition is { } withCctor && withCctor.Definition.Methods.Any(m => m.Name == ".cctor") && !type.Equals(initializedOwner)
            && !Index.EagerTypes.Contains(withCctor.Definition)
            && (overrides?.ForceUninitializedClasses == true || Rng($"cctor:{type}").Next(3) == 0);
        if (pending) uninitialized.Add(type);
        var rl = Index.Offsets;
        Put32(klass + rl.ClassCctorStarted, pending ? 0u : 1);
        Put32(klass + rl.ClassCctorFinished, pending ? 0u : 1);

        var hierarchy = new List<TypeRef>();
        var flags = rl.Bits.SizeReady | rl.Bits.VtableReady;
        if (type is ArrayRef array)
        {
            var element = Klass(array.Element);
            Put64(klass + RuntimeLayout.ClassElementClass, element);
            Put64(klass + RuntimeLayout.ClassCastClass, element);
            Put64(klass + RuntimeLayout.ClassParent, Klass(Types.Corlib("System.Array")));
            Put32(klass + RuntimeLayout.ClassInstanceSize, RuntimeLayout.ArrayData);
            Put32(klass + rl.ClassElementSize, (uint)StorageSize(array.Element));
            Put8(klass + rl.ClassRank, 1);
            Put32(klass + rl.ClassFlags, (uint)(TypeAttributes.Public | TypeAttributes.Sealed));
            hierarchy.AddRange(Hierarchy(Types.Corlib("System.Array")));
            hierarchy.Add(type);
        }
        else
        {
            var d = definition!;
            var layout = Layouts.Of(d) ?? throw new Unsupported($"类型 {d} 没有布局");
            var underlying = ManagedTypes.Underlying(d);
            // 枚举的 element_class 与 castClass 都是底层类型，拆箱比较的就是 element_class（GlobalMetadata 按 elementTypeIndex 填这两项）。
            var element = underlying.Equals(d) ? klass : Klass(underlying);
            Put64(klass + RuntimeLayout.ClassElementClass, element);
            Put64(klass + RuntimeLayout.ClassCastClass, element);
            if (d.Definition.DeclaringType is { } outer)
                Put64(klass + RuntimeLayout.ClassDeclaringType, Klass(new DefinitionRef(outer, d.Arguments.Take(outer.GenericParameters.Count).ToArray())));
            if (d.Definition.BaseType?.Substitute(d.Arguments, []) is { } baseType) Put64(klass + RuntimeLayout.ClassParent, Klass(baseType));
            Put64(klass + RuntimeLayout.ClassStaticFields, Reserve(Math.Max(layout.StaticSize, 8)));
            Put32(klass + RuntimeLayout.ClassInstanceSize, (uint)layout.InstanceSize);
            Put32(klass + rl.ClassActualSize, (uint)layout.ActualSize);
            Put32(klass + rl.ClassElementSize, d.Definition.IsValueType ? (uint)layout.ValueSize : 8);
            Put32(klass + rl.ClassStaticFieldsSize, (uint)layout.StaticSize);
            Put32(klass + rl.ClassFlags, (uint)d.Definition.Attributes);
            Put32(klass + rl.ClassToken, d.Definition.Token);
            Put8(klass + rl.ClassMinimumAlignment, (byte)layout.MinimumAlignment);
            var offsets = d.Definition.InterfaceOffsets;
            if (offsets.Count > 0)
            {
                var pairs = Reserve(offsets.Count * RuntimeLayout.InterfaceOffsetPairSize, 8);
                for (var i = 0; i < offsets.Count; i++)
                {
                    Put64(pairs + (ulong)(i * RuntimeLayout.InterfaceOffsetPairSize), Klass(offsets[i].Interface.Substitute(d.Arguments, [])));
                    Put32(pairs + (ulong)(i * RuntimeLayout.InterfaceOffsetPairSize + 8), (uint)offsets[i].Offset);
                }
                Put64(klass + RuntimeLayout.ClassInterfaceOffsets, pairs);
                Put16(klass + rl.ClassInterfaceOffsetsCount, (ushort)offsets.Count);
            }
            // 泛型类实例的 RGCTX（Class+0xC0）：内联的泛型类方法经 MethodInfo→klass→rgctx_data 取类（如 IUniTaskSource<T>）。
            if (d.Arguments.Count > 0 && Index.Facts.Registrations.Rgctx.TryGetValue((d.Definition.Assembly, d.Definition.Token), out var classRgctx))
                Put64(klass + RuntimeLayout.ClassRgctxData, RgctxArray(classRgctx, t => t.Substitute(d.Arguments, [])));
            hierarchy.AddRange(Hierarchy(d));
            flags |= rl.Bits.Initialized;
            if (d.Definition.IsEnum) flags |= rl.Bits.Enum;
            if (layout.HasReferences) flags |= rl.Bits.HasReferences;
            if (d.Definition.Methods.Any(m => m.Name == ".cctor")) flags |= rl.Bits.HasCctor;
        }
        Put16(klass + rl.ClassBitflags1, (ushort)flags);
        Put16(klass + rl.ClassVtableCount, (ushort)vtable.Count);
        var chain = Reserve(hierarchy.Count * 8, 8);
        for (var i = 0; i < hierarchy.Count; i++) Put64(chain + (ulong)(i * 8), hierarchy[i].Equals(type) ? klass : Klass(hierarchy[i]));
        Put64(klass + RuntimeLayout.ClassTypeHierarchy, chain);
        Put8(klass + rl.ClassTypeHierarchyDepth, (byte)hierarchy.Count);
        for (var i = 0; i < vtable.Count; i++)
            if (vtable[i] is { } method)
            {
                var entry = klass + (ulong)(RuntimeLayout.ClassVtable + i * RuntimeLayout.VirtualInvokeDataSize);
                Put64(entry, Index.CodeAddress(method));
                Put64(entry + 8, MethodInfo(method));
            }
        return klass;
    }

    /// <summary>从 System.Object 到 type 的继承链（接口只有自身）。</summary>
    private static List<TypeRef> Hierarchy(DefinitionRef type)
    {
        var chain = new List<TypeRef>();
        for (TypeRef? current = type; current is DefinitionRef c; current = c.Definition.BaseType?.Substitute(c.Arguments, [])) chain.Add(c);
        chain.Reverse();
        return chain;
    }

    private byte TypeEnum(TypeRef type) => type switch
    {
        ArrayRef => 0x1d,
        DefinitionRef d => ManagedTypes.PrimitiveName(d) switch
        {
            "Boolean" => 0x02, "Char" => 0x03, "SByte" => 0x04, "Byte" => 0x05, "Int16" => 0x06, "UInt16" => 0x07, "Int32" => 0x08, "UInt32" => 0x09,
            "Int64" => 0x0a, "UInt64" => 0x0b, "Single" => 0x0c, "Double" => 0x0d, "IntPtr" => 0x18, "UIntPtr" => 0x19, "Void" => 0x01,
            _ when d.Equals(Types.String) => 0x0e, _ when d.Equals(Types.Object) => 0x1c,
            _ when d.Arguments.Count > 0 => 0x15, _ when d.Definition.IsValueType => 0x11, _ => 0x12,
        },
        _ => 0,
    };

    public ulong MethodInfo(MethodRef method)
    {
        if (methodInfos.TryGetValue(method, out var info)) return info;
        var rl = Index.Offsets;
        info = Reserve(rl.MethodInfoSize, 8);
        methodInfos.Add(method, info);
        methodInfoOwners.Add(info, method);
        var code = Index.CodeAddress(method);
        Put64(info + RuntimeLayout.MethodPointer, code);
        if (rl.HasVirtualMethodPointer) Put64(info + RuntimeLayout.MethodVirtualPointer, code);
        Put64(info + rl.MethodName, CString(method.Method.Name));
        // 调用方几乎不读 MethodInfo 的内容；声明类型合成不了（如未实例化的泛型定义）时 klass 留 0
        try { Put64(info + rl.MethodKlass, Klass(method.DeclaringType)); }
        catch (Unsupported) { }
        Put32(info + rl.MethodToken, method.Method.Token);
        Put16(info + rl.MethodFlags, (ushort)method.Method.Attributes);
        Put16(info + rl.MethodSlot, (ushort)method.Method.Slot);
        Put8(info + rl.MethodParametersCount, (byte)method.Method.Parameters.Count);
        // 热态发布已登记的表。冷态保留空指针，使原生调用方实际执行慢臂。
        if ((seed & 1) == 0 && method.MethodArguments.Count > 0) TryInitMethodRgctx(info);
        return info;
    }

    /// <summary>原生执行到初始化代码时才发布的 RGCTX 槽，与合成时就已经是热态的分开记。</summary>
    private readonly Dictionary<ulong, ulong> initializedRgctx = new();

    /// <summary>同一组输入再执行一次原生之前，把上一次执行中发布的 RGCTX 撤掉：映像里的元数据槽已经复原，两者的冷热要一致。</summary>
    public void ForgetInitializedRgctx()
    {
        foreach (var slot in initializedRgctx.Keys) Put64(slot, 0);
    }

    /// <summary>执行中初始化方法的 RGCTX；再执行一次时得到同一张表。</summary>
    public bool InitMethodRgctx(ulong info)
    {
        var slot = info + Index.Offsets.MethodRgctxData;
        if (initializedRgctx.TryGetValue(slot, out var known)) { Put64(slot, known); return true; }
        var cold = MethodOfInfo(info) is not null && BinaryPrimitives.ReadUInt64LittleEndian(runtime.AsSpan((int)(slot - RuntimeBase))) == 0;
        if (!TryInitMethodRgctx(info)) return false;
        if (cold) initializedRgctx.Add(slot, BinaryPrimitives.ReadUInt64LittleEndian(runtime.AsSpan((int)(slot - RuntimeBase))));
        return true;
    }

    public bool TryInitMethodRgctx(ulong info)
    {
        if (MethodOfInfo(info) is not { MethodArguments.Count: > 0 } method
            || !Index.Facts.Registrations.Rgctx.TryGetValue((method.Method.Owner.Assembly, method.Method.Token), out var entries))
            return false;
        var slot = info + Index.Offsets.MethodRgctxData;
        if (BinaryPrimitives.ReadUInt64LittleEndian(runtime.AsSpan((int)(slot - RuntimeBase))) == 0)
        {
            // 先合成各槽再发布。Put64 同步到当前执行侧，元数据簿记不进入写入日志。
            var array = RgctxArray(entries, t => t.Substitute(method.TypeArguments, method.MethodArguments));
            Put64(slot, array);
        }
        return true;
    }

    private int rgctxDepth;

    /// <summary>RGCTX 数组：按元数据的 RGCTX 定义代入实参（内联的泛型代码经它取类、类型与方法）。实例化不了的条目留 0。</summary>
    private ulong RgctxArray(RgctxEntry[] entries, Func<TypeRef, TypeRef> close)
    {
        var array = Reserve(8 * Math.Max(entries.Length, 1), 8);
        if (rgctxDepth >= 3) return array;
        rgctxDepth++;
        try
        {
            for (var i = 0; i < entries.Length; i++)
            {
                try
                {
                    Put64(array + (ulong)(8 * i), entries[i] switch
                    {
                        { Kind: RgctxKind.Class, Value: TypeRef t } => Klass(close(t is ByRefRef r ? r.Element : t)),
                        { Kind: RgctxKind.Type, Value: TypeRef t } => TypePointer(close(t)),
                        { Kind: RgctxKind.Array, Value: TypeRef t } => Klass(new ArrayRef(close(t is ByRefRef r ? r.Element : t), 1)),
                        { Kind: RgctxKind.Method, Value: MethodRef m } => MethodInfo(m with { TypeArguments = m.TypeArguments.Select(close).ToArray(), MethodArguments = m.MethodArguments.Select(close).ToArray() }),
                        { Kind: RgctxKind.Constrained, Value: ValueTuple<TypeRef, MethodRef> c } => ConstrainedInfo(close(c.Item1),
                            c.Item2 with { TypeArguments = c.Item2.TypeArguments.Select(close).ToArray(), MethodArguments = c.Item2.MethodArguments.Select(close).ToArray() }),
                        _ => 0,
                    });
                }
                catch (Unsupported) { }
            }
        }
        finally { rgctxDepth--; }
        return array;
    }

    // constrained RGCTX 的类型/接口对来自注册表；运行时身份从现有虚表模型取，不使用恢复器选择的调用目标。
    private ulong ConstrainedInfo(TypeRef receiver, MethodRef contract)
    {
        if (receiver is not DefinitionRef { Definition.IsValueType: true } type || !contract.Method.Owner.IsInterface || contract.Method.Slot < 0) return 0;
        var pair = type.Definition.InterfaceOffsets.FirstOrDefault(p => p.Interface.Substitute(type.Arguments, []).Equals(contract.DeclaringType));
        if (pair.Interface is null || WorldIndex.VTableEntry(type, pair.Offset + contract.Method.Slot) is not { } implementation) return 0;
        return MethodInfo(implementation with { MethodArguments = contract.MethodArguments });
    }

    /// <summary>合成的 MethodInfo 对应的方法；不是合成的时为 null。</summary>
    public MethodRef? MethodOfInfo(ulong info) => methodInfoOwners.GetValueOrDefault(info);

    public ulong FieldInfo(FieldRef field)
    {
        if (fieldInfos.TryGetValue(field, out var info)) return info;
        info = Reserve(0x20, 8);
        fieldInfos.Add(field, info);
        Put64(info + RuntimeLayout.FieldName, CString(field.Field.Name));
        Put64(info + RuntimeLayout.FieldParent, Klass(field.DeclaringType));
        Put32(info + RuntimeLayout.FieldOffset, (uint)FieldOffset(field));
        return info;
    }

    /// <summary>元数据槽位初始化后的值。</summary>
    public ulong SlotValue(Usage usage) => usage.Kind switch
    {
        UsageKind.TypeInfo => Klass((TypeRef)usage.Value),
        UsageKind.Il2CppType => TypePointer((TypeRef)usage.Value),
        UsageKind.MethodDef or UsageKind.MethodRef => MethodInfo((MethodRef)usage.Value),
        UsageKind.FieldInfo => FieldInfo((FieldRef)usage.Value),
        UsageKind.StringLiteral => String((string)usage.Value),
        _ => throw new Unsupported($"槽位种类 {usage.Kind}"),
    };

    // —— 字段与取值 ——

    /// <summary>字段相对对象起始（引用类型含对象头）或静态字段块的偏移。</summary>
    /// <summary>GetReference 的实参（一个 Span）里首元素的引用。</summary>
    public ulong SpanReference(MethodRef getReference, byte[] span)
    {
        var type = (DefinitionRef)getReference.Concrete(getReference.Method.Parameters[0].Type);
        return BitConverter.ToUInt64(span, FieldOffset(new(ContractIntrinsics.SpanPointer(type.Definition)!, type)) - RuntimeLayout.ObjectHeaderSize);
    }

    public int FieldOffset(FieldRef field)
    {
        if (field.DeclaringType is not DefinitionRef owner || Layouts.Of(owner)?.Field(field.Field) is not { } slot)
            throw new Unsupported($"字段 {field} 没有布局");
        return slot.Offset;
    }

    public TypeRef FieldType(FieldRef field) => field.Field.Type.Substitute(field.DeclaringType is DefinitionRef d ? d.Arguments : [], []);

    /// <summary>值在内存中占的字节数（引用为 8）。</summary>
    public int StorageSize(TypeRef type) => ManagedTypes.IsReferenceType(type) || type is PointerRef or ByRefRef ? 8 : Types.Size(type) is var size and > 0 ? size : throw new Unsupported($"类型 {type} 的大小");

    public ulong StaticAddress(FieldRef field)
    {
        // 合成类型时存储区可能换成更大的数组，要在取它之前做完。
        var slot = Klass(field.DeclaringType) + RuntimeLayout.ClassStaticFields - RuntimeBase;
        var block = BinaryPrimitives.ReadUInt64LittleEndian(runtime.AsSpan((int)slot, 8));
        return block + (ulong)FieldOffset(field);
    }

    /// <summary>给方法会读写的静态字段填入初值（其余静态字段保持 0，避免合成整个类型闭包）。</summary>
    public void PrepareStatic(FieldRef field)
    {
        if (!preparedStatics.Add(field)) return;
        var address = StaticAddress(field);
        Fill(address, FieldType(field), $"static:{field}", 0);
    }

    private void Fill(ulong address, TypeRef type, string key, int depth)
    {
        if (Types.Kind(type) == TypeKind.Struct)
        {
            RegisterValue(address, type);
            if (type is not DefinitionRef d || Layouts.Of(d) is not { } layout) throw new Unsupported($"结构 {type} 的布局");
            foreach (var slot in layout.Fields)
                Fill(address + (ulong)(slot.Offset - RuntimeLayout.ObjectHeaderSize), slot.Type.Substitute(d.Arguments, []), $"{key}.{slot.Field.Name}", depth);
            return;
        }
        PutValue(address, Value(type, key, depth), StorageSize(type));
    }

    /// <summary>type 类型的一个输入值（整数、浮点的位型，或对象地址）。key 决定取值。</summary>
    public ulong Value(TypeRef type, string key, int depth)
    {
        var rng = Rng(key);
        switch (Types.Kind(type))
        {
            case TypeKind.Bool:
                if (TryOverrideInt(key, depth, out var forcedBool)) return forcedBool != 0 ? 1UL : 0UL;
                return (ulong)rng.Next(2);
            case TypeKind.Int:
            {
                var bits = Types.Bits(type);
                var mask = bits == 64 ? ulong.MaxValue : (1UL << bits) - 1;
                if (TryOverrideInt(key, depth, out var forcedInt)) return forcedInt & mask;
                // 方法中的常量（含 ±1）优先：比较的两个分支、枚举的特定成员都靠它走到；调用的返回值常与常量比较（如 Count() == 1），更多地取常量
                if (Hints.Constants.Count > 0 && rng.Next(key.StartsWith("return", StringComparison.Ordinal) ? 2 : 3) == 0)
                    return Hints.Constants[rng.Next(Hints.Constants.Count)] & mask;
                if (ManagedTypes.Underlying(type) != type && type is DefinitionRef { Definition: var e } && rng.Next(3) != 0
                    && e.Fields.Where(f => f.IsStatic && f.Constant is not null).ToArray() is { Length: > 0 } constants)
                    return constants[rng.Next(constants.Length)].Constant switch
                    {
                        ulong u => u, uint u => u, ushort u => u, byte u => u, char u => u,
                        var c => unchecked((ulong)Convert.ToInt64(c)),
                    } & mask;
                ulong[] edges = [0, 1, 2, ulong.MaxValue, 7, 100, 1UL << (bits - 1), (1UL << (bits - 1)) - 1];
                // 同一用例内共用的几个值：让不同来源的整数（参数、字段、返回值）有机会相等
                if (rng.Next(4) == 0) return SharedInteger(rng.Next(3)) & mask;
                return (rng.Next(3) == 0 ? (ulong)rng.NextInt64() : edges[rng.Next(edges.Length)]) & mask;
            }
            case TypeKind.Float:
            {
                if (TryOverrideFloat(key, depth, out var forcedFloat)) return forcedFloat & 0xFFFF_FFFFUL;
                float[] values = [0, 1, -1, 0.5f, 2.5f, 100, -3.25f, float.NaN, 1e-3f];
                return BitConverter.SingleToUInt32Bits(rng.Next(4) == 0 ? (float)(rng.NextDouble() * 200 - 100) : values[rng.Next(values.Length)]);
            }
            case TypeKind.Double:
            {
                if (TryOverrideDouble(key, depth, out var forcedDouble)) return forcedDouble;
                double[] values = [0, 1, -1, 0.5, 2.5, 100, -3.25, double.NaN, 1e-3];
                return BitConverter.DoubleToUInt64Bits(rng.Next(4) == 0 ? rng.NextDouble() * 200 - 100 : values[rng.Next(values.Length)]);
            }
            case TypeKind.Pointer:
                if (type is ByRefRef b) return ValueStorage(b.Element, key);
                if (type is PointerRef) return 0;
                if (TryOverrideInt(key, depth, out var forcedPtr)) return forcedPtr;
                // 原生整数是可复制的位型；非零、高位和负值可区分结构体中的不同指针字段。
                ulong[] pointers = [0, 1, uint.MaxValue, 1UL << 32, 1UL << 63, ulong.MaxValue];
                return pointers[rng.Next(pointers.Length)];
            case TypeKind.Reference:
                if (overrides?.NullArgKey is { } nullKey && key == nullKey) return 0;
                if (overrides is not null && depth == 0 && TryParseReturnKey(key, out var retOrd, out var isDirect) && isDirect)
                {
                    if (overrides.ForceReturnNull && retOrd < overrides.MaxReturnOrdinal) return 0;
                    if (overrides.ForceReturnNonNull && retOrd < overrides.MaxReturnOrdinal)
                        return Object(type, key, depth + 1);
                    if (overrides.ForcedNullReturnOrdinal is { } targetNullOrd)
                    {
                        if (retOrd == targetNullOrd) return 0;
                        if (retOrd < targetNullOrd) return Object(type, key, depth + 1);
                    }
                }
                if (overrides?.ForcedReceiverType is not null && overrides.ReceiverTypeKey == key && depth <= 1)
                    return Object(type, key, depth + 1);
                if (overrides?.ForcedSequenceLength is not null && depth == 0 && (type.Equals(Types.String) || type is ArrayRef { IsVector: true }))
                    return Object(type, key, depth + 1);
                if (depth >= MaxDepth || rng.Next(5) == 0) return 0;
                return Object(type, key, depth + 1);
            default:
                throw new Unsupported($"类型 {type} 的输入值");
        }
    }

    private static bool TryParseReturnKey(string key, out int ordinal, out bool isDirect)
    {
        ordinal = -1;
        isDirect = false;
        if (!key.StartsWith("return", StringComparison.Ordinal) || key.Length <= 6) return false;
        var i = 6;
        var value = 0;
        while (i < key.Length && key[i] is >= '0' and <= '9')
        {
            if (value > 1_000_000) return false;
            value = value * 10 + (key[i] - '0');
            i++;
        }
        if (i == 6) return false;
        ordinal = value;
        isDirect = i == key.Length;
        return isDirect || key[i] == '.';
    }

    private bool MatchesReturnOverride(string key, int depth) =>
        overrides is not null && depth == 0 && TryParseReturnKey(key, out var ordinal, out _) && ordinal < overrides.MaxReturnOrdinal;

    private bool MatchesBoundaryTarget(string key) =>
        overrides is not null && (overrides.TargetKey is { } target
            ? key == target
            : key.StartsWith("arg", StringComparison.Ordinal) || (!overrides.ArgOnly && key.StartsWith("this", StringComparison.Ordinal)));

    private bool TryOverrideInt(string key, int depth, out ulong value)
    {
        if (overrides?.ForcedIntValue is { } forced && MatchesBoundaryTarget(key))
        {
            value = forced;
            return true;
        }
        if (overrides?.ForcedReturnIntValue is { } forcedRet && MatchesReturnOverride(key, depth))
        {
            value = forcedRet;
            return true;
        }
        value = 0;
        return false;
    }

    private bool TryOverrideFloat(string key, int depth, out ulong bits)
    {
        if (overrides?.ForcedFloatBits is { } forced && MatchesBoundaryTarget(key))
        {
            bits = forced;
            return true;
        }
        if (overrides?.ForcedReturnFloatBits is { } forcedRet && MatchesReturnOverride(key, depth))
        {
            bits = forcedRet;
            return true;
        }
        bits = 0;
        return false;
    }

    private bool TryOverrideDouble(string key, int depth, out ulong bits)
    {
        if (overrides?.ForcedDoubleBits is { } forced && MatchesBoundaryTarget(key))
        {
            bits = forced;
            return true;
        }
        if (overrides?.ForcedReturnDoubleBits is { } forcedRet && MatchesReturnOverride(key, depth))
        {
            bits = forcedRet;
            return true;
        }
        bits = 0;
        return false;
    }

    private ulong SharedInteger(int which)
    {
        var rng = Rng($"shared{which}");
        return Hints.Constants.Count > 0 && rng.Next(2) == 0 ? Hints.Constants[rng.Next(Hints.Constants.Count)] : (ulong)rng.Next(-2, 16);
    }

    /// <summary>declared 类型（或其具体子类）的输入对象；字符串、数组按内容合成。</summary>
    public ulong Object(TypeRef declared, string key, int depth)
    {
        var rng = Rng(key + "#type");
        if (overrides?.ForcedReceiverType is { } forcedReceiver && overrides.ReceiverTypeKey == key)
            return forcedReceiver.Equals(Types.String) ? String(RandomText(rng)) : Instance(forcedReceiver, key, depth);
        if (declared.Equals(Types.String))
            return String(overrides?.ForcedSequenceLength is { } strLen && depth <= 2 ? RandomText(rng, strLen) : RandomText(rng));
        if (declared is ArrayRef { IsVector: true } array)
        {
            var length = overrides?.ForcedSequenceLength is { } arrLen
                && (depth <= 1 || depth == 2 && !ManagedTypes.IsReferenceType(array.Element))
                ? arrLen : rng.Next(4);
            var actual = PickArrayType(array, rng);
            return Array(actual, key, depth, length);
        }
        var type = declared;
        // 提示类型可作为 declared 的值时直接取用；是接口或抽象类时，取 declared 的具体子类中同时满足它的
        var hinted = Hints.Types.Select(t => Index.HintCandidates(declared, t)).Where(c => c.Length > 0).ToArray();
        var boxes = Hints.Boxed.Where(t => !SharedTypes.IsVariableSized(t) && Types.IsBoxAssignable(t, declared) && t is DefinitionRef boxed && Index.IsBuildable(boxed)).Select(t => new[] { t }).ToArray();
        // 两类分开抽，拆箱的类型多时不挤掉引用类型。
        if (boxes.Length > 0 && (hinted.Length == 0 || rng.Next(2) == 0)) hinted = boxes;
        if (hinted.Length > 0 && rng.Next(2) == 0)
        {
            var group = hinted[rng.Next(hinted.Length)];
            type = group[rng.Next(group.Length)];
        }
        else if (declared is not DefinitionRef { Definition: { IsInterface: false } d } || (d.Attributes & TypeAttributes.Abstract) != 0 || declared.Equals(Types.Object))
        {
            var candidates = Index.Candidates(declared);
            if (candidates.Length == 0) return 0;
            type = candidates[rng.Next(candidates.Length)];
        }
        if (type.Equals(Types.String))
            return String(overrides?.ForcedSequenceLength is { } chosenStrLen && depth <= 2 ? RandomText(rng, chosenStrLen) : RandomText(rng));
        return type is DefinitionRef concrete ? Instance(concrete, key, depth) : throw new Unsupported($"对象 {type} 的布局");
    }

    private ArrayRef PickArrayType(ArrayRef declared, SplitMix rng)
    {
        var subtypes = Index.CovariantArrayElements(declared.Element);
        if (subtypes.Length > 0 && rng.Next(3) == 0)
            return new ArrayRef(subtypes[rng.Next(subtypes.Length)], 1);
        return declared;
    }

    /// <summary>恰为 type 类型的输入对象（字段按键取值）。</summary>
    public ulong Instance(DefinitionRef type, string key, int depth)
    {
        if (DelegateModel.Invoke(type) is { } invoke) return DelegateInstance(type, invoke, key, depth);
        if (Layouts.Of(type) is not { } layout) throw new Unsupported($"对象 {type} 的布局");
        var address = Reserve(layout.InstanceSize, 8);
        Put64(address + RuntimeLayout.ObjectKlass, Klass(type));
        for (TypeRef? current = type; current is DefinitionRef c; current = c.Definition.BaseType?.Substitute(c.Arguments, []))
            foreach (var slot in Layouts.Of(c)!.Fields)
                Fill(address + (ulong)slot.Offset, slot.Type.Substitute(c.Arguments, []), $"{key}.{slot.Field.Name}", depth);
        return address;
    }

    private ulong Array(ArrayRef type, string key, int depth, int length)
    {
        var size = StorageSize(type.Element);
        var address = Reserve(RuntimeLayout.ArrayData + length * size, 8);
        Put64(address + RuntimeLayout.ObjectKlass, Klass(type));
        Put64(address + RuntimeLayout.ArrayMaxLength, (ulong)length);
        for (var i = 0; i < length; i++) Fill(address + (ulong)(RuntimeLayout.ArrayData + i * size), type.Element, $"{key}[{i}]", depth);
        return address;
    }

    private static string RandomText(SplitMix rng)
    {
        const string alphabet = "ab/_.\\0Z";
        return rng.Next(6) == 0 ? "" : new string(Enumerable.Range(0, rng.Next(1, 7)).Select(_ => alphabet[rng.Next(alphabet.Length)]).ToArray());
    }

    private static string RandomText(SplitMix rng, int fixedLength)
    {
        const string alphabet = "ab/_.\\0Z";
        return new string(Enumerable.Range(0, fixedLength).Select(_ => alphabet[rng.Next(alphabet.Length)]).ToArray());
    }

    /// <summary>字符串对象（内容相同的字符串共用一个对象，字面量也是如此）。</summary>
    public ulong String(string text)
    {
        if (strings.TryGetValue(text, out var address)) return address;
        address = Reserve(RuntimeLayout.StringChars + 2 * (text.Length + 1), 8);
        strings.Add(text, address);
        Put64(address + RuntimeLayout.ObjectKlass, Klass(Types.String));
        Put32(address + RuntimeLayout.StringLength, (uint)text.Length);
        Put(address + RuntimeLayout.StringChars, Encoding.Unicode.GetBytes(text));
        return address;
    }

    /// <summary>值类型 type 的一份数据（不含对象头），用作值类型方法的 this。</summary>
    public ulong ValueStorage(TypeRef type, string key)
    {
        var address = Reserve(StorageSize(type), 8);
        Fill(address, type, key, 0);
        return address;
    }

    /// <summary>第 ordinal 次调用的返回值（按返回类型合成，两侧相同）。</summary>
    public ulong ReturnValue(int ordinal, TypeRef type)
    {
        if (returns.TryGetValue((ordinal, type), out var value)) return value;
        value = Value(type, $"return{ordinal}", 0);
        returns.Add((ordinal, type), value);
        return value;
    }
}
