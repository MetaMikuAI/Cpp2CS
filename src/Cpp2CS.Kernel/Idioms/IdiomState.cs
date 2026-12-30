using Cpp2CS.Facts;
using Cpp2CS.Machine.Flow;
using Cpp2CS.Ir;
using static Cpp2CS.Idioms.IdiomRewriter;

namespace Cpp2CS.Idioms;

/// <param name="passes">命中记到哪里；规则表之外的重跑与规则表记在一起。</param>
internal sealed class IdiomState(IdiomRewriter owner, MachineFunction function, List<PassStep>? passes = null)
{
    internal readonly IdiomRewriter owner = owner;
    internal readonly MachineFunction function = function;
    internal readonly ProgramFacts facts = owner.facts;
    /// <summary>入口 SP 之上归本函数使用的一段；平台没有时为 null。</summary>
    internal readonly (long Start, long End)? PrivateHome = owner.facts.Abi.Convention.PrivateHomeRange(owner.facts.Abi.DataLayout);
    internal readonly HashSet<Block> removed = [];
    internal readonly Dictionary<Variable, object> interfaceData = new();
    /// <summary>泛型虚方法解析结果（MethodInfo*）→ 方法。</summary>
    internal readonly Dictionary<Variable, MethodRef> genericVirtual = new();
    /// <summary>守卫之外的 InitMetadata 调用及其结果代表的槽符号或选择；Calls 之后替换为定义（或删除）。</summary>
    internal readonly List<(Call Call, Expr Value, ulong[] Slots)> lazyValues = [];
    /// <summary>命中一臂取的一定是别的槽或别的对象的接口查找，以结果作标识。后面的规则会改写命中一臂，之后不再重新考虑。</summary>
    internal readonly HashSet<Variable> strayLookups = [];
    /// <summary>已经折成直接调用的函数指针缓存槽。另一臂还在读这个槽时，解析和写回要等那一臂删去之后才能去掉。</summary>
    internal readonly HashSet<ulong> resolvedSlots = [];
    /// <summary>元数据槽地址 φ 改写出的槽符号 φ 变量 → 合并的槽位。</summary>
    internal readonly Dictionary<Variable, UsageSlot[]> slotValuePhis = new();
    internal NameSupply? Names;
    internal Defs defs = new(function, owner.facts.RuntimeLayout);
    /// <summary>按登记签名与调用结果查表达式的类型，用到时才计算；求函数形状时没有。</summary>
    internal Lazy<Func<Expr, TypeRef?>>? ReceiverTypes() => owner.WithoutSignatures ? null : new(() => DelegateCallNormalizer.TypeQuery(facts, function));

    /// <summary>函数自身的托管所有者与其 MethodInfo* 入口位置（共享泛型代码由此取自身的 RGCTX）。</summary>
    internal MethodRef? self;
    /// <summary>正在反编译的方法；只求函数形状时为 null，自身取入口登记的第一个。</summary>
    internal MethodRef? subject;
    /// <summary>泛型上下文已经代入（<see cref="GenericContext"/>）之后的规则：自身的类型实参以它为准。之前为 null，自身以定义的类型参数表达。</summary>
    internal MethodRef? instance;
    internal Storage? selfMethodInfo;
    /// <summary>函数自身结果缓冲区指针的入口寄存器；不经缓冲区返回，或同址各方法的位置不同时为 null。</summary>
    internal Storage? selfResultBuffer;
    internal bool rgctxReady;
    public IdiomResult Result { get; } = new() { Passes = passes ?? [] };
    private Cpp2CS.Machine.Algebra.PassList? steps;
    internal Cpp2CS.Machine.Algebra.PassList Passes => steps ??= new(function, Result.Passes);
    /// <summary>运行规则表里某一条之内的一步，单独记录命中，也能单独断开。</summary>
    internal bool Rule(string name, Func<bool> apply) => owner.Rule(name, function, Result.Passes, apply);
    /// <summary>记录形态已命中、证明未成立的规则；不改变恢复结果。</summary>
    internal void Reject(string rule, ulong address, string reason) => Result.Rejections.Add(new(rule, address, reason));
    internal IEnumerable<Stmt> All => this.function.Blocks.Where(b => !this.removed.Contains(b)).SelectMany(b => b.Statements);
}
