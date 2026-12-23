using Cpp2CS.Facts;
using Cpp2CS.Machine.Flow;
using Cpp2CS.Ir;
using static Cpp2CS.Idioms.IdiomRewriter;

namespace Cpp2CS.Idioms;

internal sealed class IdiomState(IdiomRewriter owner, MachineFunction function)
{
    internal readonly IdiomRewriter owner = owner;
    internal readonly MachineFunction function = function;
    internal readonly ProgramFacts facts = owner.facts;
    internal readonly HashSet<Block> removed = [];
    internal readonly Dictionary<Variable, object> interfaceData = new();
    /// <summary>泛型虚方法解析结果（MethodInfo*）→ 方法。</summary>
    internal readonly Dictionary<Variable, MethodRef> genericVirtual = new();
    /// <summary>守卫之外的 InitMetadata 调用及其结果代表的槽符号或选择；Calls 之后替换为定义（或删除）。</summary>
    internal readonly List<(Call Call, Expr Value)> lazyValues = [];
    /// <summary>由槽位读取得到的符号 → 槽位地址（模板实例的输入位置）。</summary>
    internal readonly Dictionary<Symbol, ulong> symbolSlots = new();
    /// <summary>元数据槽地址 φ 改写出的槽符号 φ 变量 → 合并的槽位。</summary>
    internal readonly Dictionary<Variable, UsageSlot[]> slotValuePhis = new();
    internal NameSupply? Names;
    internal Defs defs = new(function, owner.facts.RuntimeLayout);
    /// <summary>按登记签名与调用结果查表达式的类型，用到时才计算；求函数形状时没有。</summary>
    internal Lazy<Func<Expr, TypeRef?>>? ReceiverTypes() => owner.WithoutSignatures ? null : new(() => DelegateCallNormalizer.TypeQuery(facts, function));

    internal readonly bool recording = owner.RecordFilter?.Invoke(function.Entry) ?? true;
    /// <summary>函数自身的托管所有者与其 MethodInfo* 入口位置（共享泛型代码由此取自身的 RGCTX）。</summary>
    internal MethodRef? self;
    /// <summary>正在反编译的方法；只求函数形状时为 null，自身取入口登记的第一个。</summary>
    internal MethodRef? subject;
    internal Storage? selfMethodInfo;
    /// <summary>函数自身结果缓冲区指针的入口寄存器；不经缓冲区返回，或同址各方法的位置不同时为 null。</summary>
    internal Storage? selfResultBuffer;
    internal bool foldedRuntimeGuards;
    internal bool rgctxReady;
    internal readonly List<(Block End, ulong Guard)> initializedGuards = [];
    public IdiomResult Result { get; } = new();
    private Cpp2CS.Machine.Algebra.PassList? passes;
    internal Cpp2CS.Machine.Algebra.PassList Passes => passes ??= new(function, Result.Passes);
    /// <summary>记录形态已命中、证明未成立的规则；不改变恢复结果。</summary>
    internal void Reject(string rule, ulong address, string reason) => Result.Rejections.Add(new(rule, address, reason));
    internal IEnumerable<Stmt> All => this.function.Blocks.Where(b => !this.removed.Contains(b)).SelectMany(b => b.Statements);

    /// <summary>块内的一个执行位置：第 Index 条语句之前、地址 Address 的指令之前（传播删去的定义按地址排入）。</summary>
    internal readonly record struct Point(int Index, ulong Address);
}
