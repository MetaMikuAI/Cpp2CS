
using Cpp2CS.Model;
using Cpp2CS.Runtime;

namespace Cpp2CS.Ir;

/// <summary>SSA 变量：某个存储单元的一个版本。Version 0 表示函数入口值。</summary>
public sealed record Variable(Storage Storage, int Version)
{
    // 负版本没有可比较的数值；只有同一次调用出口保存的同一个快照可以复用。
    public bool Equals(Variable? other) => ReferenceEquals(this, other)
        || other is not null && Version >= 0 && Version == other.Version && Storage == other.Storage;
    public override int GetHashCode() => Version < 0 ? System.Runtime.CompilerServices.RuntimeHelpers.GetHashCode(this) : HashCode.Combine(Storage, Version);
    public int Width => Storage.Width;
    public Expr Read(int width) => Version >= 0 ? new Use(this, width)
        : new Unknown($"{Storage} 被调用破坏", width) { Source = new Use(this, width) };
    public override string ToString() => Version == 0 ? $"in_{Storage}" : $"{Storage}_{Version}";
}

/// <summary>
/// 语句。每条机器指令提升为若干语句；Address 记录来源指令，便于回溯证据。
/// </summary>
public abstract record Stmt(ulong Address)
{
    /// <summary>显式写入的地址、值和原生访存位宽；有序写入仍在原指令处执行。</summary>
    public (Expr Address, Expr Value, int Width)? MemoryWrite => this switch
    {
        Store s => (s.Target, s.Value, s.Value.Width),
        OrderedAccess { Stored: { } value } m => (m.Pointer, value, m.Width),
        _ => null,
    };

    /// <summary>不含调用破坏的单个机器结果，用于 SSA 前的寄存器重命名。</summary>
    public Storage? RegisterWrite => this switch { Assign a => a.Target, OrderedAccess m => m.Result, _ => null };

    /// <summary>语句读取的 SSA 值。φ 按入边枚举，其余按表达式中的出现次序枚举，保留重复使用。</summary>
    public IEnumerable<Variable> Inputs() => this is Phi phi ? phi.Sources
        : ExprMap.Operands(this).SelectMany(ExprMap.Walk).OfType<Use>().Select(use => use.Variable);

    public IEnumerable<Variable> Definitions() => this switch
    {
        Define d => [d.Target],
        Phi p => [p.Target],
        OrderedAccess { Defined: { } target } => [target],
        Call c => c.Defines.OfType<Variable>(),
        CatchEntry c => [c.Target],
        _ => [],
    };

}

/// <summary>写存储单元。Value 窄于存储单元时高位清零（ARM64 W/S/D 写、x64 32 位写、VEX 标量写）；
/// 需要保留高位的写入（x64 8/16 位写、SSE 标量写）由提升器显式构造 Insert 表达式。</summary>
public sealed record Assign(ulong Address, Storage Target, Expr Value) : Stmt(Address)
{
    public override string ToString() => $"{Target} = {Value}";
}

/// <summary>SSA 形式的定义。</summary>
public sealed record Define(ulong Address, Variable Target, Expr Value) : Stmt(Address)
{
    public override string ToString() => $"{Target} = {Value}";
}

public sealed record Phi(ulong Address, Variable Target, Variable[] Sources) : Stmt(Address)
{
    public override string ToString() => $"{Target} = phi({string.Join(", ", Sources.Select(s => s.ToString()))})";
}

public sealed record Store(ulong Address, Expr Target, Expr Value) : Stmt(Address)
{
    public override string ToString() => $"[{Target}]:{Value.Width} = {Value}";
}

/// <summary>单次原子访存的顺序。RCsc 读取还约束此前的 release；零寄存器目的仍访问内存。</summary>
public enum MemoryOrder : byte { None, AcquireRCsc, AcquireRCpc, Release, RelaxedAtomic }

/// <summary>有序访存是带效果的语句。读取结果无人使用时也保留原地址、宽度和访问次数。</summary>
public sealed record OrderedAccess(ulong Address, Expr Pointer, int Width, MemoryOrder Order, Expr? Stored, Storage? Result) : Stmt(Address)
{
    public Variable? Defined { get; init; }
    public override string ToString() => Stored is null
        ? $"{Defined?.ToString() ?? Result?.ToString() ?? "_"} = {Order}[{Pointer}]:{Width}"
        : $"{Order}[{Pointer}]:{Width} = {Stored}";
}

public enum CallKind : byte { Direct, Indirect, Tail, TailIndirect }

/// <summary>
/// 调用经指针对局部内存单元的一次访问：宽 ValueWidth 位的值 Value（托管调用为机器签名中的序号，运行时操作为实参位置）的
/// [ValueBit, ValueBit+Width) 位对应单元 Cell 的 [CellBit, CellBit+Width) 位。
/// 读取的单元出现在 Arguments/Sources 中，写入的单元出现在 Results/Defines 中。
/// </summary>
public sealed record CellAccess(Storage Cell, int Value, int ValueWidth, int ValueBit, int CellBit, int Width, bool Write)
{
    /// <summary>读取调用约定中的栈实参时记录该片的物理位置。经指针访问的内容单独记账。</summary>
    public Storage? StackInput { get; init; }

    /// <summary>只有该参数片段观察了这次私有栈写时，记录实际的写指令。</summary>
    public ulong? SourceStore { get; init; }
}

public static class RuntimeOpSymbols
{
    // 保留参数的位置：isinst 的对象和 newarr 的长度都不是目标类。
    public static TypeRef? ClassArgument(OpKind? kind, IEnumerable<Symbol?> arguments)
    {
        var index = kind switch
        {
            OpKind.IsInst or OpKind.UnboxGenericValue => 1,
            OpKind.InitClass or OpKind.RunClassConstructor or OpKind.NewObject or OpKind.NewArray or OpKind.Box or OpKind.GenericHasValue => 0,
            // 其余操作没有可用来绑定类型的实参。原生 Unbox 只接收待拆箱对象。
            _ => -1,
        };
        return index >= 0 && arguments.ElementAtOrDefault(index) is { Kind: SymbolKind.Class, Value: TypeRef type } ? type : null;
    }
}

/// <summary>调用点的逻辑身份；路径复制产生新身份，保留原身份作为来源。</summary>
public sealed class CallSite(CallSite? origin = null)
{
    public CallSite? Origin { get; } = origin;

    // 只记录真正被读取或送入 φ 的破坏。异常出口没有正常返回值。
    private Dictionary<(Storage Storage, bool Exceptional), Variable>? clobbers;
    public Variable Clobbered(Storage storage, bool exceptional = false)
    {
        var values = clobbers ??= [];
        if (!values.TryGetValue((storage, exceptional), out var value))
            values.Add((storage, exceptional), value = new(storage, -1));
        return value;
    }

    public void CopyClobbersTo(CallSite copy, Dictionary<Variable, Variable> map)
    {
        if (clobbers is null) return;
        foreach (var (key, original) in clobbers)
            map[original] = copy.Clobbered(key.Storage, key.Exceptional);
    }
}

/// <summary>
/// 调用。Arguments/Results 在提升时为空，由 ABI 阶段根据被调用者签名填入；
/// 提升阶段只描述控制转移本身。
/// </summary>
public sealed record Call(ulong Address, CallKind Kind, Expr Target) : Stmt(Address)
{
    public CallSite Site { get; init; } = new();
    // 已识别的原生入口在全部正常出口退回同一输入，初始化和异常效果仍属于调用点。
    public int? ReturnedInput(int result) => result == 0 && Op?.Kind == OpKind.InitClass && OriginalArgumentCount == 1
        && Results is [var first, ..] && first.Bank == Bank.Gpr ? 0 : null;
    /// <summary>在该调用的位置，成功边、守卫或可空合流已证明 isinst 结果就是输入引用。</summary>
    public bool IsReferenceWitness { get; private init; }
    public Call WithReferenceWitness() => Op is { Kind: OpKind.IsInst, Operand: TypeRef }
        ? this with { IsReferenceWitness = true }
        : throw new InvalidOperationException("引用类型见证需要已知目标类型的 isinst");
    /// <summary>同一次调用的改写保留 Site；复制到另一控制路径时使用独立身份。</summary>
    public Call Duplicate() => this with { Site = new(Site), MethodInfoRead = null };

    public IEnumerable<Define> ClobberedResults() => Defines.OfType<Variable>()
        .Select(v => new Define(Address, v, Site.Clobbered(v.Storage).Read(v.Width)));

    public Expr[] Arguments { get; init; } = [];
    /// <summary>Arguments 尾部各项读自的存储单元；L2 运行时操作可省略原始实参的存储身份。</summary>
    public Storage[] Sources { get; init; } = [];
    /// <summary>返回值写入的存储单元（ABI 阶段确定）。</summary>
    public Storage[] Results { get; init; } = [];
    /// <summary>SSA 之后 Results 对应的变量（一一对应）。</summary>
    public Variable[] Defines { get; init; } = [];
    /// <summary>L2 识别出的运行时操作；null 表示普通调用。</summary>
    public RuntimeOp? Op { get; init; }
    /// <summary>调用时的 SP；栈实参与被调用者的入口帧都相对它定位。提升时读取 SP，SSA 后为版本或帧地址。</summary>
    public Expr? StackPointer { get; init; }
    /// <summary>对已提升局部内存单元的访问。</summary>
    public CellAccess[] Memory { get; init; } = [];
    /// <summary>虚调用、接口调用与委托调用经分派解析出的托管方法（委托调用为 Invoke）。</summary>
    public Model.MethodRef? Resolved { get; init; }
    /// <summary>原生辅助函数与托管方法体等价；写出后按方法体透明执行。</summary>
    public bool Inlined { get; init; }
    /// <summary>原生控制流证明此调用没有正常返回路径。</summary>
    public bool DoesNotReturn { get; init; }
    public bool IsTail => Kind is CallKind.Tail or CallKind.TailIndirect;
    public bool EndsNormalFlow => DoesNotReturn || IsTail;
    /// <summary>CallDelegate 的委托对象根；原生 x0 是 method_code，不能用作托管接收者。</summary>
    public Expr? DelegateReceiver { get; init; }
    /// <summary>条件抛出归一后 Address 是分支位置；这里保留真正的原生抛出调用点，供语句级 LSDA 查询。
    /// 只记录来源，不改变生产 CFG 或猜测已删除的异常 phi。</summary>
    public ulong? NativeExceptionSite { get; init; }

    /// <summary>不含内存提升追加单元的原始实参数量。</summary>
    public int OriginalArgumentCount => Arguments.Length - Sources.Count(s => s.Bank == Bank.Local);

    /// <summary>存储单元对应的实参位置；无存储身份的运行时实参位于已登记来源之前。</summary>
    public int ArgumentIndex(Storage source) => Array.IndexOf(Sources, source) is var index and >= 0
        ? Arguments.Length - Sources.Length + index : -1;

    /// <summary>可按原生寄存器使用证据裁剪的实参。显式前缀、栈来源和调用内存效果都有独立语义。</summary>
    public Storage? CapturedRegister(int index)
    {
        var prefix = Arguments.Length - Sources.Length;
        if (prefix < 0 || index < prefix || index >= Arguments.Length) return null;
        var source = Sources[index - prefix];
        return source.Bank is Bank.Gpr or Bank.Vec && !Memory.Any(m => m.Cell == source) ? source : null;
    }

    // 签名与原生见证都要求唯一的实际寄存器输入，并且保留该位置需要的位数。
    public int CapturedIndex(Storage register, int width)
    {
        var source = Array.IndexOf(Sources, register);
        if (source < 0 || source != Array.LastIndexOf(Sources, register)) return -1;
        var index = Arguments.Length - Sources.Length + source;
        return CapturedRegister(index) == register && Arguments[index].Width >= width ? index : -1;
    }

    // 实际从已登记方法槽装入隐藏实参的 SSA 定义。在传播后仍须核对同一个符号及物理位置。
    public (Storage Register, Symbol Method, ulong Call, ulong Target)? MethodInfoRead { get; init; }
    public bool HasMethodInfoRead(Storage register) => MethodInfoRead is { } read && read.Register == register
        && Address == read.Call && this is { Op: null, Resolved: null, Target: Const target } && target.Value == read.Target
        && CapturedIndex(register, read.Method.Width) is >= 0 and var i && ReferenceEquals(read.Method, Arguments[i]);

    // 显式实参和内存效果总是保留；裁剪未读寄存器时仍须观察操作数中的访存。
    public bool ObservesArgument(int index, Func<Storage, Expr, bool>? unused) =>
        unused is null || CapturedRegister(index) is not { } register || HasMethodInfoRead(register) || !unused(register, Arguments[index])
            || ExprMap.Walk(Arguments[index]).Any(e => e is Load or Intrinsic);

    /// <summary>调用目标、委托接收者、栈指针及实际观察的实参；未知调用观察全部捕获。</summary>
    public IEnumerable<Expr> Operands(Func<Storage, Expr, bool>? unused = null, int exceptArgument = -1)
    {
        yield return Target;
        for (var i = 0; i < Arguments.Length; i++)
            if (i != exceptArgument && ObservesArgument(i, unused)) yield return Arguments[i];
        if (DelegateReceiver is { } receiver) yield return receiver;
        if (StackPointer is { } sp) yield return sp;
    }

    /// <summary>按读自的存储单元索引的实参。</summary>
    public Dictionary<Storage, Expr> ArgumentsBySource()
    {
        var map = new Dictionary<Storage, Expr>();
        for (var i = 0; i < Sources.Length; i++) map[Sources[i]] = Arguments[Arguments.Length - Sources.Length + i];
        return map;
    }

    public override string ToString() =>
        $"{(Defines.Length > 0 ? string.Join(", ", Defines.Select(d => d?.ToString() ?? "_")) + " = " : Results.Length == 0 ? "" : string.Join(", ", Results) + " = ")}" +
        $"{(Op is null ? Kind.ToString().ToLowerInvariant() + " " + Target : $"op {Op}")}({string.Join(", ", Arguments.Select(a => a.ToString()))})";
}

public sealed record Jump(ulong Address, ulong Target) : Stmt(Address)
{
    public override string ToString() => $"goto 0x{Target:x}";
}

public sealed record Branch(ulong Address, Expr Condition, ulong Target, ulong Fallthrough) : Stmt(Address)
{
    public override string ToString() => $"if {Condition} goto 0x{Target:x} else 0x{Fallthrough:x}";
}

/// <summary>寄存器间接跳转（跳转表等），目标集合由后续分析恢复。</summary>
public sealed record IndirectJump(ulong Address, Expr Target) : Stmt(Address)
{
    public ulong[] Targets { get; init; } = [];
    public override string ToString() => $"goto *{Target}";
}

/// <summary>聚合返回值的一段；Offset 是段在返回值中的字节偏移。</summary>
public sealed record ReturnPiece(int Offset, Expr Value);

public sealed record Return(ulong Address) : Stmt(Address)
{
    public Expr? Value { get; init; }
    public ReturnPiece[] Pieces { get; init; } = [];
    /// <summary>间接返回时，调用方在函数入口提供的结果缓冲区。</summary>
    public Expr? Buffer { get; init; }
    public override string ToString() => Buffer is not null ? $"return buffer {Buffer}"
        : Pieces.Length > 0 ? $"return {{{string.Join(", ", Pieces.Select(p => $"+{p.Offset}: {p.Value}"))}}}"
        : Value is null ? "return" : $"return {Value}";
}

/// <summary>不返回的陷入（brk/ud2/int3）。</summary>
public sealed record Trap(ulong Address, string Kind) : Stmt(Address)
{
    public override string ToString() => $"trap {Kind}";
}

/// <summary>提升失败的指令。保留原文，令输出总是存在且可追溯；写入集合未知，后续分析必须视为屏障。</summary>
public sealed record Opaque(ulong Address, string Text) : Stmt(Address)
{
    public override string ToString() => $"opaque \"{Text}\"";
}

public enum FenceKind : byte { Unmodeled, FullMemory }

/// <summary>原生顺序约束。保留未能确定托管语义的屏障及其原指令。</summary>
public sealed record Fence(ulong Address, FenceKind Kind, string Instruction) : Stmt(Address)
{
    public override string ToString() => $"fence {Instruction}";
}

/// <summary>对语义无影响但值得保留的指令（预取、hint）。</summary>
public sealed record Nop(ulong Address, string Text) : Stmt(Address)
{
    public override string ToString() => $"nop {Text}";
}

/// <summary>异常捕获处理入口（W7 归一形状）：交付被接住的托管异常对象，而非原生包装对象或寄存器。</summary>
public sealed record CatchEntry(ulong Address, Variable Target) : Stmt(Address)
{
    public override string ToString() => $"{Target} = catch_exception()";
}

/// <summary>异常处理体出口（W7 归一形状）：把当前捕获处理体接住的同一个托管异常对象原样再抛。</summary>
public sealed record Rethrow(ulong Address, Expr? Exception = null) : Stmt(Address)
{
    public override string ToString() => Exception is null ? "rethrow" : $"rethrow {Exception}";
}

/// <summary>异常清理处理体出口（W7 归一形状）：清理完成后继续向外展开当前异常。</summary>
public sealed record ContinueUnwind(ulong Address) : Stmt(Address)
{
    public override string ToString() => "continue_unwind";
}
