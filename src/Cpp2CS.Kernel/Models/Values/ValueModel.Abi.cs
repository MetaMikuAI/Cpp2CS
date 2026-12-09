using Cpp2CS.Facts;
using Cpp2CS.Ir;

namespace Cpp2CS.Kernel.Models.Values;

public sealed partial class ValueModel
{
    // ExprMap 的调用行依次是目标、所有实际捕获的实参、可选的委托接收者和栈指针。
    internal ArraySegment<Sym> Arguments(Call call) => operands.TryGetValue(call, out var row)
        ? new(row, 1, call.Arguments.Length) : ArraySegment<Sym>.Empty;

    internal Sym? DelegateReceiver(Call call) => call is { Op.Kind: OpKind.CallDelegate, DelegateReceiver: not null }
        && operands.TryGetValue(call, out var row) ? row[1 + call.Arguments.Length] : null;

    /// <summary>调用实参的完整位来源；经指针传递时返回指针，按值传递时合并寄存器与栈单元。</summary>
    public Sym ArgumentContent(Call call, MachineValue value, IReadOnlyList<Sym> arguments)
    {
        if (value.Transfer != Transfer.Value)
        {
            if (value.Pieces is not [{ Offset: 0 } pointer]) return Syms.Unknown("间接实参缺少唯一的指针位置", 64);
            return BoundInput(call, pointer, value.Index, arguments) is { } bound && bound.Value.Width == pointer.Width
                ? bound.Value : Syms.Unknown("间接实参的指针缺失", pointer.Width);
        }
        var width = MethodEnvironment.ValueWidth(value);
        var pieces = new List<(int Bit, Sym Value)>();
        foreach (var piece in value.Pieces)
        {
            if (piece.Register.Bank != Bank.Stack)
            {
                if (CapturedInput(call, piece.Register, 1, arguments) is { } input)
                    pieces.Add((piece.Offset * 8, Syms.Slice(input, 0, Math.Min(piece.Width, input.Width))));
                continue;
            }
            foreach (var access in call.Memory.Where(m => !m.Write && m.Value == value.Index && m.StackInput == piece.Register && m.ValueWidth == width))
                if (call.ArgumentIndex(access.Cell) is var cell and >= 0 && cell < arguments.Count)
                    pieces.Add((access.ValueBit, Syms.Slice(arguments[cell], access.CellBit, access.Width)));
        }
        return pieces.Count == 0 ? Syms.Unknown("实参缺失", width) : Syms.Assemble(width, pieces);
    }

    /// <summary>单片 ABI 实参的完整值。寄存器直接取本次捕获，栈按全部提升的字节重组；另附可证明的物理写来源。</summary>
    internal (Sym Value, ulong? Store)? BoundInput(Call call, AbiPiece piece, int value) => BoundInput(call, piece, value, Arguments(call));

    // 寄存器来源及其可读位由机器调用和已求值操作数共同约束。按值拼接允许缺失高位，地址和证据要求完整片。
    internal Sym? CapturedInput(Call call, Storage register, int width, IReadOnlyList<Sym> arguments)
    {
        var index = call.CapturedIndex(register, width);
        if (index < 0 || index >= arguments.Count || arguments[index].Width < width) return null;
        var input = arguments[index];
        return Syms.Slice(input, 0, Math.Min(input.Width, call.Arguments[index].Width));
    }

    private (Sym Value, ulong? Store)? BoundInput(Call call, AbiPiece piece, int value, IReadOnlyList<Sym> arguments)
    {
        if (piece.Register.Bank != Bank.Stack)
            return CapturedInput(call, piece.Register, piece.Width, arguments) is { } input ? (input, null) : null;
        var accesses = call.Memory.Where(m => !m.Write && m.Value == value && m.StackInput == piece.Register).ToArray();
        if (accesses.Length == 0) return null;
        Array.Sort(accesses, static (a, b) => a.ValueBit.CompareTo(b.ValueBit));
        var bit = 0;
        var source = accesses[0].SourceStore;
        foreach (var access in accesses)
        {
            if (access.ValueWidth != piece.Width || access.ValueBit != bit || access.Width <= 0 || access.Width > piece.Width - bit) return null;
            bit += access.Width;
            if (access.SourceStore != source) source = null;
        }
        return bit == piece.Width && CellValue(call, accesses, arguments) is { } content ? (content, source) : null;
    }

    /// <summary>调用读取的单元中属于一个逻辑值的内容；缺失单元不提供来源。</summary>
    public Sym? CellContent(Call call, MachineValue value, IReadOnlyList<Sym> arguments, bool write) => CellContent(call, value.Index, arguments, write);

    public Sym? CellContent(Call call, int value, IReadOnlyList<Sym> arguments, bool write)
    {
        var accesses = call.Memory.Where(m => m.Write == write && m.Value == value && m.StackInput is null).ToArray();
        return accesses.Length == 0 ? null : CellValue(call, accesses, arguments);
    }

    private Sym? CellValue(Call call, CellAccess[] accesses, IReadOnlyList<Sym> arguments)
    {
        var pieces = new List<(int Bit, Sym Value)>();
        foreach (var access in accesses)
        {
            var position = call.ArgumentIndex(access.Cell);
            if (position < 0 || position >= arguments.Count) return null;
            if (access.ValueWidth != accesses[0].ValueWidth) return Syms.Unknown("位片 单元的逻辑值宽度不一致", accesses[0].ValueWidth);
            pieces.Add((access.ValueBit, Syms.Slice(arguments[position], access.CellBit, access.Width)));
        }
        return Syms.Assemble(accesses[0].ValueWidth, pieces);
    }

    /// <summary>返回位置按 ABI 对应到同一个逻辑值，不把寄存器间的空隙补成零。</summary>
    public Sym ReturnContent(Return ret, IReadOnlyList<Sym> operands, int width) => Syms.Assemble(width,
        ret.Pieces.Zip(operands.Skip(ret.Value is null ? 0 : 1)).Select(p => (p.First.Offset * 8, p.Second)));
}
