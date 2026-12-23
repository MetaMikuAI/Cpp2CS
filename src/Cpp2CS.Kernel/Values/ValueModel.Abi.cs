using Cpp2CS.Facts;
using Cpp2CS.Ir;

namespace Cpp2CS.Recovery.Values;

public sealed partial class ValueModel
{
    /// <summary>调用实参的完整位来源；经指针传递时返回指针，按值传递时合并各片。</summary>
    public Sym ArgumentContent(Call call, MachineValue value, IReadOnlyList<Sym> arguments)
    {
        if (value.Transfer != Transfer.Value)
            return call.ArgumentIndex(value.Pieces[0].Register) is >= 0 and var pointer ? arguments[pointer] : Syms.Unknown("实参缺失", 64, UnknownKind.Undefined);
        var width = MethodEnvironment.ValueWidth(value);
        var pieces = new List<(int Bit, Sym Value)>();
        foreach (var piece in value.Pieces)
            if (call.ArgumentIndex(piece.Register) is var position and >= 0)
                pieces.Add((piece.Offset * 8, Syms.Slice(arguments[position], 0, Math.Min(piece.Width, arguments[position].Width))));
        return pieces.Count == 0 ? Syms.Unknown("实参缺失", width, UnknownKind.Undefined) : Syms.Assemble(width, pieces);
    }

    /// <summary>调用读取的单元中属于一个逻辑值的内容；缺失单元不提供来源。</summary>
    public Sym? CellContent(Call call, MachineValue value, IReadOnlyList<Sym> arguments, bool write) => CellContent(call, value.Index, arguments, write);

    public Sym? CellContent(Call call, int value, IReadOnlyList<Sym> arguments, bool write)
    {
        var accesses = call.Memory.Where(m => m.Write == write && m.Value == value).ToArray();
        if (accesses.Length == 0) return null;
        var pieces = new List<(int Bit, Sym Value)>();
        foreach (var access in accesses)
        {
            var position = call.ArgumentIndex(access.Cell);
            if (position < 0) return null;
            if (access.ValueWidth != accesses[0].ValueWidth) return Syms.Unknown("位片 单元的逻辑值宽度不一致", accesses[0].ValueWidth);
            pieces.Add((access.ValueBit, Syms.Slice(arguments[position], access.CellBit, access.Width)));
        }
        return Syms.Assemble(accesses[0].ValueWidth, pieces);
    }

    /// <summary>返回位置按 ABI 对应到同一个逻辑值，不把寄存器间的空隙补成零。</summary>
    public Sym ReturnContent(Return ret, IReadOnlyList<Sym> operands, int width) => Syms.Assemble(width,
        ret.Pieces.Zip(operands.Skip(ret.Value is null ? 0 : 1)).Select(p => (p.First.Offset * 8, p.Second)));

    public IReadOnlyList<Sym> Arguments(Call call)
    {
        var list = Operands(call);
        if (list.Count <= 1) return [];
        var count = Math.Min(call.Arguments.Length, list.Count - 1);
        var result = new Sym[count];
        for (var i = 0; i < count; i++) result[i] = list[1 + i];
        return result;
    }

    /// <summary>调用在某个合同位置上收到的内容；没有列出时为 null。</summary>
    public Sym? CapturedInput(Call call, Storage register, IReadOnlyList<Sym> inputs)
    {
        var index = call.ArgumentIndex(register);
        return index >= 0 && index < inputs.Count ? inputs[index] : null;
    }
}
