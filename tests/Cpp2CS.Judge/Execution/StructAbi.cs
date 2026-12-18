using System.Buffers.Binary;
using Cpp2CS.Facts;
using Cpp2CS.Model;

namespace Cpp2CS.Judge.Execution;

/// <summary>ABI 入口；布局来自字段布局事实，分配来自独立平台 ABI 分类器，绝不以托管签名分类布置原生实参。</summary>
[ShapeModel("结构体", Basis = "各平台独立 ABI 分类器（ARM64 AAPCS64 / Win64 Microsoft x64），与前端分类逐项核对；值类型布局取字段布局事实")]
internal sealed partial class StructAbi(WorldIndex index)
{
    public INativeAbiClassifier Classifier { get; } = NativePlatformFactory.CreateClassifier(index.Facts);
    private readonly Dictionary<MethodRef, NativeAbiSignature> checkedSignatures = new();

    public NativeAbiSignature Signature(MethodRef method)
    {
        if (checkedSignatures.TryGetValue(method, out var cached)) return cached;
        // 完全共享泛型的不透明值不是原生 ABI 的固定取值，独立分类器无从核对。
        if ((!method.Method.IsStatic && SharedTypes.IsVariableSized(method.DeclaringType))
            || method.Method.Parameters.Any(p => SharedTypes.IsVariableSized(method.Concrete(p.Type)))
            || SharedTypes.IsVariableSized(method.Concrete(method.Method.ReturnType)))
            throw new Unsupported("完全共享泛型的不透明值");
        var frontendAbi = index.Facts.Base.Abi;
        NativeAbiSignature native;
        try { native = Classifier.Classify(method); }
        catch (NotSupportedException e)
        {
            // 独立分类器拒绝分类（不支持的类型，如代入完全共享占位类型的定长泛型结构）时判不可检查，不算对照器错误；
            // 两边都给出分类而结果不同时仍在下方核对中判对照器错误。
            throw new Unsupported($"独立 ABI：{e.Message}");
        }
        var managed = frontendAbi.Classify(method, out var problem)
            ?? throw new InvalidDataException($"对照器错误 ABI 单边分类：{method}：{problem}");
        void Check(AbiValue? a, NativeAbiLocation? b)
        {
            if (a is null && b is null) return;
            if (a is null || b is null) throw new InvalidDataException($"对照器错误 ABI 返回类别：{method}");
            var passing = b.StackOffset.HasValue ? Passing.Stack : b.Indirect ? Passing.Indirect : Passing.Registers;
            // 托管 ABI 表示不含完整栈槽和副本标志，此处核对传递类别与寄存器片。
            if (a.Passing != passing || !a.Pieces.Select(p => (p.Register, p.Width, p.Offset))
                .SequenceEqual(b.Pieces.Select(p => (p.Register, p.Width, p.Offset))))
                throw new InvalidDataException($"对照器错误 ABI 位置：{method}：{a} / {b}");
        }
        Check(managed.This, native.This);
        for (var i = 0; i < managed.Parameters.Length; i++) Check(managed.Parameters[i], native.Parameters[i]);
        Check(managed.Return, native.Return);
        if (managed.MethodInfo?.Register != native.MethodInfo.Pieces.FirstOrDefault()?.Register)
            throw new InvalidDataException($"对照器错误 ABI MethodInfo：{method}");
        var stack = frontendAbi.StackArguments(managed);
        if (stack.MethodInfoOffset != native.MethodInfo.StackOffset || stack.Size != native.StackBytes
            || stack.Parameters.Any(p => p.Offset != native.Parameters[p.Index].StackOffset || p.Indirect != native.Parameters[p.Index].Indirect))
            throw new InvalidDataException($"对照器错误 ABI 栈布局：{method}");
        checkedSignatures.Add(method, native);
        return native;
    }

    public static TypeRef[] ArgumentTypes(MethodRef method) =>
        [.. method.Method.IsStatic ? Array.Empty<TypeRef>() : [method.Method.Owner.IsValueType ? new ByRefRef(method.DeclaringType) : method.DeclaringType],
         .. method.Method.Parameters.Select(p => p.Type.Substitute(method.TypeArguments, method.MethodArguments))];

    public static NativeAbiLocation[] Arguments(NativeAbiSignature signature) =>
        signature.This is { } self ? [self, .. signature.Parameters] : signature.Parameters;

    public static ulong Bits(ReadOnlySpan<byte> bytes)
    {
        Span<byte> word = stackalloc byte[8];
        word.Clear();
        bytes.CopyTo(word);
        return BinaryPrimitives.ReadUInt64LittleEndian(word);
    }

    public static byte[] Bytes(ulong bits, int size)
    {
        var result = new byte[size];
        for (var i = 0; i < size; i++) result[i] = (byte)(bits >> (8 * i));
        return result;
    }

    /// <summary>ECMA-335 I.8.2.1：值由字段组成；AAPCS 片可能含未指定填充，调用/返回事件只记录叶子。</summary>
    public IEnumerable<ulong> ObservableArgument(Side side, TypeRef type, byte[] bytes)
    {
        if (type is ByRefRef b && Bits(bytes) is var address && side.ArgumentPointer(address) is var logical && logical != address)
        {
            yield return logical;
            var value = new byte[side.World.StorageSize(b.Element)];
            side.Read(address, value);
            foreach (var leaf in Observable(b.Element, value)) yield return leaf;
        }
        else foreach (var leaf in Observable(type, bytes)) yield return leaf;
    }

    /// <summary>
    /// ECMA-335 I.8.2.1：值由字段组成；AAPCS 片可能含未指定填充，调用/返回事件只记录叶子。
    /// ECMA-335 I.12.1.3：浮点 NaN 的符号位与载荷位不参与结果比较，任意 NaN 归一为规范静默 NaN（NaN 与 NaN 相等）。
    /// </summary>
    public IEnumerable<ulong> Observable(TypeRef type, byte[] bytes) => Classifier.Leaves(type)
        .Select(l => CanonicalizeObservable(l.Type, Bits(bytes.AsSpan(l.Offset, l.Size))));

    private ulong CanonicalizeObservable(TypeRef type, ulong bits) => index.Types.Kind(type) switch
    {
        TypeKind.Float when float.IsNaN(BitConverter.UInt32BitsToSingle((uint)bits)) => 0x7FC0_0000UL,
        TypeKind.Double when double.IsNaN(BitConverter.UInt64BitsToDouble(bits)) => 0x7FF8_0000_0000_0000UL,
        _ => bits,
    };
}
