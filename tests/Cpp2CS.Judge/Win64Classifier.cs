using System.Reflection;
using Cpp2CS.Facts;
using Cpp2CS.Ir;
using Cpp2CS.Judge.Execution;
using Cpp2CS.Model;

namespace Cpp2CS.Judge;

/// <summary>
/// 独立的 Microsoft x64 调用约定（Win64 ABI，Microsoft Learn "x64 Calling Convention"）分类器。
/// 只共享字段布局事实（<see cref="FieldLayouts"/>），不引用也不调用前端的 Win64ManagedAbi；
/// 与前端分类在 <see cref="Execution.StructAbi.Signature"/> 中逐项核对，任何不一致直接报“对照器错误 ABI”。
/// </summary>
internal sealed class Win64Classifier(FieldLayouts layouts) : INativeAbiClassifier
{
    private const int ShadowSpaceBytes = 32;
    private static readonly Storage ReturnInt = Storage.Gpr(0); // RAX
    private static readonly Storage ReturnFloat = Storage.Vec(0); // XMM0
    private static readonly Storage[] IntArgRegs = [Storage.Gpr(1), Storage.Gpr(2), Storage.Gpr(8), Storage.Gpr(9)]; // RCX, RDX, R8, R9
    private static readonly Storage[] FloatArgRegs = [Storage.Vec(0), Storage.Vec(1), Storage.Vec(2), Storage.Vec(3)]; // XMM0..XMM3

    internal sealed class Cursor
    {
        public int Slot;
        public int StackBytes;
    }

    private readonly Dictionary<TypeRef, NativeAbiShape> cache = new();
    private readonly Dictionary<TypeRef, NativeAbiLeaf[]> leafCache = new();

    private static NativeAbiShape Pointer => NativeAbiTypes.Pointer;

    private static bool IsByValueAggregateSize(int size) => size is 1 or 2 or 4 or 8;

    public NativeAbiShape Describe(TypeRef type)
    {
        if (cache.TryGetValue(type, out var old)) return old;
        NativeAbiShape result;
        switch (type)
        {
            case PrimitiveRef { Name: "void" }: result = new(NativeAbiKind.Void, 0, 1); break;
            case ByRefRef or PointerRef or ArrayRef: result = Pointer; break;
            case DefinitionRef d when NativeAbiTypes.Primitive(d) is { } p: result = p; break;
            case DefinitionRef { Definition.IsValueType: false }: result = Pointer; break;
            case DefinitionRef d when FieldLayouts.IsFullyShared(d): throw new NotSupportedException($"共享占位类型 {type}");
            case DefinitionRef { Definition.IsEnum: true } d:
                result = Describe(d.Definition.Fields.Single(f => !f.IsStatic).Type.Substitute(d.Arguments, [])); break;
            case DefinitionRef d:
            {
                var layout = layouts.Of(d) ?? throw new NotSupportedException($"布局未知 {type}");
                // Microsoft x64 没有 HFA；聚合体一律按字节长度（1/2/4/8 字节按整数值，其余按调用方副本指针）分类。
                result = new(NativeAbiKind.Aggregate, layout.ValueSize, layout.MinimumAlignment);
                break;
            }
            default: throw new NotSupportedException($"未知语言映射 {type}");
        }
        if (result.Kind != NativeAbiKind.Void && (result.Size <= 0 || result.Alignment <= 0))
            throw new NotSupportedException($"无效布局 {type}");
        cache[type] = result;
        return result;
    }

    public NativeAbiLeaf[] Leaves(TypeRef type)
    {
        if (leafCache.TryGetValue(type, out var old)) return old;
        return leafCache[type] = NativeAbiTypes.CollectLeaves(type, layouts, Describe);
    }

    public NativeAbiSignature Classify(MethodRef method)
    {
        var state = new Cursor();
        var retShape = Describe(method.Method.ReturnType.Substitute(method.TypeArguments, method.MethodArguments));
        // Microsoft x64：IL2CPP 托管方法生成为 C 自由函数；非 1/2/4/8 字节聚合返回时，隐藏返回缓冲区指针占第 0 槽（RCX），
        // 其余全部实参（含 __this 与 MethodInfo*）整体顺延一位，且被调方须在 RAX 返回同一缓冲区指针。
        NativeAbiLocation? result;
        if (retShape.Kind == NativeAbiKind.Void)
        {
            result = null;
        }
        else if (retShape.Kind == NativeAbiKind.Float)
        {
            result = new(retShape, Indirect: false, [new(ReturnFloat, retShape.FloatWidth, 0)]);
        }
        else if (retShape.Kind == NativeAbiKind.Aggregate && !IsByValueAggregateSize(retShape.Size))
        {
            var slot0 = state.Slot++;
            result = new(retShape, Indirect: true, [new(IntArgRegs[slot0], 64, 0)]);
        }
        else
        {
            result = new(retShape, Indirect: false, [new(ReturnInt, retShape.Size * 8, 0)]);
        }

        NativeAbiLocation? self = method.Method.IsStatic ? null : Allocate(Pointer, state);
        var args = method.Method.Parameters
            .Select(p => Allocate(Describe(p.Type.Substitute(method.TypeArguments, method.MethodArguments)), state))
            .ToArray();
        var info = Allocate(Pointer, state);
        return new(self, args, info, result, state.StackBytes);
    }

    public static NativeAbiLocation Allocate(NativeAbiShape shape, Cursor state)
    {
        if (shape.Kind == NativeAbiKind.Void) throw new NotSupportedException("void 参数");
        var slot = state.Slot++;
        var indirect = shape.Kind == NativeAbiKind.Aggregate && !IsByValueAggregateSize(shape.Size);
        if (slot < 4)
        {
            if (shape.Kind == NativeAbiKind.Float)
                return new(shape, Indirect: false, [new(FloatArgRegs[slot], shape.FloatWidth, 0)]);
            var width = indirect ? 64 : shape.Size * 8;
            return new(shape, indirect, [new(IntArgRegs[slot], width, 0)]);
        }
        var offset = ShadowSpaceBytes + (slot - 4) * 8;
        state.StackBytes = offset + 8;
        return new(shape, indirect, [], offset);
    }

    [Command("win64-abi-unit", "独立 Microsoft x64 规范边界检查", Gate = Gate.Unit)]
    public static int Check()
    {
        var a = new Assertions();
        var state = new Cursor();
        var s0 = Allocate(new(NativeAbiKind.Float, 4, 4, 32), state);
        a.Equal(Storage.Vec(0), s0.Pieces[0].Register, "槽 0 标量 float 走 XMM0");
        var s1 = Allocate(new(NativeAbiKind.Integer, 4, 4), state);
        a.Equal(Storage.Gpr(2), s1.Pieces[0].Register, "按位置共享槽：槽 1 整数走 RDX 而非 RCX");
        var s2 = Allocate(new(NativeAbiKind.Aggregate, 8, 4), state);
        a.True(!s2.Indirect && s2.Pieces[0].Register == Storage.Gpr(8) && s2.Pieces[0].Width == 64, "8 字节聚合按值走整数寄存器 R8");
        var s3 = Allocate(new(NativeAbiKind.Aggregate, 12, 4), state);
        a.True(s3.Indirect && s3.Pieces[0].Register == Storage.Gpr(9) && s3.Pieces[0].Width == 64, "12 字节聚合按引用指针走 R9");
        var s4 = Allocate(new(NativeAbiKind.Aggregate, 16, 8), state);
        a.True(s4.Indirect && s4.StackOffset == 32 && state.StackBytes == 40, "槽 4 落在调用前 SP+0x20 处，副本指针占 8 字节");
        var s5 = Allocate(Pointer, state);
        a.True(!s5.Indirect && s5.StackOffset == 40 && state.StackBytes == 48, "槽 5 落在调用前 SP+0x28");

        var owner = new TypeDef
        {
            Index = 0, Assembly = "mscorlib.dll", Namespace = "System", Name = "Object", Token = 0x02000001,
            Attributes = TypeAttributes.Public, IsValueType = false, IsEnum = false,
        };
        var spanOwner = new TypeDef
        {
            Index = 1, Assembly = "mscorlib.dll", Namespace = "System", Name = "DateTimeFormat", Token = 0x02000002,
            Attributes = TypeAttributes.Public, IsValueType = false, IsEnum = false,
        };
        var derived = new TypeDef
        {
            Index = 2, Assembly = "mscorlib.dll", Namespace = "Tests", Name = "Sample", Token = 0x02000003,
            Attributes = TypeAttributes.Public, IsValueType = false, IsEnum = false,
        };
        var invalidFormat = new MethodDef
        {
            Index = 0, Owner = spanOwner, Name = "InvalidFormatForLocal", Token = 0x06000001,
            Attributes = MethodAttributes.Public | MethodAttributes.Static, ImplAttributes = 0, Slot = -1,
        };
        var objectCtor = new MethodDef
        {
            Index = 1, Owner = owner, Name = ".ctor", Token = 0x06000002,
            Attributes = MethodAttributes.Public, ImplAttributes = 0, Slot = -1,
        };
        var derivedCtor = new MethodDef
        {
            Index = 2, Owner = derived, Name = ".ctor", Token = 0x06000003,
            Attributes = MethodAttributes.Public, ImplAttributes = 0, Slot = -1,
        };
        var folded = new[] { new MethodRef(invalidFormat, [], []), new MethodRef(objectCtor, [], []) };
        var expectedCtor = new MethodRef(derivedCtor, [], []);
        a.Equal(objectCtor, NativeMachine.SelectFoldedCallee(folded, expectedCtor)?.Method,
            "多候选 ICF 入口匹配同性质实例无参构造函数而非无关静态函数");
        a.Equal(invalidFormat, NativeMachine.SelectFoldedCallee([folded[0]], expectedCtor)?.Method,
            "反例：折叠入口中不存在实例无参构造函数时不得伪造期待被调方");
        a.True(NativeMachine.MatchesPendingRange(0x710000000000, 0x710000000000, 16)
            && NativeMachine.MatchesPendingRange(0x710000000008, 0x710000000000, 16)
            && !NativeMachine.MatchesPendingRange(0x700000000100, 0x710000000000, 16),
            "间接实参指针触发预分配提交，反例：对象头值不误命中预分配区间");
        var sharedMarker = new TypeDef
        {
            Index = 3, Assembly = "mscorlib.dll", Namespace = "Unity.IL2CPP.Metadata", Name = "__Il2CppFullySharedGenericType",
            Token = 0x02000004, Attributes = TypeAttributes.Public, IsValueType = false, IsEnum = false,
        };
        var sharedStruct = new TypeDef
        {
            Index = 4, Assembly = "mscorlib.dll", Namespace = "Unity.IL2CPP.Metadata", Name = "__Il2CppFullySharedGenericStructType",
            Token = 0x02000005, Attributes = TypeAttributes.Public | TypeAttributes.Sealed, IsValueType = true, IsEnum = false,
        };
        a.True(SharedTypes.IsVariableSized(new DefinitionRef(sharedMarker, []))
            && SharedTypes.IsVariableSized(new DefinitionRef(sharedStruct, [])),
            "完全共享泛型标记属于可变大小类型");
        a.True(!SharedTypes.IsVariableSized(new DefinitionRef(owner, []))
            && !SharedTypes.IsVariableSized(new GenericParameterRef("T", false, 0)),
            "反例：普通引用类型与非共享泛型参数不被误判为可变大小类型");
        return a.Finish("独立 Microsoft x64 边界检查");
    }
}
