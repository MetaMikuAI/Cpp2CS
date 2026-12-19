using System.Reflection;
using Cpp2CS.Facts;
using Cpp2CS.Ir;
using Cpp2CS.Model;

namespace Cpp2CS.Judge;

/// <summary>
/// 独立的 System V AMD64 ABI（§3.2.3，小端 LP64）分类器。只共享字段布局事实，不调用前端的托管 ABI 分类。
/// - 整数/指针/布尔/字符/枚举归 INTEGER；float/double 归 SSE。
/// - 聚合体大小大于 16 字节或含未对齐字段归 MEMORY；不超过 16 字节按 1–2 个 eightbyte 递归合并叶子字段类别（NoClass &lt; Sse &lt; Integer &lt; Memory）。
/// - 返回值为 MEMORY 时占首个整数参数寄存器 rdi 作为隐藏返回指针（由被调方同时在 rax 返回）。
/// - 实参为 MEMORY 时按 8 字节对齐直接拷贝到栈上（不经指针、不消耗寄存器）；寄存器类实参在可用 GPR/XMM 不足时整体回退到栈上且不消耗任何寄存器。
/// </summary>
internal sealed class SysVClassifier(FieldLayouts layouts) : INativeAbiClassifier
{
    internal enum EightbyteClass : byte { NoClass, Sse, Integer, Memory }
    internal sealed class Cursor { public int Gpr; public int Vector; public int Stack; }

    private static readonly int[] ArgGprs = [7, 6, 2, 1, 8, 9]; // rdi, rsi, rdx, rcx, r8, r9
    private static readonly int[] RetGprs = [0, 2];             // rax, rdx

    private readonly Dictionary<TypeRef, NativeAbiShape> cache = new();
    private readonly Dictionary<TypeRef, EightbyteClass[]?> classCache = new();
    private readonly Dictionary<TypeRef, NativeAbiLeaf[]> leafCache = new();

    private static NativeAbiShape Pointer => NativeAbiTypes.Pointer;

    public NativeAbiShape Describe(TypeRef type) => Describe(type, out _);

    private NativeAbiShape Describe(TypeRef type, out EightbyteClass[]? classes)
    {
        if (cache.TryGetValue(type, out var old))
        {
            classes = classCache.GetValueOrDefault(type);
            return old;
        }
        NativeAbiShape result;
        classes = null;
        switch (type)
        {
            case PrimitiveRef { Name: "void" }:
                result = new(NativeAbiKind.Void, 0, 1);
                break;
            case ByRefRef or PointerRef or ArrayRef:
                result = Pointer;
                break;
            case DefinitionRef d when NativeAbiTypes.Primitive(d) is { } p:
                result = p;
                break;
            case DefinitionRef { Definition.IsValueType: false }:
                result = Pointer;
                break;
            case DefinitionRef d when FieldLayouts.IsFullyShared(d):
                throw new NotSupportedException($"共享占位类型 {type}");
            case DefinitionRef { Definition.IsEnum: true } d:
                result = Describe(d.Definition.Fields.Single(f => !f.IsStatic).Type.Substitute(d.Arguments, []), out classes);
                break;
            case DefinitionRef d:
            {
                var layout = layouts.Of(d) ?? throw new NotSupportedException($"布局未知 {type}");
                result = new(NativeAbiKind.Aggregate, layout.ValueSize, layout.MinimumAlignment);
                if (result.Size <= 0 || result.Alignment <= 0)
                    throw new NotSupportedException($"无效布局 {type}");
                classes = ClassifyAggregate(d, layout);
                break;
            }
            default:
                throw new NotSupportedException($"未知语言映射 {type}");
        }
        if (result.Kind != NativeAbiKind.Void && (result.Size <= 0 || result.Alignment <= 0))
            throw new NotSupportedException($"无效布局 {type}");
        cache[type] = result;
        classCache[type] = classes;
        return result;
    }

    private EightbyteClass[]? ClassifyAggregate(DefinitionRef def, TypeLayout layout)
    {
        if (layout.ValueSize > 16) return null;
        var count = (layout.ValueSize + 7) / 8;
        var slots = new EightbyteClass[count];
        if (!ClassifyFields(def, 0, slots)) return null;

        // 空结构体或显式 ClassSize 的尾部填充在 C++ 生成结构中对应字节填充联合体，无显式字段的 eightbyte 归为 INTEGER。
        if (layout.Fields.Count == 0 || (def.Definition.Attributes & TypeAttributes.ExplicitLayout) != 0
            || def.Definition.ClassSizeIsDefault == false)
        {
            for (var k = 0; k < count; k++)
                if (slots[k] == EightbyteClass.NoClass)
                    slots[k] = EightbyteClass.Integer;
        }
        else if (slots.All(s => s == EightbyteClass.NoClass))
        {
            slots[0] = EightbyteClass.Integer;
        }
        return slots;
    }

    private bool ClassifyFields(DefinitionRef def, int baseOffset, EightbyteClass[] slots)
    {
        var layout = layouts.Of(def) ?? throw new NotSupportedException($"布局未知 {def}");
        foreach (var field in layout.Fields)
        {
            var offset = baseOffset + field.Offset - RuntimeLayout.ObjectHeaderSize;
            if (offset < 0) throw new NotSupportedException($"字段偏移异常 {field.Field}");
            if (NativeAbiTypes.IsStruct(field.Type))
            {
                if (!ClassifyFields((DefinitionRef)field.Type, offset, slots)) return false;
                continue;
            }
            var leaf = Describe(field.Type, out _);
            if (offset % leaf.Alignment != 0) return false;
            var first = offset / 8;
            var last = (offset + leaf.Size - 1) / 8;
            if (first >= slots.Length || last >= slots.Length) return false;
            var cls = leaf.Kind == NativeAbiKind.Float ? EightbyteClass.Sse : EightbyteClass.Integer;
            for (var eb = first; eb <= last; eb++)
            {
                slots[eb] = Merge(slots[eb], cls);
                if (slots[eb] == EightbyteClass.Memory) return false;
            }
        }
        return true;
    }

    internal static EightbyteClass Merge(EightbyteClass a, EightbyteClass b)
    {
        if (a == b) return a;
        if (a == EightbyteClass.NoClass) return b;
        if (b == EightbyteClass.NoClass) return a;
        if (a == EightbyteClass.Memory || b == EightbyteClass.Memory) return EightbyteClass.Memory;
        if (a == EightbyteClass.Integer || b == EightbyteClass.Integer) return EightbyteClass.Integer;
        return EightbyteClass.Sse;
    }

    public NativeAbiLeaf[] Leaves(TypeRef type)
    {
        if (leafCache.TryGetValue(type, out var old)) return old;
        return leafCache[type] = NativeAbiTypes.CollectLeaves(type, layouts, Describe);
    }

    public NativeAbiSignature Classify(MethodRef method)
    {
        var state = new Cursor();
        var retShape = Describe(method.Method.ReturnType.Substitute(method.TypeArguments, method.MethodArguments), out var retClasses);
        var result = Result(retShape, retClasses, state);
        NativeAbiLocation? self = method.Method.IsStatic ? null : Allocate(Pointer, null, state);
        var args = method.Method.Parameters.Select(p =>
        {
            var shape = Describe(p.Type.Substitute(method.TypeArguments, method.MethodArguments), out var classes);
            return Allocate(shape, classes, state);
        }).ToArray();
        var info = Allocate(Pointer, null, state);
        return new(self, args, info, result, state.Stack);
    }

    internal static NativeAbiLocation? Result(NativeAbiShape shape, EightbyteClass[]? classes, Cursor state)
    {
        if (shape.Kind == NativeAbiKind.Void) return null;
        if (shape.Kind == NativeAbiKind.Aggregate)
        {
            if (classes is null)
                return new(shape, true, [new(Storage.Gpr(ArgGprs[state.Gpr++]), 64, 0)]);
            var pieces = new List<NativeAbiPiece>(classes.Length);
            int gpr = 0, sse = 0;
            for (var k = 0; k < classes.Length; k++)
            {
                var width = Math.Min(8, shape.Size - k * 8) * 8;
                switch (classes[k])
                {
                    case EightbyteClass.Integer:
                        pieces.Add(new(Storage.Gpr(RetGprs[gpr++]), width, k * 8));
                        break;
                    case EightbyteClass.Sse:
                        pieces.Add(new(Storage.Vec(sse++), width, k * 8));
                        break;
                    case EightbyteClass.NoClass:
                        break;
                    default:
                        throw new InvalidDataException($"聚合返回值分类异常 {classes[k]}");
                }
            }
            return new(shape, false, pieces.ToArray());
        }
        var reg = shape.Kind == NativeAbiKind.Float ? Storage.Vec(0) : Storage.Gpr(RetGprs[0]);
        return new(shape, false, [new(reg, shape.Size * 8, 0)]);
    }

    internal static NativeAbiLocation Allocate(NativeAbiShape shape, EightbyteClass[]? classes, Cursor state)
    {
        if (shape.Kind == NativeAbiKind.Void) throw new NotSupportedException("void 参数");
        if (shape.Kind == NativeAbiKind.Aggregate)
        {
            if (classes is null)
                return OnStack(shape, state);
            int needGpr = 0, needSse = 0;
            foreach (var cls in classes)
            {
                if (cls == EightbyteClass.Integer) needGpr++;
                else if (cls == EightbyteClass.Sse) needSse++;
            }
            if (state.Gpr + needGpr > ArgGprs.Length || state.Vector + needSse > 8)
                return OnStack(shape, state);
            var pieces = new List<NativeAbiPiece>(classes.Length);
            for (var k = 0; k < classes.Length; k++)
            {
                var width = Math.Min(8, shape.Size - k * 8) * 8;
                switch (classes[k])
                {
                    case EightbyteClass.Integer:
                        pieces.Add(new(Storage.Gpr(ArgGprs[state.Gpr++]), width, k * 8));
                        break;
                    case EightbyteClass.Sse:
                        pieces.Add(new(Storage.Vec(state.Vector++), width, k * 8));
                        break;
                    case EightbyteClass.NoClass:
                        break;
                }
            }
            return new(shape, false, pieces.ToArray());
        }
        if (shape.Kind == NativeAbiKind.Float)
        {
            if (state.Vector >= 8) return OnStack(shape, state);
            return new(shape, false, [new(Storage.Vec(state.Vector++), shape.Size * 8, 0)]);
        }
        if (state.Gpr >= ArgGprs.Length) return OnStack(shape, state);
        return new(shape, false, [new(Storage.Gpr(ArgGprs[state.Gpr++]), shape.Size * 8, 0)]);
    }

    private static NativeAbiLocation OnStack(NativeAbiShape shape, Cursor state)
    {
        var alignment = Math.Max(8, shape.Alignment);
        state.Stack = Round(state.Stack, alignment);
        var offset = state.Stack;
        state.Stack += Round(shape.Size, 8);
        return new(shape, false, [], offset);
    }

    private static int Round(int value, int alignment) => checked((value + alignment - 1) / alignment * alignment);

    [Command("sysv-abi-unit", "独立 SysV AMD64 ABI 边界检查", Gate = Gate.Unit)]
    public static int Check()
    {
        var a = new Assertions();
        RuntimeLayout.CheckOffsets(a);

        // 1. 大结构返回值占 rdi 并顺延后续整数参数到 rsi/rdx
        var state = new Cursor();
        var bigStruct = new NativeAbiShape(NativeAbiKind.Aggregate, 24, 8);
        var bigRet = Result(bigStruct, null, state)!;
        a.True(bigRet.Indirect && bigRet.Pieces is [{ Register.Bank: Bank.Gpr, Register.Index: 7, Width: 64, Offset: 0 }],
            "MEMORY 返回值应经 rdi 传隐藏指针");
        a.Equal(1, state.Gpr, "MEMORY 返回值应消耗首个整数实参槽");
        var selfLoc = Allocate(Pointer, null, state);
        a.Equal(Storage.Gpr(6), selfLoc.Pieces[0].Register, "有隐藏返回缓冲区时 this 移至 rsi");

        // 2. MEMORY 实参直接放栈上、不消耗寄存器、不阻塞后续寄存器实参
        var bigArg = Allocate(bigStruct, null, state);
        a.True(!bigArg.Indirect && bigArg.StackOffset == 0 && bigArg.Pieces.Length == 0, "MEMORY 实参直接按值放栈上");
        a.Equal(2, state.Gpr, "MEMORY 实参不消耗 GPR");
        a.Equal(Storage.Gpr(2), Allocate(Pointer, null, state).Pieces[0].Register, "MEMORY 实参后的整数实参仍用 rdx");

        // 3. all-or-nothing 回退：余 1 个 GPR 时双 INTEGER eightbyte 整体上栈，且余下的 r9 仍可供后续标量使用
        state = new Cursor { Gpr = 5, Vector = 0 };
        var twoInt = new NativeAbiShape(NativeAbiKind.Aggregate, 16, 8);
        var spilled = Allocate(twoInt, [EightbyteClass.Integer, EightbyteClass.Integer], state);
        a.True(!spilled.Indirect && spilled.StackOffset == 0 && spilled.Pieces.Length == 0, "GPR 不足时小聚合整体上栈");
        a.Equal(5, state.Gpr, "all-or-nothing 溢出不消耗寄存器");
        a.Equal(Storage.Gpr(9), Allocate(new(NativeAbiKind.Integer, 4, 4), null, state).Pieces[0].Register, "溢出后后续标量仍可用 r9");

        // 4. 混合 {INTEGER, SSE} 聚合实参：XMM 不足时整体上栈且不消耗 GPR
        state = new Cursor { Gpr = 0, Vector = 8 };
        var mixed = new NativeAbiShape(NativeAbiKind.Aggregate, 16, 8);
        var mixedSpill = Allocate(mixed, [EightbyteClass.Integer, EightbyteClass.Sse], state);
        a.Equal(0, mixedSpill.StackOffset, "SSE 寄存器满时 {INTEGER, SSE} 整体上栈");
        a.Equal(0, state.Gpr, "混合聚合溢出不消耗 GPR");

        // 5. 混合 {INTEGER, SSE} 聚合正常分配寄存器与返回寄存器
        state = new Cursor();
        var mixedArg = Allocate(mixed, [EightbyteClass.Integer, EightbyteClass.Sse], state);
        a.Equal(Storage.Gpr(7), mixedArg.Pieces[0].Register, "{INTEGER, SSE} 首片用 rdi");
        a.Equal(Storage.Vec(0), mixedArg.Pieces[1].Register, "{INTEGER, SSE} 次片用 xmm0");
        var mixedRet = Result(mixed, [EightbyteClass.Integer, EightbyteClass.Sse], new Cursor())!;
        a.Equal(Storage.Gpr(0), mixedRet.Pieces[0].Register, "{INTEGER, SSE} 返回首片用 rax");
        a.Equal(Storage.Vec(0), mixedRet.Pieces[1].Register, "{INTEGER, SSE} 返回次片用 xmm0");
        var sseRet = Result(new(NativeAbiKind.Aggregate, 12, 4), [EightbyteClass.Sse, EightbyteClass.Sse], new Cursor())!;
        a.Equal(Storage.Vec(0), sseRet.Pieces[0].Register, "{SSE, SSE} 返回首片用 xmm0");
        a.Equal(32, sseRet.Pieces[1].Width, "{SSE, SSE} 12 字节结构体次片宽 32 位");
        var intRet = Result(twoInt, [EightbyteClass.Integer, EightbyteClass.Integer], new Cursor())!;
        a.Equal(Storage.Gpr(2), intRet.Pieces[1].Register, "{INTEGER, INTEGER} 返回次片用 rdx");

        // 6. eightbyte 合并优先级：NoClass < Sse < Integer < Memory
        a.Equal(EightbyteClass.Sse, Merge(EightbyteClass.NoClass, EightbyteClass.Sse), "NoClass + Sse -> Sse");
        a.Equal(EightbyteClass.Integer, Merge(EightbyteClass.Sse, EightbyteClass.Integer), "Sse + Integer -> Integer");
        a.Equal(EightbyteClass.Memory, Merge(EightbyteClass.Integer, EightbyteClass.Memory), "Integer + Memory -> Memory");

        // 7. 16 字节对齐栈实参对齐与 MethodInfo 上栈
        state = new Cursor { Gpr = 6, Stack = 8 };
        var aligned16 = Allocate(new(NativeAbiKind.Aggregate, 32, 16), null, state);
        a.Equal(16, aligned16.StackOffset, "16 字节对齐大结构在栈上按 16 字节对齐");
        var infoStack = Allocate(Pointer, null, state);
        a.Equal(48, infoStack.StackOffset, "GPR 耗尽后 MethodInfo 落在栈实参末尾");

        return a.Finish("独立 SysV AMD64 ABI 边界检查");
    }
}
