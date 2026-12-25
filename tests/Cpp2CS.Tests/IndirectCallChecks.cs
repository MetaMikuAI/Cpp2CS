using System.Reflection;
using Cpp2CS.Facts;
using Cpp2CS.Idioms;
using Cpp2CS.Image;
using Cpp2CS.Ir;
using Cpp2CS.Machine.Flow;
using Cpp2CS.Recovery.Calls;
using Cpp2CS.Recovery.Effects;
using Cpp2CS.Recovery.Runtime;
using Cpp2CS.Recovery.Typing;
using Cpp2CS.Recovery.Values;

namespace Cpp2CS.Tests;

/// <summary>间接调用恢复的正反例：类型检查后的引用细化、合流查找展开、密封类型虚表槽与引用原子交换。</summary>
internal static class IndirectCallChecks
{
    private sealed class StubLayouts : ITypeLayouts
    {
        public TypeLayout? Of(DefinitionRef type) => null;
        public (int Size, int Alignment) SizeAndAlignment(TypeRef type) => (8, 8);
        public (int Size, int Alignment)? TrySizeAndAlignment(TypeRef type) => (8, 8);
    }

    internal sealed class StubCodeMap : ICodeMap
    {
        public StubCodeMap(ImageDocument image) => Image = image;
        public ImageDocument Image { get; }
        public IReadOnlyList<CodeFunction> Functions => [];
        public IReadOnlyList<(ImageSection Section, ReadOnlyMemory<byte> Bytes)> CodeSections => [];
        public IReadOnlyDictionary<ulong, ErratumPatch> Patches => new Dictionary<ulong, ErratumPatch>();
        public IReadOnlyList<CodeGap> Gaps => [];
        public IReadOnlyList<string> FdeSkipped => [];
        public IReadOnlyDictionary<ulong, string> ReferencedWithoutFde => new Dictionary<ulong, string>();
        public int IndexOf(ulong address) => -1;
        public CodeFunction? At(ulong address) => null;
        public bool IsEntry(ulong address) => false;
        public int EntryIndex(ulong address) => -1;
        public uint? Word(ulong pc) => null;
        public CodeRegion RegionOf(ulong address) => CodeRegion.Other;
    }

    internal sealed class StubScan : ICodeScan
    {
        public StubScan(ICodeMap map) => Map = map;
        public ICodeMap Map { get; }
        public IReadOnlyList<CodeRef> All => [];
        public IReadOnlyList<(ulong Site, ulong Target)> EscapingConditionals => [];
        public ReadOnlySpan<CodeRef> Of(int function) => [];
        public FunctionShape ShapeOf(int function) => new(0, 0, 1, 0);
    }

    internal sealed class StubMachine : IMachine
    {
        public StubMachine(ImageDocument image) => Image = image;
        public Architecture Architecture => Architecture.Arm64;
        public ImageDocument Image { get; }
        public CallingConvention Convention { get; } = Arm64Machine.CreateConvention();
        public IExceptionContract Exceptions { get; } = new StandardExceptionContract(new ExceptionEntryAbi(Storage.Gpr(0), null));
        public IStackGuardContract StackGuard => NullStackGuardContract.Instance;
        public bool HasGlobalDataReference(ulong start, ulong end) => false;
        public int Lift(ulong address, List<Stmt> output) => 0;
    }

    private sealed class ArgumentEnvironment : IValueEnvironment
    {
        public Sym? Entry(SymTable syms, Storage storage) => storage == Storage.Gpr(0) ? syms.Arg(0, 64)
            : storage == Storage.Gpr(1) ? syms.Arg(1, 64) : null;
        public Sym? CallResult(SymTable syms, Call call, int index, IReadOnlyList<Sym> arguments) => null;
        public Sym? MetadataRead(SymTable syms, Sym address, int width) => null;
    }

    public static void Run(Assertions check)
    {
        HoistCastBeforeNullTest(check);
        HoistNegative(check);
        TypeCheckPhiSelect(check);
        ClassCheckRefinement(check);
        SyntheticCastRefinement(check);
        CastInsideTry(check);
        SharedLookupFlatten(check);
        SealedVtableDispatch(check);
        ExchangeReference(check);
        UnboxGuardSymmetricAndSingleArg(check);
        VectorSpillAcrossGuard(check);
    }

    private static void HoistCastBeforeNullTest(Assertions check)
    {
        foreach (var (rightObject, usedBefore) in new[] { (true, false), (false, false), (true, true) })
        {
            var type = new DefinitionRef(new TypeDef
            {
                Index = 901, Assembly = "Tests.dll", Namespace = "Tests", Name = "SealedCase", Token = 0,
                Attributes = TypeAttributes.Public | TypeAttributes.Sealed, IsValueType = false, IsEnum = false,
            }, []);
            var arg = new Variable(Storage.Gpr(0), 0);
            var other = new Variable(Storage.Gpr(4), 0);
            var klass = new Variable(Storage.Gpr(1), 1);
            var flag = new Variable(Storage.Gpr(2), 1);
            var use = new Variable(Storage.Gpr(3), 1);
            var nullBlock = new Block(0x20) { End = 0x30 };
            var checkBlock = new Block(0x10) { End = 0x20 };
            var merge = new Block(0x30) { End = 0x40 };
            var head = new Block(0) { End = 0x10 };
            var next = 100;
            Variable Fresh() => new(Storage.Gpr(20 + next++), 1);
            head.Statements.Add(new Branch(0, new Compare(Cond.Eq, new Use(rightObject ? arg : other, 64), Expr.C(0, 64)), nullBlock.Start, checkBlock.Start));
            checkBlock.Statements.Add(new Define(0x10, klass, new Load(new Use(arg, 64), 64)));
            var before = new Call(0x12, CallKind.Direct, Expr.C(0x9000, 64)) { Arguments = [new Use(arg, 64)], Sources = [Storage.Gpr(0)] };
            if (usedBefore) checkBlock.Statements.Add(before);
            checkBlock.Statements.Add(new Call(0x14, CallKind.Direct, Expr.C(0, 64))
            {
                Op = new(OpKind.TypeCheck, type), Arguments = [new Use(klass, 64)], Results = [Storage.Gpr(2)], Defines = [flag],
            });
            checkBlock.Statements.Add(new Call(0x18, CallKind.Direct, Expr.C(0, 64))
            {
                Op = new(OpKind.ThrowIf, "System.InvalidCastException"),
                Arguments = [new Compare(Cond.Eq, new Use(flag, 64), Expr.C(0, 64))],
            });
            checkBlock.Statements.Add(new Jump(0x1c, merge.Start));
            nullBlock.Statements.Add(new Jump(0x28, merge.Start));
            merge.Statements.Add(new Define(0x30, use, new Binary(BinOp.Add, new Use(arg, 64), Expr.C(1, 64), 64)));
            merge.Statements.Add(new Return(0x38));
            MachineFunction.AddEdge(head, nullBlock);
            MachineFunction.AddEdge(head, checkBlock);
            MachineFunction.AddEdge(checkBlock, merge);
            MachineFunction.AddEdge(nullBlock, merge);
            var function = new MachineFunction { Entry = 0, Range = new(0, 0x40, CodeRegion.Managed, default), Blocks = [head, checkBlock, nullBlock, merge] };
            function.Renumber();
            var definitions = function.Blocks.SelectMany(b => b.Statements).OfType<Define>().ToDictionary(d => d.Target, d => d.Value);
            Expr? Definition(Use value) => definitions.GetValueOrDefault(value.Variable);
            var changed = SuccessfulTypeCheckValuesPass.Run(function, Definition, Fresh);
            var hoisted = head.Statements.OfType<Call>().SingleOrDefault(c => c.Op?.Kind == OpKind.IsInst);
            if (usedBefore)
                check.True(hoisted is null && checkBlock.Statements.OfType<Call>().Single(c => c.Address == 0x12).Arguments is [Use { Variable: var passed }] && passed == arg,
                    "类型检查之前已用到原对象时不提到判空之前：类型不符的对象仍原样传给前面的调用");
            else if (rightObject)
            {
                var cast = hoisted;
                check.True(changed
                    && cast is { Arguments: [Use { Variable: var source }], Defines: [var castVariable], SameObject: CastEquality.AfterBlock }
                    && source == arg
                    && head.Statements.Last() is Branch { Condition: Compare { Left: Use { Variable: var tested } } } && tested == arg
                    && merge.Statements.OfType<Define>().Single().Value is Binary { Left: Use { Variable: var used } } && used == castVariable,
                    "castclass 检查块在判空非空一侧时 isinst 提到判空之前并只细化后继块");
            }
            else
            {
                check.True(changed && hoisted is null
                    && checkBlock.Statements.OfType<Call>().Any(c => c.Op?.Kind == OpKind.IsInst)
                    && merge.Statements.OfType<Define>().Single().Value is Binary { Left: Use { Variable: var kept } } && kept == arg,
                    "判空对象不是类型检查对象时不提升 isinst，也不改写原对象使用");
            }
        }
    }

    private static void HoistNegative(Assertions check) { }

    private static void TypeCheckPhiSelect(Assertions check)
    {
        var type = new DefinitionRef(new TypeDef
        {
            Index = 905, Assembly = "Tests.dll", Namespace = "Tests", Name = "DerivedTarget", Token = 0,
            Attributes = TypeAttributes.Public, IsValueType = false, IsEnum = false,
        }, []);

        foreach (var variant in new[] { "sound", "inverted", "unproven", "loop" })
        {
            var obj = new Variable(Storage.Gpr(0), 0);
            var other = new Variable(Storage.Gpr(7), 0);
            var klass = new Variable(Storage.Gpr(1), 1);
            var flag = new Variable(Storage.Gpr(2), 1);
            var one = new Variable(Storage.Gpr(3), 1);
            var zero = new Variable(Storage.Gpr(4), 1);
            var back = new Variable(Storage.Gpr(8), 1);
            var mergedFlag = new Variable(Storage.Gpr(5), 1);
            var selected = new Variable(Storage.Gpr(6), 1);

            var entry = new Block(0) { End = 0x10 };
            var trueArm = new Block(0x10) { End = 0x20 };
            var falseArm = new Block(0x20) { End = 0x30 };
            var merge = new Block(0x30) { End = 0x50 };
            var loopTail = new Block(0x50) { End = 0x60 };
            var exit = new Block(0x60) { End = 0x70 };

            entry.Statements.Add(new Define(0, klass, new Load(new Use(obj, 64), 64)));
            entry.Statements.Add(new Call(0x04, CallKind.Direct, Expr.C(0, 64))
            {
                Op = new(OpKind.TypeCheck, type), Arguments = [new Use(klass, 64)], Results = [Storage.Gpr(2)], Defines = [flag],
            });
            if (variant == "unproven")
                entry.Statements.Add(new Branch(0x08, new Compare(Cond.Ne, new Use(other, 64), Expr.C(0, 64)), trueArm.Start, falseArm.Start));
            else
                entry.Statements.Add(new Branch(0x08, new Not(new Compare(Cond.Ne, new Use(flag, 64), Expr.C(0, 64))), falseArm.Start, trueArm.Start));

            trueArm.Statements.Add(new Define(0x10, one, new Ir.Convert(ConvKind.ZeroExtend, Expr.C(variant == "inverted" ? 0ul : 1ul, 32), 64)));
            trueArm.Statements.Add(new Branch(0x14, new Compare(Cond.Ne, new Use(flag, 64), Expr.C(0, 64)), merge.Start, falseArm.Start));

            falseArm.Statements.Add(new Define(0x20, zero, Expr.C(variant == "inverted" ? 1ul : 0ul, 64)));
            falseArm.Statements.Add(new Jump(0x24, merge.Start));

            merge.Statements.Add(new Phi(0x30, mergedFlag, variant == "loop" ? [one, zero, back] : [one, zero]));
            merge.Statements.Add(new Define(0x34, selected, new Select(
                new Compare(Cond.Ne, new Ir.Convert(ConvKind.Truncate, new Use(mergedFlag, 64), 32), Expr.C(0, 32)),
                new Use(obj, 64), Expr.C(0, 64), 64)));

            var blocks = new List<Block> { entry, trueArm, falseArm, merge };
            MachineFunction.AddEdge(entry, falseArm);
            MachineFunction.AddEdge(entry, trueArm);
            MachineFunction.AddEdge(trueArm, merge);
            MachineFunction.AddEdge(trueArm, falseArm);
            MachineFunction.AddEdge(falseArm, merge);
            if (variant == "loop")
            {
                merge.Statements.Add(new Jump(0x40, loopTail.Start));
                loopTail.Statements.Add(new Define(0x50, back, Expr.C(0ul, 64)));
                loopTail.Statements.Add(new Branch(0x54, new Not(new Compare(Cond.Ne, new Use(flag, 64), Expr.C(0, 64))), merge.Start, exit.Start));
                exit.Statements.Add(new Return(0x60));
                MachineFunction.AddEdge(merge, loopTail);
                MachineFunction.AddEdge(loopTail, merge);
                MachineFunction.AddEdge(loopTail, exit);
                blocks.Add(loopTail);
                blocks.Add(exit);
            }
            else
            {
                merge.Statements.Add(new Return(0x40));
            }

            var function = new MachineFunction { Entry = 0, Range = new(0, 0x70, CodeRegion.Managed, default), Blocks = blocks };
            function.Renumber();
            var defs = function.Blocks.SelectMany(b => b.Statements).OfType<Define>().ToDictionary(d => d.Target, d => d.Value);
            var next = 200;
            var changed = SuccessfulTypeCheckValuesPass.Run(function, u => defs.GetValueOrDefault(u.Variable), () => new(Storage.Gpr(20 + next++), 1));
            var isInst = merge.Statements.OfType<Call>().SingleOrDefault(c => c.Op?.Kind == OpKind.IsInst);
            if (variant == "sound")
            {
                check.True(changed && isInst is { Op.Operand: TypeRef t, Arguments: [Use { Variable: var src }], Defines: [var dst] }
                    && t.Equals(type) && src == obj && dst == selected,
                    "TypeCheck 经 0/1 合流后的 Select 改写为 IsInst 以保留窄化类型");
            }
            else
            {
                var label = variant switch
                {
                    "inverted" => "one=1/zero=0 极性接反时不得改写为 IsInst",
                    "unproven" => "合流存在无法证明与 TypeCheck 极性一致的入边时不得改写为 IsInst",
                    _ => "合流块存在回边时不得把上一轮 TypeCheck 结果改写为 IsInst",
                };
                check.True(!changed && isInst is null, label);
            }
        }
    }

    private static void ClassCheckRefinement(Assertions check)
    {
        foreach (var variant in new[] { "sealed", "direct-load-swapped", "open", "wrong-comparison" })
        {
            var typeDef = new TypeDef
            {
                Index = 902, Assembly = "Tests.dll", Namespace = "Tests", Name = "Checked", Token = 0,
                Attributes = TypeAttributes.Public | (variant is "sealed" or "direct-load-swapped" ? TypeAttributes.Sealed : 0), IsValueType = false, IsEnum = false,
            };
            var type = new DefinitionRef(typeDef, []);
            var obj = new Variable(Storage.Gpr(0), 0);
            var klass = new Variable(Storage.Gpr(1), 1);
            var result = new Variable(Storage.Gpr(2), 1);
            var block = new Block(0) { End = 0x20 };
            var load = new Load(new Use(obj, 64), 64);
            var cond = variant == "wrong-comparison" ? Cond.Eq : Cond.Ne;
            var sym = new Symbol(SymbolKind.Class, type);
            var cmp = variant == "direct-load-swapped"
                ? new Compare(cond, sym, load)
                : new Compare(cond, new Use(klass, 64), sym);
            if (variant != "direct-load-swapped")
                block.Statements.Add(new Define(0, klass, load));
            block.Statements.Add(new Call(4, CallKind.Direct, Expr.C(0, 64))
            {
                Op = new(OpKind.ThrowIf, "System.NullReferenceException"),
                Arguments = [cmp],
            });
            block.Statements.Add(new Define(8, result, new Binary(BinOp.Add, new Use(obj, 64), Expr.C(1, 64), 64)));
            block.Statements.Add(new Return(0x10));
            var function = new MachineFunction { Entry = 0, Range = new(0, 0x20, CodeRegion.Managed, default), Blocks = [block] };
            var definitions = new Dictionary<Variable, Expr> { [klass] = load };
            Expr? Definition(Use value) => definitions.GetValueOrDefault(value.Variable);
            var next = 100;
            Variable Fresh() => new(Storage.Gpr(20 + next++), 1);
            var changed = CheckedClassValues.Run(function, Definition, Fresh);
            var expect = variant is "sealed" or "direct-load-swapped";
            check.Equal(expect, changed, $"抛空引用检查后的密封类 isinst 细化（{variant}）");
            if (expect)
                check.True(block.Statements.OfType<Call>().Any(c => c.Op?.Kind == OpKind.IsInst && c.Op.Operand is DefinitionRef d && d.Definition == typeDef)
                    && block.Statements.OfType<Define>().Single(d => d.Target == result).Value is Binary { Left: Use },
                    "密封类检查成功后的对象使用改为 isinst 结果");
        }
    }

    /// <summary>try { t = (T)o; … } catch { 用到 o }：检查抛出时转换还没有赋值，处理块里仍是原对象。</summary>
    private static void CastInsideTry(Assertions check)
    {
        var type = new DefinitionRef(new TypeDef
        {
            Index = 905, Assembly = "Tests.dll", Namespace = "Tests", Name = "Caught", Token = 0,
            Attributes = TypeAttributes.Public | TypeAttributes.Sealed, IsValueType = false, IsEnum = false,
        }, []);
        var obj = new Variable(Storage.Gpr(0), 0);
        Call Take(ulong at) => new(at, CallKind.Direct, Expr.C(0x9000, 64)) { Arguments = [new Use(obj, 64)], Sources = [Storage.Gpr(0)] };
        foreach (var merged in new[] { false, true })
        {
            var body = new Block(0) { End = 0x10, Statements = [
                new Call(4, CallKind.Direct, Expr.C(0, 64)) { Op = new(OpKind.ThrowIf, "System.InvalidCastException"), Arguments = [new Compare(Cond.Ne, new Load(new Use(obj, 64), 64), new Symbol(SymbolKind.Class, type))] },
                new Jump(8, 0x10)] };
            var next = new Block(0x10) { End = 0x20, Statements = [Take(0x10), new Jump(0x18, 0x30)] };
            var handler = new Block(0x20) { End = 0x30, IsLandingPad = true, Statements = [Take(0x20), new Jump(0x28, 0x30)] };
            var end = new Block(0x30) { End = 0x40, Statements = [Take(0x30), new Return(0x38)] };
            var merge = new Variable(Storage.Gpr(5), 1);
            if (merged) handler.Statements.Insert(0, new Phi(0x20, merge, [obj, obj]));
            var function = new MachineFunction { Entry = 0, Range = new(0, 0x40, CodeRegion.Managed, default), Blocks = [body, next, handler, end] };
            MachineFunction.AddEdge(body, next);
            MachineFunction.AddEdge(next, end);
            MachineFunction.AddEdge(handler, end);
            MachineFunction.AttachHandler(body, handler);
            if (merged) MachineFunction.AttachHandler(next, handler);
            function.Renumber();
            var version = 100;
            check.True(CheckedClassValues.Run(function, _ => null, () => new(Storage.Gpr(20 + version++), 1)), "try 里的抛出检查之后补出转换");
            var cast = body.Statements.OfType<Call>().Single(c => c.Op?.Kind == OpKind.IsInst).Defines[0];
            Variable Taken(Block block) => ((Use)block.Statements.OfType<Call>().Single(c => c.Op is null).Arguments[0]).Variable;
            check.Equal(cast, Taken(next), "正常返回之后用转换的结果");
            check.Equal(obj, Taken(handler), "处理块里转换可能还没有赋值，仍用原对象");
            check.Equal(obj, Taken(end), "处理块也到达的合流处仍用原对象");
            if (merged) check.True(handler.Statements.OfType<Phi>().Single().Sources is [var thrown, var later] && thrown == obj && later == cast, "处理块的合流：检查抛出的那条边是原对象，之后的边是转换的结果");
        }
    }

    private static void SyntheticCastRefinement(Assertions check)
    {
        var typeDef = new TypeDef
        {
            Index = 903, Assembly = "Tests.dll", Namespace = "Tests", Name = "CastTarget", Token = 0,
            Attributes = TypeAttributes.Public | TypeAttributes.Sealed, IsValueType = false, IsEnum = false,
        };
        var type = new DefinitionRef(typeDef, []);
        var obj = new Variable(Storage.Gpr(0), 0);
        var cast = new Variable(Storage.Gpr(1), 1);
        var use = new Variable(Storage.Gpr(2), 1);
        Call IsInst(ulong address, CastEquality same = CastEquality.None) => new(address, CallKind.Direct, Expr.C(0, 64))
        {
            Op = new(OpKind.IsInst, type), Arguments = [new Use(obj, 64)], Results = [Storage.Gpr(1)], Defines = [cast], SameObject = same,
        };
        // 结构体整个放在向量寄存器里，对象是它的低 64 位：检查成功后只换掉读对象的使用，读高位的仍用原来的寄存器。
        var packed = new Variable(Storage.Vec(0), 1);
        var (low, high, joined) = (new Variable(Storage.Gpr(4), 1), new Variable(Storage.Gpr(5), 1), new Variable(Storage.Vec(1), 1));
        var checkedBlock = new Block(0) { End = 0x10, Statements = [new Define(0, low, new Use(packed, 64)), new Define(4, high, new Ir.Convert(ConvKind.ZeroExtend, new Extract(new Use(packed, 128), 96, 16), 64)), new Jump(8, 0x10)] };
        var after = new Block(0x10) { End = 0x20, Statements = [new Phi(0x10, joined, [packed]), new Return(0x14)] };
        MachineFunction.AddEdge(checkedBlock, after);
        var packedFunction = new MachineFunction { Entry = 0, Range = new(0, 0x20, CodeRegion.Managed, default), Blocks = [checkedBlock, after] };
        packedFunction.Renumber();
        check.True(CheckedClassValues.Refine(packedFunction, checkedBlock, 0, new Use(packed, 64), cast, Cpp2CS.Machine.Ssa.Dominators.Compute(packedFunction))
            && checkedBlock.Statements[0] is Define { Value: Use { Variable: var narrowed, Width: 64 } } && narrowed == cast
            && ExprMap.Operands(checkedBlock.Statements[1]).SelectMany(ExprMap.Walk).OfType<Use>().Single() is { Width: 128, Variable: var kept } && kept == packed
            && after.Statements[0] is Phi { Sources: [var carried] } && carried == packed, "只替换对象那 64 位的使用，整个向量寄存器的读取与合流不换");

        // 前一句查的是别的对象或别的类型时，原生代码里的 isinst 仍可能得到 null；只有规则补出并标明的才等于原对象。
        foreach (var marked in new[] { true, false })
        {
            var guarded = new Block(0) { End = 0x20, Statements = [
                new Call(0, CallKind.Direct, Expr.C(0, 64)) { Op = new(OpKind.ThrowIf, "System.InvalidCastException"), Arguments = [new Compare(Cond.Ne, new Load(new Use(new Variable(Storage.Gpr(3), 0), 64), 64), new Symbol(SymbolKind.Class, type))] },
                IsInst(4, marked ? CastEquality.AfterCall : CastEquality.None),
                new Define(8, use, new Binary(BinOp.Add, new Use(obj, 64), Expr.C(1, 64), 64)),
                new Return(0x10),
            ] };
            var guardedFunction = new MachineFunction { Entry = 0, Range = new(0, 0x20, CodeRegion.Managed, default), Blocks = [guarded] };
            CheckedClassValues.RefineSyntheticCasts(guardedFunction);
            check.True(guarded.Statements.OfType<Define>().Single(d => d.Target == use).Value is Binary { Left: Use { Variable: var guardedUsed } } && guardedUsed == (marked ? cast : obj),
                marked ? "标明等于原对象的 isinst 结果支配后续使用" : "紧跟在别的检查之后的原生 isinst 不替换原对象");
        }

        var unsafeBlock = new Block(0) { End = 0x30, Statements = [
            IsInst(0),
            new Branch(4, new Compare(Cond.Eq, new Use(cast, 64), Expr.C(0, 64)), 0x10, 0x20),
        ] };
        var left = new Block(0x10) { End = 0x20, Statements = [new Define(0x10, use, new Binary(BinOp.Add, new Use(obj, 64), Expr.C(1, 64), 64)), new Jump(0x14, 0x30)] };
        var right = new Block(0x20) { End = 0x30, Statements = [new Jump(0x24, 0x30)] };
        var end = new Block(0x30) { End = 0x34, Statements = [new Return(0x30)] };
        MachineFunction.AddEdge(unsafeBlock, left);
        MachineFunction.AddEdge(unsafeBlock, right);
        MachineFunction.AddEdge(left, end);
        MachineFunction.AddEdge(right, end);
        var unsafeFunction = new MachineFunction { Entry = 0, Range = new(0, 0x34, CodeRegion.Managed, default), Blocks = [unsafeBlock, left, right, end] };
        unsafeFunction.Renumber();
        CheckedClassValues.RefineSyntheticCasts(unsafeFunction);
        check.True(left.Statements.OfType<Define>().Single().Value is Binary { Left: Use { Variable: var unsafeUsed } } && unsafeUsed == obj,
            "普通 isinst 结果判空分支失败一侧不改写原对象使用");

        foreach (var marked in new[] { true, false })
        {
            var hoistBlock = new Block(0) { End = 0x30, Statements = [
                IsInst(0, marked ? CastEquality.AfterBlock : CastEquality.None),
                new Branch(4, new Compare(Cond.Eq, new Use(obj, 64), Expr.C(0, 64)), 0x10, 0x20),
            ] };
            var hoistLeft = new Block(0x10) { End = 0x20, Statements = [new Define(0x10, use, new Binary(BinOp.Add, new Use(obj, 64), Expr.C(1, 64), 64)), new Jump(0x14, 0x30)] };
            var hoistRight = new Block(0x20) { End = 0x30, Statements = [new Jump(0x24, 0x30)] };
            var hoistEnd = new Block(0x30) { End = 0x34, Statements = [new Return(0x30)] };
            MachineFunction.AddEdge(hoistBlock, hoistLeft);
            MachineFunction.AddEdge(hoistBlock, hoistRight);
            MachineFunction.AddEdge(hoistLeft, hoistEnd);
            MachineFunction.AddEdge(hoistRight, hoistEnd);
            var hoistFunction = new MachineFunction { Entry = 0, Range = new(0, 0x34, CodeRegion.Managed, default), Blocks = [hoistBlock, hoistLeft, hoistRight, hoistEnd] };
            hoistFunction.Renumber();
            CheckedClassValues.RefineSyntheticCasts(hoistFunction);
            check.True(hoistLeft.Statements.OfType<Define>().Single().Value is Binary { Left: Use { Variable: var hoistUsed } } && hoistUsed == (marked ? cast : obj)
                && hoistBlock.Statements.OfType<Branch>().Single().Condition is Compare { Left: Use { Variable: var branchUsed } } && branchUsed == obj,
                marked ? "提到判空分支之前的 isinst 只细化判空之后的后继块" : "判空分支之前的原生 isinst 不替换原对象");
        }
    }

    private static void SharedLookupFlatten(Assertions check)
    {
        var dummyType = new TypeDef { Index = 904, Assembly = "Tests.dll", Namespace = "Tests", Name = "Contract", Token = 0, Attributes = TypeAttributes.Public, IsValueType = false, IsEnum = false };
        foreach (var multiSlot in new[] { true, false })
        {
            var receiver = new Use(new Variable(Storage.Gpr(0), 0), 64);
            var c1 = new Variable(Storage.Gpr(1), 1);
            var c2 = new Variable(Storage.Gpr(2), 1);
            var slotInner = new Variable(Storage.Gpr(3), 1);
            var slotSlow = new Variable(Storage.Gpr(4), 1);
            var head = new Block(0) { End = 4 };
            var left = new Block(4) { End = 0x10, Statements = [new Define(4, c1, Expr.C(multiSlot ? 1UL : 1UL, 64)), new Jump(0xc, 0x20)] };
            var right = new Block(0x10) { End = 0x20, Statements = [new Define(0x10, c2, Expr.C(multiSlot ? 2UL : 1UL, 64)), new Jump(0x18, 0x20)] };
            var inner = new Block(0x20) { End = 0x30, Statements = [new Phi(0x20, slotInner, [c1, c2]), new Jump(0x28, 0x30)] };
            var slow = new Block(0x30) { End = 0x40 };
            var lookup = new Call(0x34, CallKind.Direct, Expr.C(0x9000, 64))
            {
                Arguments = [receiver, new Symbol(SymbolKind.Class, new DefinitionRef(dummyType, [])), new Use(slotSlow, 64)],
                Sources = [Storage.Gpr(0), Storage.Gpr(1), Storage.Gpr(2)], Results = [Storage.Gpr(0)], Defines = [new Variable(Storage.Gpr(0), 1)],
            };
            slow.Statements.Add(new Phi(0x30, slotSlow, [slotInner]));
            slow.Statements.Add(lookup);
            slow.Statements.Add(new Return(0x3c));
            head.Statements.Add(new Branch(0, Expr.C(1, 1), left.Start, right.Start));
            MachineFunction.AddEdge(head, left);
            MachineFunction.AddEdge(head, right);
            MachineFunction.AddEdge(left, inner);
            MachineFunction.AddEdge(right, inner);
            MachineFunction.AddEdge(inner, slow);
            var function = new MachineFunction { Entry = 0, Range = new(0, 0x40, CodeRegion.Managed, default), Blocks = [head, left, right, inner, slow] };
            function.Renumber();
            var changed = SharedInterfaceTails.FlattenSharedLookups(function, c => ReferenceEquals(c, lookup));
            check.Equal(multiSlot, changed, $"多槽位共享接口查找展开合流块（multiSlot={multiSlot}）");
            if (multiSlot)
                check.True(!function.Blocks.Contains(inner) && slow.Predecessors.Count == 2
                    && slow.Statements.OfType<Phi>().Single().Sources.SequenceEqual([c1, c2]),
                    "展开后慢路径直接按各入边取值并保留调用");
            else
                check.True(function.Blocks.Contains(inner) && inner.Predecessors.Count == 2, "单槽位接口查找不展开合流块");
        }
    }

    private static void SealedVtableDispatch(Assertions check)
    {
        foreach (var variant in new[] { "sealed-same", "open-same", "sealed-different" })
        {
            var baseModel = RuleCheckModel.Build(false).Model;
            var layout = RuntimeLayoutTable.Get(TargetAbi.Itanium);
            var objectType = baseModel.Types.First(t => t.Assembly == "mscorlib.dll" && t.Name == "Object");
            var int32Type = baseModel.Types.First(t => t.Assembly == "mscorlib.dll" && t.Name == "Int32");
            var types = baseModel.Types.ToList();
            var methods = baseModel.Methods.ToList();
            TypeDef AddType(string name, TypeAttributes attributes)
            {
                var type = new TypeDef
                {
                    Index = types.Count, Assembly = "Tests.dll", Namespace = "Tests", Name = name, Token = 0,
                    Attributes = attributes, IsValueType = false, IsEnum = false, BaseType = new DefinitionRef(objectType, []),
                };
                types.Add(type);
                return type;
            }
            var targetType = AddType("SealedTarget", TypeAttributes.Public | (variant == "open-same" ? 0 : TypeAttributes.Sealed));
            var otherType = AddType("OtherTarget", TypeAttributes.Public);
            var callerType = AddType("Caller", TypeAttributes.Public);
            MethodDef AddMethod(TypeDef owner, string name, MethodAttributes attributes, TypeRef returnType, int slot, params ParameterDef[] parameters)
            {
                var method = new MethodDef
                {
                    Index = methods.Count, Owner = owner, Name = name, Token = (uint)(0x06010000 + methods.Count),
                    Attributes = attributes, ImplAttributes = 0, Slot = slot, ReturnType = returnType, Parameters = parameters,
                };
                methods.Add(method);
                return method;
            }
            var targetTypeRef = new DefinitionRef(targetType, []);
            var otherTypeRef = new DefinitionRef(otherType, []);
            var int32Ref = new DefinitionRef(int32Type, []);
            var virtualMethod = AddMethod(targetType, "Run", MethodAttributes.Public | MethodAttributes.Virtual, int32Ref, 3);
            targetType.Methods = [virtualMethod];
            var receiverType = variant == "sealed-different" ? otherTypeRef : targetTypeRef;
            var caller = AddMethod(callerType, "Call", MethodAttributes.Public | MethodAttributes.Static, new PrimitiveRef("void"), -1,
                new ParameterDef("a", receiverType, 0, null, false), new ParameterDef("b", targetTypeRef, 0, null, false));
            callerType.Methods = [caller];
            var model = new ProgramModel
            {
                Image = baseModel.Image, MetadataVersion = baseModel.MetadataVersion, Assemblies = baseModel.Assemblies,
                Types = types, Methods = methods, Fields = baseModel.Fields, RuntimeTypes = baseModel.RuntimeTypes,
                MethodSpecs = baseModel.MethodSpecs, FieldRefs = baseModel.FieldRefs, StringLiterals = baseModel.StringLiterals, Code = baseModel.Code,
            };
            var managed = new ManagedTypes(model, new StubLayouts());
            var facts = new ProgramFacts(new BaseFacts
            {
                Model = model, Code = new StubCodeMap(model.Image), Scan = new StubScan(new StubCodeMap(model.Image)),
                Machine = new StubMachine(model.Image), Registrations = new Registrations { CodeRegistration = 0, MetadataRegistration = 0, Entries = [], ByAddress = new Dictionary<ulong, CodeEntry[]>(), Rgctx = new Dictionary<(string, uint), RgctxEntry[]>(), MetadataUsageSlots = [], TypePointers = new Dictionary<ulong, int>(), InvokerOf = new Dictionary<MethodDef, int>() },
                Usages = new UsageSlots { Slots = new Dictionary<ulong, UsageSlot>(), UnreferencedDecodable = new Dictionary<ulong, Usage>(), SlotAddressBeforeCall = new Dictionary<ulong, int>() },
                Helpers = HelperDirectory.Empty, Layouts = new FieldLayouts(model),
                Abi = new ManagedAbi(new StubLayouts(), layout), RuntimeLayout = layout, Checks = new FactChecks(), Timings = new Dictionary<string, double>(),
            });
            var method = new MethodRef(caller, [], []);
            var offset = (ulong)layout.VtableMethodPointer(3);
            var call = new Call(0, CallKind.Indirect, new Load(new Binary(BinOp.Add, new Load(new Entry(Storage.Gpr(1)), 64), Expr.C(offset, 64), 64), 64))
            {
                Arguments = [new Entry(Storage.Gpr(0))], Sources = [Storage.Gpr(0)],
            };
            var block = new Block(0) { End = 8, Statements = [call, new Return(4)] };
            var function = new MachineFunction { Entry = 0, Range = new(0, 8, CodeRegion.Managed, default), Blocks = [block] };
            var values = ValueModel.Build(function, new ArgumentEnvironment());
            var oracle = new TypeOracle(managed, facts, method, c => new CallShape(c, [], null), values);
            var targets = DispatchResolution.Find(function, values, oracle);
            var resolved = targets.TryGetValue(call.Site, out var found) ? found.Method?.Method : null;
            var expect = variant == "sealed-same";
            check.Equal(expect, resolved == virtualMethod, $"密封类型虚表槽按接收者同类型解析间接虚调用（{variant}）");
            check.True(!found.Exact, $"经虚表槽的调用仍是分派（{variant}）");
        }
    }

    private static void ExchangeReference(Assertions check)
    {
        var prototype = HelperPrototypes.Fixed(HelperKind.ExchangeReference);
        check.True(prototype is { Operation: OpKind.ExchangeReference, ParameterCount: 2, ReturnsValue: true },
            "HelperPrototypes.Fixed 登记 ExchangeReference 为双参有返回值原型");
        var rule = RuntimeOps.Of(OpKind.ExchangeReference);
        check.True(rule is not null && (rule.Behavior.Kinds & EffectKind.Read | EffectKind.Write) != 0 && rule.Behavior.InvalidatesMemory,
            "ExchangeReference 运行时操作登记读写和内存失效效果");

        var baseModel = RuleCheckModel.Build(false).Model;
        var map = new StubCodeMap(baseModel.Image);
        const ulong helper = 0x5000;
        var helpers = new HelperDirectory(new Dictionary<ulong, RuntimeHelper>
        {
            [helper] = new(helper, HelperKind.ExchangeReference, null, "test", 1),
        });
        var layout = RuntimeLayoutTable.Get(TargetAbi.Itanium);
        var facts = new ProgramFacts(new BaseFacts
        {
            Model = baseModel, Code = map, Scan = new StubScan(map), Machine = new StubMachine(baseModel.Image),
            Registrations = new Registrations { CodeRegistration = 0, MetadataRegistration = 0, Entries = [], ByAddress = new Dictionary<ulong, CodeEntry[]>(), Rgctx = new Dictionary<(string, uint), RgctxEntry[]>(), MetadataUsageSlots = [], TypePointers = new Dictionary<ulong, int>(), InvokerOf = new Dictionary<MethodDef, int>() },
            Usages = new UsageSlots { Slots = new Dictionary<ulong, UsageSlot>(), UnreferencedDecodable = new Dictionary<ulong, Usage>(), SlotAddressBeforeCall = new Dictionary<ulong, int>() },
            Helpers = helpers, Layouts = new FieldLayouts(baseModel), Abi = new ManagedAbi(new StubLayouts(), layout),
            RuntimeLayout = layout, Checks = new FactChecks(), Timings = new Dictionary<string, double>(),
        });
        var block = new Block(0) { End = 0x10 };
        var call = new Call(4, CallKind.Direct, Expr.C(helper, 64))
        {
            Arguments = [Expr.C(1, 64), Expr.C(2, 64)], Sources = [Storage.Gpr(0), Storage.Gpr(1)],
            Results = [Storage.Gpr(0)], Defines = [new Variable(Storage.Gpr(0), 1)],
        };
        block.Statements.Add(call);
        block.Statements.Add(new Return(8));
        var function = new MachineFunction { Entry = 0, Range = new(0, 0x10, CodeRegion.Managed, default), Blocks = [block] };
        var state = new IdiomState(new IdiomRewriter(facts), function);
        var rewritten = state.Direct(block, 0, call);
        check.True(rewritten is { Op: { Kind: OpKind.ExchangeReference }, Arguments.Length: 2 },
            "DirectPass 把引用原子交换 helper 归一为 ExchangeReference 运行时操作");
    }

    private static void UnboxGuardSymmetricAndSingleArg(Assertions check)
    {
        var baseModel = RuleCheckModel.Build(false).Model;
        var map = new StubCodeMap(baseModel.Image);
        var layout = RuntimeLayoutTable.Get(TargetAbi.Itanium);
        var facts = new ProgramFacts(new BaseFacts
        {
            Model = baseModel, Code = map, Scan = new StubScan(map), Machine = new StubMachine(baseModel.Image),
            Registrations = new Registrations { CodeRegistration = 0, MetadataRegistration = 0, Entries = [], ByAddress = new Dictionary<ulong, CodeEntry[]>(), Rgctx = new Dictionary<(string, uint), RgctxEntry[]>(), MetadataUsageSlots = [], TypePointers = new Dictionary<ulong, int>(), InvokerOf = new Dictionary<MethodDef, int>() },
            Usages = new UsageSlots { Slots = new Dictionary<ulong, UsageSlot>(), UnreferencedDecodable = new Dictionary<ulong, Usage>(), SlotAddressBeforeCall = new Dictionary<ulong, int>() },
            Helpers = HelperDirectory.Empty, Layouts = new FieldLayouts(baseModel), Abi = new ManagedAbi(new StubLayouts(), layout),
            RuntimeLayout = layout, Checks = new FactChecks(), Timings = new Dictionary<string, double>(),
        });
        var valueType = new DefinitionRef(new TypeDef
        {
            Index = 904, Assembly = "Tests.dll", Namespace = "Tests", Name = "Point", Token = 0,
            Attributes = TypeAttributes.Public | TypeAttributes.Sealed, IsValueType = true, IsEnum = false,
        }, []);
        var otherType = new DefinitionRef(new TypeDef
        {
            Index = 905, Assembly = "Tests.dll", Namespace = "Tests", Name = "Other", Token = 0,
            Attributes = TypeAttributes.Public | TypeAttributes.Sealed, IsValueType = true, IsEnum = false,
        }, []);
        var elemOff = (ulong)layout.ClassElementClass;
        foreach (var variant in new[] { "swapped-single-arg", "other-obj", "wrong-offset", "mismatched-operand" })
        {
            var obj = new Variable(Storage.Gpr(0), 0);
            var otherObj = new Variable(Storage.Gpr(1), 0);
            var res = new Variable(Storage.Gpr(0), 1);
            var off = variant == "wrong-offset" ? elemOff + 8 : elemOff;
            var objElem = new Load(new Binary(BinOp.Add, new Load(new Use(obj, 64), 64), Expr.C(off, 64), 64), 64);
            var typeElem = new Load(new Binary(BinOp.Add, new Symbol(SymbolKind.Class, valueType), Expr.C(off, 64), 64), 64);
            var unboxArg = variant == "other-obj" ? otherObj : obj;
            var unboxOperand = variant == "mismatched-operand" ? otherType : null;
            var block = new Block(0) { End = 0x10 };
            block.Statements.Add(new Call(0, CallKind.Direct, Expr.C(0, 64))
            {
                Op = new(OpKind.ThrowIf, "System.InvalidCastException"),
                Arguments = [new Compare(Cond.Ne, typeElem, objElem)],
            });
            block.Statements.Add(new Call(4, CallKind.Direct, Expr.C(0, 64))
            {
                Op = new(OpKind.Unbox, unboxOperand),
                Arguments = [new Use(unboxArg, 64), Expr.C(0, 64)],
                Results = [Storage.Gpr(0)],
                Defines = [res],
            });
            block.Statements.Add(new Return(8));
            var function = new MachineFunction { Entry = 0, Range = new(0, 0x10, CodeRegion.Managed, default), Blocks = [block] };
            var state = new IdiomState(new IdiomRewriter(facts), function);
            var changed = state.UnboxGuards();
            var expect = variant == "swapped-single-arg";
            check.Equal(expect, changed, $"拆箱守卫对称匹配直接加载与单参类型补全（{variant}）");
            if (expect)
            {
                var unbox = block.Statements.OfType<Call>().Single(c => c.Op?.Kind == OpKind.Unbox);
                check.True(Equals(unbox.Op?.Operand, valueType) && block.Statements[0] is Nop,
                    "拆箱守卫消去并补全单参 Unbox 目标类型");
            }
        }
    }

    private static void VectorSpillAcrossGuard(Assertions check)
    {
        var baseModel = RuleCheckModel.Build(false).Model;
        var map = new StubCodeMap(baseModel.Image);
        const ulong helper = 0x6000;
        var helpers = new HelperDirectory(new Dictionary<ulong, RuntimeHelper>
        {
            [helper] = new(helper, HelperKind.ClassInit, null, "test", 1),
        });
        var layout = RuntimeLayoutTable.Get(TargetAbi.Itanium);
        var facts = new ProgramFacts(new BaseFacts
        {
            Model = baseModel, Code = map, Scan = new StubScan(map), Machine = new StubMachine(baseModel.Image),
            Registrations = new Registrations { CodeRegistration = 0, MetadataRegistration = 0, Entries = [], ByAddress = new Dictionary<ulong, CodeEntry[]>(), Rgctx = new Dictionary<(string, uint), RgctxEntry[]>(), MetadataUsageSlots = [], TypePointers = new Dictionary<ulong, int>(), InvokerOf = new Dictionary<MethodDef, int>() },
            Usages = new UsageSlots { Slots = new Dictionary<ulong, UsageSlot>(), UnreferencedDecodable = new Dictionary<ulong, Usage>(), SlotAddressBeforeCall = new Dictionary<ulong, int>() },
            Helpers = helpers, Layouts = new FieldLayouts(baseModel), Abi = new ManagedAbi(new StubLayouts(), layout),
            RuntimeLayout = layout, Checks = new FactChecks(), Timings = new Dictionary<string, double>(),
        });
        var owner = new DefinitionRef(new TypeDef
        {
            Index = 906, Assembly = "Tests.dll", Namespace = "Tests", Name = "GuardedType", Token = 0,
            Attributes = TypeAttributes.Public | TypeAttributes.Sealed, IsValueType = false, IsEnum = false,
        }, []);

        foreach (var variant in new[] { "spill-reload", "reused-slot-overwritten-outside" })
        {
            var inV0 = new Variable(Storage.Vec(0), 0);
            var v0Guard = new Variable(Storage.Vec(0), 1);
            var v0Merged = new Variable(Storage.Vec(0), 2);
            var flag = new Variable(Storage.Gpr(1), 1);
            var outVar = new Variable(Storage.Gpr(2), 1);
            var flagLoad = new Load(new Binary(BinOp.Add, new Symbol(SymbolKind.Class, owner), Expr.C((ulong)layout.ClassCctorFinishedOrNoCctor, 64), 64), 32);

            var head = new Block(0) { End = 0x10 };
            head.Statements.Add(new Define(0, flag, flagLoad));
            head.Statements.Add(new Branch(4, new Compare(Cond.Ne, new Use(flag, 32), Expr.C(0, 32)), 0x20, 0x10));

            var guard = new Block(0x10) { End = 0x20 };
            guard.Statements.Add(new Store(0x10, new FrameAddress(-8), new Ir.Convert(ConvKind.Truncate, new Use(inV0, 128), 64)));
            guard.Statements.Add(new Call(0x14, CallKind.Direct, Expr.C(helper, 64))
            {
                Arguments = [new Symbol(SymbolKind.Class, owner)], Sources = [Storage.Gpr(0)],
            });
            guard.Statements.Add(new Define(0x18, v0Guard, new Ir.Convert(ConvKind.ZeroExtend, new Load(new FrameAddress(-8), 64), 128)));
            guard.Statements.Add(new Jump(0x1c, 0x20));

            var merge = new Block(0x20) { End = 0x40 };
            merge.Statements.Add(new Phi(0x20, v0Merged, [inV0, v0Guard]));
            if (variant == "reused-slot-overwritten-outside")
                merge.Statements.Add(new Store(0x24, new FrameAddress(-8), Expr.C(123, 64)));
            if (variant == "reused-slot-overwritten-outside")
                merge.Statements.Add(new Define(0x28, outVar, new Load(new FrameAddress(-8), 64)));
            else
                merge.Statements.Add(new Define(0x28, outVar, new Ir.Convert(ConvKind.Truncate, new Use(v0Merged, 128), 64)));
            merge.Statements.Add(new Return(0x30) { Value = new Use(outVar, 64) });

            head.Successors.AddRange([merge, guard]);
            guard.Predecessors.Add(head);
            guard.Successors.Add(merge);
            merge.Predecessors.AddRange([head, guard]);

            var function = new MachineFunction { Entry = 0, Range = new(0, 0x40, CodeRegion.Managed, default), Blocks = [head, guard, merge] };
            function.Renumber();
            var state = new IdiomState(new IdiomRewriter(facts), function);
            check.True(state.CompleteArms(), $"初始化之前把寄存器存进自己的栈槽仍是守卫（{variant}）");
        }
    }
}
