using System.Reflection;
using Cpp2CS.Contracts;
using Cpp2CS.Facts;
using Cpp2CS.Front.X64;
using Cpp2CS.Idioms;
using Cpp2CS.Ir;
using Cpp2CS.Machine.Flow;
using Cpp2CS.Machine.Ssa;
using Cpp2CS.Recovery.Calls;
using Cpp2CS.Recovery.Memory;
using Cpp2CS.Recovery.Shape;
using Cpp2CS.Recovery.Typing;
using Cpp2CS.Recovery.Values;

namespace Cpp2CS.Tests;

/// <summary>
/// 编译器把几条路径的尾部合在一起、把用完的实参槽另作他用、把实参写在动态分配出来的那一段里之后，规则仍按语义认：
/// 检查各在自己的入边上，槽号由各条路径带来，读到的是不是入口时的内容逐次判断。
/// </summary>
internal static class MergedPathChecks
{
    private static readonly Variable Object = new(Storage.Gpr(0), 0), Other = new(Storage.Gpr(1), 0), Flag = new(Storage.Gpr(2), 0);

    private static MachineFunction Graph(params (ulong Start, Stmt[] Statements)[] parts)
    {
        var blocks = parts.Select(p => new Block(p.Start) { End = p.Start + 0x10, Statements = [.. p.Statements] }).ToList();
        foreach (var block in blocks)
            foreach (var target in block.Statements[^1] switch { Jump j => [j.Target], Branch b => [b.Target, b.Fallthrough], _ => Array.Empty<ulong>() })
                MachineFunction.AddEdge(block, blocks.Single(b => b.Start == target));
        var function = new MachineFunction { Entry = 0, Range = new(0, 0x100, CodeRegion.Managed, default), Blocks = blocks };
        function.Renumber();
        return function;
    }

    private static Expr Add(Expr root, long offset) => new Binary(BinOp.Add, root, Expr.C((ulong)offset, 64), 64);
    private static Expr Word(Expr address) => new Load(address, 64);
    private static DefinitionRef Value(string name) => new(new TypeDef
    {
        Index = 910, Assembly = "Tests.dll", Namespace = "Tests", Name = name, Token = 0,
        Attributes = TypeAttributes.Public | TypeAttributes.Sealed, IsValueType = true, IsEnum = false,
    }, []);

    public static void Run(Assertions check)
    {
        var fixture = RuleCheckModel.Build(false, dispatch: true);
        var facts = ContractChecks.GuardFacts(fixture);
        UnboxChecks(check, facts);
        ChosenSlots(check, facts);
        ReusedArguments(check);
        PassedThroughAllocation(check, fixture);
        Receivers(check, fixture);
        PointerResults(check, facts, fixture);
        ResolvedIntoBuffer(check, fixture);
    }

    /// <summary>泛型虚方法的解析：结果从返回值来，或由运行时写进第三个实参所指的缓冲区。</summary>
    private static void ResolvedIntoBuffer(Assertions check, RuleCheckModel.Fixture fixture)
    {
        const ulong resolver = 0x9000;
        var guard = ContractChecks.GuardFacts(fixture);
        var facts = new ProgramFacts(guard.Base with { Helpers = new HelperDirectory(new Dictionary<ulong, RuntimeHelper> { [resolver] = new(resolver, HelperKind.GenericVirtualResolver, null, "test", 1) }) });
        var layout = facts.RuntimeLayout;
        var owner = (DefinitionRef)fixture.HolderClass;
        var generic = new MethodRef(new MethodDef
        {
            Index = 0, Owner = owner.Definition, Name = "Load", Token = 0, Attributes = MethodAttributes.Public | MethodAttributes.Virtual, ImplAttributes = 0, Slot = 3, ReturnType = new PrimitiveRef("void"),
            GenericParameters = [new() { Name = "T", Position = 0, Attributes = 0 }],
        }, [], [fixture.Types.Object]);
        var registers = facts.Abi.Convention.IntegerArguments;
        var buffer = new FrameAddress(-0x20);
        (Store[] Written, Call Resolver) Resolved(Expr third, bool returned = false, bool read = true)
        {
            var (result, target) = (new Variable(Storage.Gpr(0), 5), new Variable(Storage.Gpr(0), 6));
            var function = Graph((0,
            [
                new Call(0, CallKind.Direct, Expr.C(resolver, 64))
                {
                    Arguments = [Word(Add(Word(new Use(Object, 64)), layout.VtableMethodInfo(3))), new Symbol(SymbolKind.Method, generic), third], Sources = [.. registers.Take(3)], Results = [result.Storage], Defines = [result],
                },
                .. read ? new Stmt[] { new Define(4, target, Word(buffer)), new Call(8, CallKind.Indirect, new Use(target, 64)) { Arguments = [new Use(Object, 64)], Sources = [registers[0]] } } : [],
                new Return(12) { Value = returned ? new Use(result, 64) : null },
            ]));
            new IdiomState(new IdiomRewriter(facts), function).Calls();
            return ([.. function.Blocks[0].Statements.OfType<Store>()], function.Blocks[0].Statements.OfType<Call>().First());
        }
        var found = Resolved(buffer);
        check.True(found.Resolver is { Op.Kind: OpKind.ResolveGenericVirtual, Defines: [{ } method] } && found.Written is [{ Target: FrameAddress { Offset: -0x20 }, Value: Load { Address: Binary { Left: Use pointer, Right: Const at } } }, { Target: FrameAddress second, Value: Use held }]
            && pointer.Variable == method && at.Value == (ulong)layout.MethodVirtualPointer && second.Offset == -0x20 + layout.VirtualInvokeDataMethod && held.Variable == method, "解析结果写进缓冲区：补上方法指针与 MethodInfo 的写入");
        check.True(Resolved(buffer, returned: true) is { Written: [], Resolver.Op.Kind: OpKind.ResolveGenericVirtual }, "反例：用的是返回值，第三个寄存器里的帧地址只是残值");
        check.True(Resolved(buffer, read: false).Written is [], "反例：没有人从那里读，不补写入");
        check.True(Resolved(new Use(Other, 64)).Written is [], "反例：第三个实参不是帧上的缓冲区");
    }

    /// <summary>拆箱之前的类型检查各在自己的入边上。</summary>
    private static void UnboxChecks(Assertions check, ProgramFacts facts)
    {
        var (point, other) = (Value("Point"), Value("Other"));
        var element = facts.RuntimeLayout.ClassElementClass;
        Stmt Checked(ulong at, DefinitionRef type, Variable obj) => new Call(at, CallKind.Direct, Expr.C(0, 64))
        {
            Op = new(OpKind.ThrowIf, "System.InvalidCastException"),
            Arguments = [new Compare(Cond.Ne, Word(Add(Word(new Use(obj, 64)), element)), Word(Add(new Symbol(SymbolKind.Class, type), element)))],
        };
        (bool Changed, Call Unbox, MachineFunction Function) Merged(Stmt[] left, Stmt[] right)
        {
            var function = Graph((0, [new Branch(0, new Use(Flag, 1), 0x10, 0x20)]), (0x10, [.. left, new Jump(0x18, 0x30)]), (0x20, [.. right, new Jump(0x28, 0x30)]),
                (0x30, [new Call(0x30, CallKind.Direct, Expr.C(0, 64)) { Op = new(OpKind.Unbox, null), Arguments = [new Use(Object, 64), Expr.C(0, 64)], Results = [Storage.Gpr(0)], Defines = [new(Storage.Gpr(0), 1)] }, new Return(0x34)]));
            var state = new IdiomState(new IdiomRewriter(facts), function);
            return (state.UnboxGuards(), function.Blocks[^1].Statements.OfType<Call>().Single(), function);
        }
        bool Gone(MachineFunction function) => !function.Blocks.SelectMany(b => b.Statements).Any(s => s is Call { Op.Kind: OpKind.ThrowIf });

        var same = Merged([Checked(0x10, point, Object)], [Checked(0x20, point, Object)]);
        check.True(same.Changed && Equals(same.Unbox.Op!.Operand, point) && Gone(same.Function), "两条路径各自检查同一个类型，尾部合用一次拆箱：类型由检查给出");
        var different = Merged([Checked(0x10, point, Object)], [Checked(0x20, other, Object)]);
        check.True(different.Changed && different.Unbox is { Op.Operand: null, Arguments: [_, Use { Variable: var joined }] } && different.Function.Blocks[^1].Statements[0] is Phi phi && phi.Target == joined && Gone(different.Function),
            "两条路径检查的类型不同：类型是合流值，留给路径拆分");
        check.True(!Merged([Checked(0x10, point, Object)], []).Changed, "反例：有一条路径没有检查过");
        check.True(!Merged([Checked(0x10, point, Object)], [Checked(0x20, point, Other)]).Changed, "反例：有一条路径检查的是别的对象");
        check.True(!Merged([Checked(0x10, point, Object)], [Checked(0x20, point, Object), new Call(0x24, CallKind.Direct, Expr.C(0x4000, 64))]).Changed, "反例：检查之后还有调用，检查不能移过它");

        // m_value == (int)obj：检查、读自己的字段、拆箱。检查不能移过读取，拆箱提到检查处。
        MachineFunction Straight(Stmt[] between, DefinitionRef? bound = null, Variable? unboxed = null) => Graph((0, [Checked(4, point, Object), new Jump(8, 0x10)]),
            (0x10, [.. between, new Call(0x18, CallKind.Direct, Expr.C(0, 64)) { Op = new(OpKind.Unbox, null), Arguments = [new Use(unboxed ?? Object, 64), bound is null ? Expr.C(0, 64) : new Symbol(SymbolKind.Class, bound)], Results = [Storage.Gpr(0)], Defines = [new(Storage.Gpr(0), 1)] }, new Return(0x1c)]));
        bool Raised(MachineFunction function) => new IdiomState(new IdiomRewriter(facts), function).UnboxGuards() && Gone(function)
            && function.Blocks[0].Statements is [Call { Address: 4, Op: { Kind: OpKind.Unbox, Operand: var type }, Defines: [{ Version: 1 }] }, Jump] && Equals(type, point)
            && !function.Blocks[1].Statements.Any(s => s is Call);
        var read = new Define(0x10, new(Storage.Temp(40), 1), Word(new Use(Other, 64)));
        var guarded = Straight([read]);
        check.True(Raised(guarded) && guarded.Blocks[1].Statements[0] == read, "检查与拆箱之间隔着读取：拆箱提到检查处，读取照旧在检查之后");
        check.True(!Raised(Straight([read, new Call(0x14, CallKind.Direct, Expr.C(0x4000, 64))])), "反例：检查与拆箱之间还有调用");
        check.True(!Raised(Straight([read, new Store(0x14, new Use(Other, 64), Expr.C(0, 64))])), "反例：检查与拆箱之间写过内存");
        check.True(!Raised(Straight([read], other)), "反例：拆箱的类型与检查的不同");
        check.True(!Raised(Straight([read], unboxed: Other)), "反例：拆的是别的对象");
        var copied = new Variable(Storage.Temp(41), 1);
        check.True(!Raised(Straight([read, new Define(0x14, copied, new Use(Object, 64))], unboxed: copied)), "反例：对象放进了途中才定义的变量，检查处还没有它");
    }

    /// <summary>接口查找的槽号起初是合流值，拆开之后补到查找与调用上。</summary>
    private static void ChosenSlots(Assertions check, ProgramFacts facts)
    {
        var iface = new DefinitionRef(new TypeDef
        {
            Index = 911, Assembly = "Tests.dll", Namespace = "Tests", Name = "IWanted", Token = 0,
            Attributes = TypeAttributes.Public | TypeAttributes.Interface | TypeAttributes.Abstract, IsValueType = false, IsEnum = false,
        }, []);
        (bool Changed, Call[] Calls) Refreshed(Expr number, int known = InterfaceLookups.ChosenSlot)
        {
            var data = new Variable(Storage.Gpr(0), 5);
            var function = Graph((0,
            [
                new Call(0, CallKind.Direct, Expr.C(0, 64)) { Op = new(OpKind.InterfaceInvokeData, ((object?)iface, known)), Arguments = [new Use(Object, 64), new Symbol(SymbolKind.Class, iface), number], Results = [Storage.Gpr(0)], Defines = [data] },
                new Call(4, CallKind.Indirect, Word(new Use(data, 64))) { Op = new(OpKind.CallInterface, ((object?)iface, known)), Arguments = [new Use(Object, 64)], Sources = [Storage.Gpr(0)] },
                new Return(8),
            ]));
            var changed = new IdiomState(new IdiomRewriter(facts), function).RefreshInterfaceOperands();
            return (changed, [.. function.Blocks[0].Statements.OfType<Call>()]);
        }
        check.True(Refreshed(Expr.C(3, 32)) is { Changed: true, Calls: var settled } && settled.All(c => c.Op!.Operand is ValueTuple<object?, int> { Item2: 3 }), "槽号定下来之后，查找与用它结果的调用都补上");
        check.True(Refreshed(new Use(Other, 32)) is { Changed: false, Calls: var open } && open.All(c => c.Op!.Operand is ValueTuple<object?, int> { Item2: InterfaceLookups.ChosenSlot }), "反例：槽号还是变量，不猜");
        check.True(!Refreshed(Expr.C(3, 32), 0).Changed, "反例：已经定下的槽号不改");

        // 槽号由合流块的 φ 带来的查找，合流块按路径分开。
        int Separated(int known)
        {
            var (first, second, picked, data) = (new Variable(Storage.Temp(1), 1), new Variable(Storage.Temp(2), 1), new Variable(Storage.Temp(3), 1), new Variable(Storage.Gpr(0), 5));
            var function = Graph((0, [new Branch(0, new Compare(Cond.Eq, new Use(Flag, 64), Expr.C(0, 64)), 0x10, 0x20)]), (0x10, [new Define(0x10, first, Expr.C(0, 64)), new Jump(0x18, 0x30)]), (0x20, [new Define(0x20, second, Expr.C(5, 64)), new Jump(0x28, 0x30)]),
                (0x30, [new Phi(0x30, picked, [first, second]), new Call(0x34, CallKind.Direct, Expr.C(0, 64)) { Op = new(OpKind.InterfaceInvokeData, ((object?)iface, known)), Arguments = [new Use(Object, 64), new Symbol(SymbolKind.Class, iface), new Use(picked, 64)], Results = [Storage.Gpr(0)], Defines = [data] },
                    new Return(0x38) { Value = new Use(data, 64) }]));
            var fixture = RuleCheckModel.Build(false);
            return PathSplitting.Run(function, f => ValueModel.Build(f, new Arguments()), values => new TypeOracle(fixture.Types, facts, new(fixture.Callers["Store"], [], []), c => new(c, [], null), values),
                new ConservativeCallModel(facts.Abi.Convention), facts.Abi.Convention.StackPointer, new PathSplitting.SplitLabels());
        }
        check.True(Separated(InterfaceLookups.ChosenSlot) == 1, "槽号待定的查找所在的合流块按路径分开");
        check.True(Separated(0) == 0, "反例：槽号已定的不为它拆分");
    }

    /// <summary>实参槽用完之后存别的局部：写入之前读到的仍是入口时的内容。</summary>
    private static void ReusedArguments(Assertions check)
    {
        var fixture = new FoldedCallChecks.Fixture();
        var large = fixture.AddType("Tests.dll", "Large", TypeAttributes.Public | TypeAttributes.SequentialLayout, valueType: true);
        large.Size = 24;
        large.Fields = [.. Enumerable.Range(0, 3).Select(i => new FieldDef { Index = i, Owner = large, Name = $"F{i}", Type = fixture.Int64, Attributes = FieldAttributes.Public, Offset = i * 8 })];
        var abi = new Win64ManagedAbi(new FoldedCallChecks.TestLayouts());
        var method = fixture.AddMethod(fixture.AddType("Tests.dll", "Host", TypeAttributes.Public), "Many", MethodAttributes.Public | MethodAttributes.Static, fixture.Void, 0x06000901,
            [.. Enumerable.Range(0, 5).Select(i => fixture.Param($"p{i}", fixture.Int64)), fixture.Param("large", new DefinitionRef(large, []))]);
        var reference = new MethodRef(method, [], []);
        var signature = abi.Classify(reference, out _)!;
        var machine = abi.Machine(reference, out _)!;
        var (fifth, sixth) = (machine.Arguments[4].Pieces[0].Register, machine.Arguments[5].Pieces[0].Register);
        var incoming = abi.Convention.IncomingStackArgumentOffset(abi.DataLayout);
        var (first, second, address) = (new Variable(Storage.Gpr(8), 1), new Variable(Storage.Gpr(8), 2), new Variable(Storage.Gpr(9), 1));
        var slot = new FrameAddress(incoming + fifth.Index);
        Define[] Read(params Stmt[] between)
        {
            var function = Graph((0, [new Define(0, first, new Load(slot, 64)), .. between, new Define(8, second, new Load(slot, 64)), new Define(9, address, new Load(new FrameAddress(incoming + sixth.Index), 64)), new Return(12)]));
            StackInputNormalizer.Run(function, abi, [signature], out _);
            return [.. function.Blocks[0].Statements.OfType<Define>()];
        }
        bool Incoming(Define define, Storage storage) => define.Value is Use { Variable: { Version: 0, Storage: var s } } && s == storage;

        check.Equal(Bank.Stack, sixth.Bank, "副本的地址在栈上传入");
        check.True(Read() is [var a, var b, var c] && Incoming(a, fifth) && Incoming(b, fifth) && Incoming(c, sixth), "没有写过的实参槽读到的都是入口值，按引用传入的副本读到的是它的地址");
        check.True(Read(new Store(4, slot, Expr.C(7, 64))) is [var before, { Value: Load }, _] && Incoming(before, fifth), "写入之前的读取仍是入口值，之后的读到的是新值");
        check.True(Read(new Call(4, CallKind.Direct, Expr.C(0x4000, 64)) { Arguments = [slot], Sources = [Storage.Gpr(1)] }) is [var early, { Value: Load }, _] && Incoming(early, fifth), "地址交出去之前的读取仍是入口值，之后可能已被改写");

        // 栈上传入的副本地址指着那份副本：经它的读取落在副本里。
        var copied = Graph((0, [new Define(0, address, new Load(new Use(new Variable(sixth, 0), 64), 64)), new Return(4) { Value = new Use(address, 64) }]));
        var facts = fixture.BuildFacts([], abi);
        var layout = MemoryPromotion.Run(copied, machine, new CallShapes(facts, abi, (_, _) => false).Of, abi, new ConservativeCallModel(abi.Convention), abi.Convention.StackPointer);
        check.True(layout.TryGet(out var cells, out _) && cells.Find(LocalSpace.Copy(5), 0, 8) is { Promoted: true }, "经栈上传入的地址读副本，副本的那一段是可提升的单元");
    }

    /// <summary>动态分配之后，局部的地址经写在新分到那一段里的槽交给调用。</summary>
    private static void PassedThroughAllocation(Assertions check, RuleCheckModel.Fixture fixture)
    {
        var abi = new Win64ManagedAbi(fixture.Types.Layouts);
        var method = new MethodRef(fixture.Callers["Convert"], [], []);
        var signature = abi.Machine(method, out _)!;
        var allocated = new Variable(Storage.Gpr(12), 1);
        var passed = new Variable(Storage.Gpr(1), 1);
        bool Promoted(bool leaked)
        {
            var slot = Add(new Use(allocated, 64), 0x20);
            var function = Graph((0,
            [
                new Store(0, new FrameAddress(-0x20), Expr.C(5, 64)),
                new Define(2, allocated, new StackAllocation(2, fixture.Target)),
                new Store(4, slot, new FrameAddress(-0x20)),
                .. leaked ? new Stmt[] { new Call(5, CallKind.Direct, Expr.C(0x4000, 64)) { Arguments = [slot], Sources = [abi.Convention.IntegerArguments[0]] } } : [],
                new Define(6, passed, new Load(slot, 64)),
                new Define(8, new Variable(Storage.Gpr(3), 1), new Load(new Use(passed, 64), 64)),
                new Return(10) { Value = new Use(new Variable(Storage.Gpr(3), 1), 64) },
            ]));
            var layout = MemoryPromotion.Run(function, signature, c => new(c, [], null), abi, new ConservativeCallModel(abi.Convention), abi.Convention.StackPointer);
            return layout.TryGet(out _, out _) && !function.Blocks[0].Statements.SelectMany(ExprMap.Operands).SelectMany(ExprMap.Walk).Any(e => e is Load);
        }
        check.True(Promoted(false), "局部的地址只经分配出来的私有槽转手，局部照旧提升");
        check.True(!Promoted(true), "反例：那个槽的地址也交了出去，别人拿得到局部的地址");
    }

    private sealed class Arguments : IValueEnvironment
    {
        public Sym? Entry(SymTable syms, Storage storage) => syms.Arg((int)storage.Index, 64);
        public Sym? CallResult(SymTable syms, Call call, int index, IReadOnlyList<Sym> arguments) => null;
        public Sym? MetadataRead(SymTable syms, Sym address, int width) => null;
    }

    /// <summary>经虚表槽的调用：接收者在哪个位置由方法的签名定，而且一定是对象。</summary>
    private static void Receivers(Assertions check, RuleCheckModel.Fixture fixture)
    {
        MethodRef? Resolved(IManagedAbi abi, int position, TypeRef type)
        {
            var register = abi.Convention.IntegerArguments[position];
            var facts = new ProgramFacts(new BaseFacts { Model = fixture.Model, Abi = abi, RuntimeLayout = RuntimeLayoutTable.Get(TargetAbi.Msvc) });
            var call = new Call(0, CallKind.Indirect, Expr.C(0x4000, 64)) { Op = new(OpKind.CallVirtual, 0), Arguments = [new Use(new Variable(register, 0), 64)], Sources = [register] };
            var function = Graph((0, [call, new Return(4)]));
            var values = ValueModel.Build(function, new Arguments());
            var host = new TypeDef { Index = 912, Assembly = "Tests.dll", Namespace = "Tests", Name = "Host", Token = 0, Attributes = TypeAttributes.Public, IsValueType = false, IsEnum = false };
            var caller = new MethodDef
            {
                Index = 0, Owner = host, Name = "Call", Token = 0, Attributes = MethodAttributes.Public | MethodAttributes.Static, ImplAttributes = 0, Slot = -1, ReturnType = new PrimitiveRef("void"),
                Parameters = [.. Enumerable.Range(0, 8).Select(i => new ParameterDef($"p{i}", type, 0, null, false))],
            };
            var oracle = new TypeOracle(fixture.Types, facts, new(caller, [], []), c => new(c, [], null), values);
            return DispatchResolution.Find(function, values, oracle).TryGetValue(call.Site, out var found) ? found.Method : null;
        }
        // 经缓冲区返回大结构体的方法：缓冲区占去第一个整数实参，接收者在第二个。
        MethodRef? Buffered(int position)
        {
            var f = new FoldedCallChecks.Fixture();
            var large = f.AddType("Tests.dll", "Large", TypeAttributes.Public | TypeAttributes.SequentialLayout, valueType: true);
            large.Size = 24;
            large.Fields = [.. Enumerable.Range(0, 3).Select(i => new FieldDef { Index = i, Owner = large, Name = $"F{i}", Type = f.Int64, Attributes = FieldAttributes.Public, Offset = i * 8 })];
            var owner = f.AddType("Tests.dll", "Producer", TypeAttributes.Public);
            owner.Methods = [new() { Index = 0, Owner = owner, Name = "Produce", Token = 0, Attributes = MethodAttributes.Public | MethodAttributes.Virtual, ImplAttributes = 0, Slot = 4, ReturnType = new DefinitionRef(large, []), Parameters = [] }];
            var abi = new Win64ManagedAbi(new FoldedCallChecks.TestLayouts());
            var caller = f.AddMethod(f.AddType("Tests.dll", "Host", TypeAttributes.Public), "Call", MethodAttributes.Public | MethodAttributes.Static, f.Void, 0x06000950, [.. Enumerable.Range(0, 8).Select(i => f.Param($"p{i}", new DefinitionRef(owner, [])))]);
            var register = abi.Convention.IntegerArguments[position];
            var call = new Call(0, CallKind.Indirect, Expr.C(0x4000, 64)) { Op = new(OpKind.CallVirtual, 4), Arguments = [new Use(new Variable(register, 0), 64)], Sources = [register] };
            var function = Graph((0, [call, new Return(4)]));
            var values = ValueModel.Build(function, new Arguments());
            var oracle = new TypeOracle(f.Types, f.BuildFacts([], abi), new(caller, [], []), c => new(c, [], null), values);
            return DispatchResolution.Find(function, values, oracle).TryGetValue(call.Site, out var found) ? found.Method : null;
        }
        check.True(Buffered(1)?.Method.Name == "Produce", "结果缓冲区占去第一个整数实参时，接收者在第二个");
        check.True(Buffered(0) is null, "反例：结果缓冲区的位置上不是接收者");
        var win64 = new Win64ManagedAbi(fixture.Types.Layouts);
        var holder = (DefinitionRef)fixture.HolderClass;
        check.True(Resolved(win64, 0, holder)?.Method == holder.Definition.Methods.Single(m => m.Name == "Virtual"), "接收者在第一个整数实参");
        check.True(Resolved(win64, 1, holder) is null, "反例：方法不经缓冲区返回，第二个整数实参不是它的接收者");
        check.True(Resolved(win64, 0, fixture.Types.Int32) is null, "反例：还没有定下类型的字先被当成整数，不按整数的虚表分派");
    }

    /// <summary>经确定的 MethodInfo 取指针调用，返回寄存器里就是它声明的返回类型。</summary>
    private static void PointerResults(Assertions check, ProgramFacts facts, RuleCheckModel.Fixture fixture)
    {
        var convert = new MethodRef(fixture.Callers["Convert"], [], []);
        var (own, foreign) = (new Variable(facts.Abi.Convention.IntegerResults[0], 1), new Variable(facts.Abi.Convention.FloatResults[0], 1));
        var function = Graph((0,
        [
            new Call(0, CallKind.Indirect, Word(new Symbol(SymbolKind.Method, convert))) { Op = new(OpKind.CallMethodPointer, convert), Results = [own.Storage, foreign.Storage], Defines = [own, foreign] },
            new Return(4),
        ]));
        var query = DelegateCallNormalizer.TypeQuery(facts, function);
        check.True(Equals(query(new Use(own, 64)), convert.Method.ReturnType), "经方法指针调用的结果取方法声明的返回类型");
        check.True(query(new Use(foreign, 64)) is null, "反例：不放返回值的寄存器没有类型");
    }
}
