using System.Reflection;
using Cpp2CS.Facts;
using Cpp2CS.Idioms;
using Cpp2CS.Ir;
using Cpp2CS.Kernel.Callees;
using Cpp2CS.Machine.Flow;
using Cpp2CS.Output;
using Cpp2CS.Recovery;
using Cpp2CS.Recovery.Calls;
using Cpp2CS.Recovery.Inlining;
using Cpp2CS.Recovery.Typing;
using Cpp2CS.Recovery.Values;
using Mono.Cecil.Cil;

namespace Cpp2CS.Tests;

/// <summary>调用的目标、运行时操作的操作数、实参与接收者的类型：凭什么认，以及哪些情形不能认。</summary>
internal static class CallTargetChecks
{
    private static readonly Variable Object = new(Storage.Gpr(6), 0), Other = new(Storage.Gpr(7), 0);

    public static void Run(Assertions check)
    {
        var fixture = RuleCheckModel.Build(false);
        var facts = ContractChecks.GuardFacts(fixture);
        KnownClasses(check, facts, fixture);
        Bounds(check);
        SharedResolutions(check, facts, fixture);
        TruncatedFractions(check, facts, fixture);
        IdleMethodInfo(check);
        DispatchedArguments(check);
        ReachableStub(check);
        GenericReceivers(check);
        OverlaidFields(check);
        Misfits(check);
        LaterResults(check);
        InterfaceReceivers(check);
        MaskedObjects(check);
        StackInputs(check);
        CheckedDirectly(check);
        InteriorPointers(check);
        ReinterpretedReferences(check);
        HeldReferences(check);
    }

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

    /// <summary>判过“对象的类就是 T”之后只剩对象的类：在支配的那一支上就是 T，另一支上不是。</summary>
    private static void KnownClasses(Assertions check, ProgramFacts facts, RuleCheckModel.Fixture fixture)
    {
        var type = new Symbol(SymbolKind.Class, fixture.HolderClass);
        (TypeRef? Equal, TypeRef? Different) Typed(OpKind kind, Cond condition, Expr compared, int arguments = 1)
        {
            var klass = new Variable(Storage.Temp(1), 1);
            Call Operation(ulong at) => new(at, CallKind.Direct, Expr.C(0, 64)) { Op = new(kind, null), Arguments = [.. Enumerable.Repeat<Expr>(new Use(klass, 64), arguments)] };
            var (yes, no) = (Operation(0x10), Operation(0x20));
            var function = Graph((0, [new Define(0, klass, new Load(new Use(Object, 64), 64)), new Branch(4, new Compare(condition, new Use(klass, 64), compared), 0x10, 0x20)]), (0x10, [yes, new Return(0x14)]), (0x20, [no, new Return(0x24)]));
            CallsPass.Calls(new IdiomState(new IdiomRewriter(facts), function));
            TypeRef? At(ulong start) => function.Blocks.Single(b => b.Start == start).Statements.OfType<Call>().Single() is { Op.Operand: TypeRef named, Arguments: [Symbol] } ? named : null;
            return (At(0x10), At(0x20));
        }
        foreach (var kind in new[] { OpKind.NewObject, OpKind.RunClassConstructor, OpKind.InitClass })
        {
            check.True(Typed(kind, Cond.Eq, type) is ({ } equal, null) && equal.Equals(fixture.HolderClass), $"{kind}：相等的那一支上操作数就是比较的类，反例：不等的那一支上不是");
            check.True(Typed(kind, Cond.Ne, type) is (null, { } otherwise) && otherwise.Equals(fixture.HolderClass), $"{kind}：判不等时是另一支");
        }
        check.True(Typed(OpKind.NewObject, Cond.Ult, type) is (null, null), "反例：不是判等");
        check.True(Typed(OpKind.NewObject, Cond.Eq, new Use(Other, 64)) is (null, null), "反例：比的不是已知的类");
        check.True(Typed(OpKind.IsInst, Cond.Eq, type, 2) is (null, null), "反例：实参里还有对象的操作，不拿来当类");
    }

    /// <summary>越界条件按无符号取值逐点核对：拆出来的（下标，长度）越界当且仅当原条件成立；拆不开的不勉强。</summary>
    private static void Bounds(Assertions check)
    {
        var (index, length) = (new Use(Object, 32), new Use(Other, 32));
        uint[] samples = [0, 1, 2, 3, 4, 5, 0x7fffffff, 0x80000000, uint.MaxValue];
        foreach (var condition in new[] { Cond.Uge, Cond.Ule, Cond.Ult, Cond.Ugt })
            foreach (var (left, right) in new (Expr, Expr)[] { (index, length), (length, index), (length, Expr.C(3, 32)), (Expr.C(3, 32), length), (index, Expr.C(3, 32)), (length, Expr.C(0, 32)), (Expr.C(0, 32), length) })
            {
                var compare = new Compare(condition, left, right);
                var variable = left is Const || right is Const;
                var strict = condition is Cond.Ult or Cond.Ugt;
                var expected = !strict || (condition == Cond.Ult ? right : left) is Const { Value: > 0 };
                var parts = BoundsPass.Bounds(compare);
                check.Equal(expected, parts is not null, $"{condition}（{left}，{right}）能不能拆成下标与长度");
                if (parts is not [var at, var limit]) continue;
                ulong Of(Expr value, uint i, uint n) => value switch { Const c => c.Value, Use use when use.Variable == Object => i, _ => n };
                check.True(samples.All(i => samples.All(n =>
                {
                    var (a, b) = (Of(left, i, n), Of(right, i, n));
                    var thrown = condition switch { Cond.Uge => a >= b, Cond.Ule => a <= b, Cond.Ult => a < b, _ => a > b };
                    return thrown == (Of(at, i, n) >= Of(limit, i, n));
                })), $"{condition}（{left}，{right}）拆开后越界的情形不变");
            }
    }

    /// <summary>几次泛型虚调用共用解析：解析哪个方法由合流选出时分开，本来就是同一个时不分。</summary>
    private static void SharedResolutions(Assertions check, ProgramFacts guard, RuleCheckModel.Fixture fixture)
    {
        const ulong resolve = 0x9000;
        var facts = new ProgramFacts(guard.Base with { Helpers = new HelperDirectory(new Dictionary<ulong, RuntimeHelper> { [resolve] = new(resolve, HelperKind.VirtualMethodLookup, null, "test", 1) }) });
        var method = new MethodDef { Name = "Handle", Token = 0, Index = 1, Owner = ((DefinitionRef)fixture.HolderClass).Definition, Attributes = MethodAttributes.Virtual, ImplAttributes = 0, Address = 0, Slot = 5 };
        Symbol Instance(TypeRef argument) => new(SymbolKind.Method, new MethodRef(method, [], [argument]));
        (bool Split, Expr[] Methods) Merged(Expr first, Expr second)
        {
            var (one, two, chosen, slot) = (new Variable(Storage.Temp(1), 1), new Variable(Storage.Temp(2), 1), new Variable(Storage.Temp(3), 1), new Load(new Binary(BinOp.Add, new Load(new Use(Object, 64), 64), Expr.C(0x200, 64), 64), 64));
            var function = Graph((0, [new Branch(0, new Compare(Cond.Ne, new Use(Other, 64), Expr.C(0, 64)), 0x10, 0x20)]),
                (0x10, [new Define(0x10, one, first), new Jump(0x18, 0x30)]), (0x20, [new Define(0x20, two, second), new Jump(0x28, 0x30)]),
                (0x30, [new Phi(0x30, chosen, [one, two]), new Call(0x34, CallKind.Direct, Expr.C(resolve, 64)) { Arguments = [slot, new Use(chosen, 64), new FrameAddress(-0x20)], Sources = [.. facts.Abi.Convention.IntegerArguments.Take(3)] }, new Return(0x38)]));
            var state = new IdiomState(new IdiomRewriter(facts), function);
            var split = state.SplitMergedPaths();
            var defined = function.Blocks.SelectMany(b => b.Statements).OfType<Define>().ToDictionary(d => d.Target, d => d.Value);
            return (split, [.. function.Blocks.SelectMany(b => b.Statements).OfType<Call>().Select(c => c.Arguments[1] is Use use ? defined.GetValueOrDefault(use.Variable, use) : c.Arguments[1])]);
        }
        var (text, number) = (Instance(fixture.HolderClass), Instance(fixture.Types.Object));
        check.True(Merged(text, number) is (true, [var a, var b]) && new[] { a, b }.ToHashSet().SetEquals([text, number]), "两条路径解析不同的泛型虚方法：各解析各的");
        check.True(Merged(text, new Load(new Use(Other, 64), 64)) is (false, [_]), "反例：有一条路径上说不清是哪个方法，不分");
    }

    /// <summary>静态链接的 modf 就是 Math.ModF 的实现：别处直接调用它时和动态导入的一样归一；Math 自己的方法里那是源码写的调用。</summary>
    private static void TruncatedFractions(Assertions check, ProgramFacts guard, RuleCheckModel.Fixture fixture)
    {
        const ulong entry = 0x7000;
        MethodDef Owned(string name) => new()
        {
            Name = name, Token = 0, Index = 3, Attributes = MethodAttributes.Static, ImplAttributes = MethodImplAttributes.InternalCall, Address = 0, Slot = -1,
            Owner = new() { Index = 920, Assembly = "mscorlib.dll", Namespace = "System", Name = "Math", Token = 0, Attributes = TypeAttributes.Public, IsValueType = false, IsEnum = false },
            ReturnType = fixture.Types.Double, Parameters = [new("x", fixture.Types.Double, 0, null, false), new("whole", new PointerRef(fixture.Types.Double), 0, null, false)],
        };
        bool Imported(string name)
        {
            var native = Owned(name);
            var facts = new ProgramFacts(guard.Base with { InternalCalls = new(new Dictionary<ulong, MethodDef[]> { [entry] = [native] }, new HashSet<ulong> { entry }) });
            var call = new Call(0, CallKind.Direct, Expr.C(entry, 64)) { Arguments = [new Use(new(Storage.Vec(0), 0), 128), new FrameAddress(-0x20)], Sources = [Storage.Vec(0), Storage.Gpr(2)] };
            var function = Graph((0, [call, new Return(4)]));
            return new IdiomState(new IdiomRewriter(facts), function).Direct(function.Blocks[0], 0, call) is { Op: { Kind: OpKind.Import, Operand: "modf" } };
        }
        check.True(Imported("ModF"), "直接调用 Math.ModF 的实现体：当作 modf");
        check.True(!Imported("Floor"), "反例：同样写法的别的内部调用不是 modf");

        // 整数部分写进归位区：那里只归本函数，读写都看得见；归位区之外是调用方的内存。
        bool Split(long offset, (long, long)? home)
        {
            var (fraction, next) = (new Variable(Storage.Vec(0), 1), 1);
            var call = new Call(0, CallKind.Direct, Expr.C(0, 64)) { Op = new(OpKind.Import, "modf"), Arguments = [new Use(new(Storage.Vec(0), 0), 128), new FrameAddress(offset)], Sources = [Storage.Vec(0), Storage.Gpr(2)], Results = [Storage.Vec(0)], Defines = [fraction] };
            var function = Graph((0, [call, new Return(4)]));
            MathImportNormalizer.Run(function, () => new(Storage.Temp(next++), 1), guard.Abi.Convention, home);
            return !function.Blocks[0].Statements.OfType<Call>().Any();
        }
        check.True(Split(-0x20, null) && Split(0x10, (8, 0x28)), "整数部分写进本函数的帧或归位区：展开成运算");
        check.True(!Split(0x10, null) && !Split(0x28, (8, 0x28)), "反例：写到归位区之外，那是调用方的内存");
    }

    /// <summary>非泛型方法的 MethodInfo 不带信息，那个寄存器里是什么都不算读；共用代码的泛型方法靠它区分实例。</summary>
    private static void IdleMethodInfo(Assertions check)
    {
        var f = new FoldedCallChecks.Fixture();
        var host = f.AddType("Tests.dll", "Host", TypeAttributes.Public);
        var plain = f.AddMethod(host, "Plain", MethodAttributes.Public | MethodAttributes.Static, f.Void, 0x06000a01, f.Param("x", f.Int64));
        var generic = f.AddMethod(host, "Generic", MethodAttributes.Public | MethodAttributes.Static, f.Void, 0x06000a02, f.Param("x", f.Int64));
        generic.GenericParameters = [new() { Name = "T", Position = 0, Attributes = 0 }];
        var wide = f.AddMethod(host, "Wide", MethodAttributes.Public | MethodAttributes.Static, f.Void, 0x06000a03, f.Param("x", f.Int64), f.Param("y", f.Int64));
        Storage? Idle(params MethodRef[] methods) => f.BuildFacts(new Dictionary<ulong, MethodRef[]> { [0x4000] = methods }).IdleMethodInfo(0x4000);
        check.Equal(Storage.Gpr(1), Idle(new MethodRef(plain, [], [])), "非泛型方法：排在实参之后的寄存器");
        check.True(Idle(new MethodRef(generic, [], [f.Object])) is null, "反例：泛型方法的 MethodInfo 说明是哪个实例");
        check.True(Idle(new(plain, [], []), new(wide, [], [])) is null, "反例：同一地址上几个方法的位置不同，那里可能是实参");
        check.True(f.BuildFacts([]).IdleMethodInfo(0x4000) is null, "反例：不知道是哪个方法");
    }

    /// <summary>接口调用按声明的签名取实参，其余寄存器里是残值；间接调用不知道收什么。</summary>
    private static void DispatchedArguments(Assertions check)
    {
        var f = new FoldedCallChecks.Fixture();
        var shape = f.AddType("Tests.dll", "IShape", TypeAttributes.Public | TypeAttributes.Interface | TypeAttributes.Abstract);
        f.AddMethod(shape, "Area", MethodAttributes.Public | MethodAttributes.Virtual | MethodAttributes.Abstract, f.Int64, 0x06000a10, 0, 0, [f.Param("scale", f.Int64)]);
        Call Invoke(RuntimeOp? operation, params ulong[] values) => new(0, CallKind.Indirect, new Use(Object, 64)) { Op = operation, Arguments = [.. values.Select(v => Expr.C(v, 64))], Sources = [.. values.Select((_, i) => Storage.Gpr(i))] };
        var known = new RuntimeOp(OpKind.CallInterface, ((object?)new DefinitionRef(shape, []), 0));
        var shapes = new NormalizedShapes(f.BuildFacts([]).Base);
        check.True(shapes.Passed(Invoke(known, 1, 2, 3, 4, 5)) is { Sources: var kept, Arguments: [Const { Value: 1 }, Const { Value: 2 }, ..] } && kept.All(r => r.Index <= 2), "接口调用：只比较接收者、实参与 MethodInfo");
        check.True(shapes.Passed(Invoke(known with { Operand = ((object?)new DefinitionRef(shape, []), 7) }, 1, 2)) is null && shapes.Passed(Invoke(null, 1, 2)) is null, "反例：不知道叫的是哪个声明，不比较");
    }

    /// <summary>几个内部调用共用一份实现、签名又不同：调用方只访问得到其中一个时按它的签名取实参，访问得到几个时说不清。</summary>
    private static void ReachableStub(Assertions check)
    {
        const ulong entry = 0x4000;
        string? Named(MethodAttributes access)
        {
            var f = new FoldedCallChecks.Fixture();
            MethodDef Internal(string owner, string name, MethodAttributes attributes, uint token, params ParameterDef[] parameters) =>
                f.AddMethod(f.AddType("Core.dll", owner, TypeAttributes.Public), name, attributes | MethodAttributes.Static, f.Void, token, MethodImplAttributes.InternalCall, parameters);
            MethodDef[] shared = [Internal("Files", "Dump", access, 0x06000a20), Internal("Pool", "Report", MethodAttributes.Public, 0x06000a21, f.Param("x", f.Int32))];
            var caller = new MethodRef(f.AddMethod(f.AddType("Core.dll", "Queue", TypeAttributes.Public), "Run", MethodAttributes.Public | MethodAttributes.Static, f.Void, 0x06000a22), [], []);
            var facts = f.BuildFacts([], internalCalls: new(new Dictionary<ulong, MethodDef[]> { [entry] = shared }, new HashSet<ulong> { entry }));
            var shape = new CallShapes(facts, facts.Abi, (_, _) => false).Of(new Call(0, CallKind.Direct, Expr.C(entry, 64)), caller);
            return shape is { Signature.Arguments.Length: 1, Candidates: [var only] } ? only.Method.Name : null;
        }
        check.Equal("Report", Named(MethodAttributes.Private), "另一个访问不到：按访问得到的那个取实参");
        check.True(Named(MethodAttributes.Public) is null, "反例：两个都访问得到，签名不同，不猜");
    }

    /// <summary>T 约束到一个类：取它的字段、拿它建委托时先装箱，不加转换；接收者不是类型形参时照旧。</summary>
    private static void GenericReceivers(Assertions check)
    {
        var fixture = RuleCheckModel.Build(false);
        var types = fixture.Types;
        var (method, holder) = (fixture.Callers["Store"], (DefinitionRef)fixture.HolderClass);
        method.GenericParameters = [new() { Name = "U", Position = 0, Attributes = 0, Constraints = [holder] }];
        var parameter = MethodRef.Open(method).MethodArguments[0];
        var field = new FieldRef(fixture.ClassReadonlyField, holder);
        var instance = new MethodDef { Name = "Close", Token = 0x06000a30, Index = 77, Owner = holder.Definition, Attributes = MethodAttributes.Public, ImplAttributes = 0, Address = 0, Slot = -1, ReturnType = new PrimitiveRef("void"), Parameters = [] };
        Instruction[] Emit(TypeRef receiver, bool store)
        {
            var argument = new ArgumentValue(0, receiver, 64);
            method.Parameters = [new("value", receiver, 0, null, false)];
            var place = new FieldValue(argument, field, fixture.Target, 32);
            ManagedStatement[] statements = store ? [new ManagedStore(0, place, new ComposedValue(fixture.Target, []))] : [new ManagedAssignment(0, new LocalValue(new(Storage.Temp(900), 1), fixture.Target, 32), place)];
            return [.. new BodyEmitter(new Skeleton(fixture.Model, types), types).BuildInstance(new(MethodRef.Open(method), [new(0, [.. statements, new ManagedReturn(4, null)])])).Instructions];
        }
        bool Boxed(Instruction[] code, params Code[] uses) => code.Zip(code.Skip(1)).Any(p => p.First.OpCode.Code == Code.Box && uses.Contains(p.Second.OpCode.Code)) && code.All(i => i.OpCode.Code != Code.Castclass);
        check.True(Boxed(Emit(parameter, store: false), Code.Ldfld, Code.Ldflda) && Boxed(Emit(parameter, store: true), Code.Ldfld, Code.Ldflda), "读写 T 的字段：先装箱");
        // 拿对象的方法建委托，目标是对象：同样先装箱；没有约束说明它有这个方法时才转换。
        var f = new FoldedCallChecks.Fixture();
        var panel = f.AddType("Tests.dll", "Panel", TypeAttributes.Public);
        var action = f.AddType("Tests.dll", "Handler", TypeAttributes.Public | TypeAttributes.Sealed);
        action.BaseType = new DefinitionRef(f.AddType("mscorlib.dll", "MulticastDelegate", TypeAttributes.Public, ns: "System"), []);
        f.AddMethod(action, ".ctor", MethodAttributes.Public | MethodAttributes.SpecialName | MethodAttributes.RTSpecialName, f.Void, 0x06000a31, f.Param("target", f.Object), f.Param("method", f.Types.Corlib("System.IntPtr")!));
        var shut = f.AddMethod(panel, "Shut", MethodAttributes.Public, f.Void, 0x06000a32);
        Code[] Delegated(TypeRef[] constraints, bool generic)
        {
            var maker = f.AddMethod(panel, $"Make{constraints.Length}{generic}", MethodAttributes.Public | MethodAttributes.Static, f.Void, 0x06000a33);
            maker.GenericParameters = [new() { Name = "U", Position = 0, Attributes = 0, Constraints = constraints }];
            var open = MethodRef.Open(maker);
            var receiver = generic ? open.MethodArguments[0] : new DefinitionRef(panel, []);
            maker.Parameters = [new("value", receiver, 0, null, false)];
            var made = new DelegateValue(new DefinitionRef(action, []), new ArgumentValue(0, receiver, 64), new(shut, [], []), DelegateBinding.ClosedInstance);
            return [.. new BodyEmitter(new Skeleton(f.Model, f.Types), f.Types).BuildInstance(new(open, [new(0, [new ManagedAssignment(0, new LocalValue(new(Storage.Temp(901), 1), made.Type, 64), made), new ManagedReturn(4, null)])])).Instructions.Select(i => i.OpCode.Code)];
        }
        check.True(Delegated([new DefinitionRef(panel, [])], generic: true) is var bound && bound.Contains(Code.Box) && !bound.Contains(Code.Castclass), "T 约束到这个类：装箱后就是目标");
        check.True(Delegated([], generic: true) is var loose && loose.Contains(Code.Box) && loose.Contains(Code.Castclass), "没有约束：装箱后还要转换");
        check.True(!Delegated([], generic: false).Contains(Code.Box), "反例：目标本来就是这个类，不装箱");
        check.True(Emit(holder, store: false).Concat(Emit(holder, store: true)).All(i => i.OpCode.Code != Code.Box), "反例：接收者本来就是这个类，不装箱");
    }

    /// <summary>显式布局里占着同一段字节的字段：要哪种类型就用那种类型的一个，值与地址都是；位置不同的不能用。</summary>
    private static void OverlaidFields(Assertions check)
    {
        string[] Used(int real, int at, bool address)
        {
            var f = new FoldedCallChecks.Fixture();
            var number = f.Types.Corlib("System.UInt64")!;
            var union = f.AddType("Tests.dll", "Union", TypeAttributes.Public | TypeAttributes.ExplicitLayout, valueType: true);
            FieldDef Field(int index, string name, TypeRef type, int offset) => new() { Index = index, Owner = union, Name = name, Type = type, Attributes = FieldAttributes.Public, Offset = offset };
            union.Size = 16;
            union.Fields = [Field(0, "Bits", f.Int64, 0), Field(1, "Tail", f.Int64, 8), Field(2, "Unsigned", number, real)];
            // 它自己是另一个结构体的第二个字段。
            var outer = f.AddType("Tests.dll", "Outer", TypeAttributes.Public, valueType: true);
            outer.Size = 24;
            outer.Fields = [new() { Index = 0, Owner = outer, Name = "First", Type = f.Int64, Attributes = FieldAttributes.Public, Offset = 0 }, new() { Index = 1, Owner = outer, Name = "Inner", Type = new DefinitionRef(union, []), Attributes = FieldAttributes.Public, Offset = 8 }];
            var use = f.AddMethod(((DefinitionRef)number).Definition, "Use", MethodAttributes.Public, f.Void, 0x06000a41);
            var caller = f.AddMethod(f.AddType("Tests.dll", "Host", TypeAttributes.Public), "Caller", MethodAttributes.Public | MethodAttributes.Static, address ? f.Void : number, 0x06000a40, f.Param("value", new ByRefRef(new DefinitionRef(outer, []))));
            var place = new Binary(BinOp.Add, new Use(new(Storage.Gpr(0), 0), 64), Expr.C((ulong)(8 + at), 64), 64);
            Block block = new(0) { End = 0x100, Statements = address
                ? [new Call(0x10, CallKind.Direct, Expr.C(0x5000, 64)) { Resolved = new(use, [], []), Sources = [Storage.Gpr(0), Storage.Gpr(1)], Arguments = [place, Expr.C(0, 64)] }, new Return(0xf0)]
                : [new Return(0xf0) { Pieces = [new(0, new Load(place, 64))] }] };
            var (blocks, holes) = LocationChecks.Lowered(f, caller, [block]);
            return holes > 0 ? ["洞"] : [.. blocks.SelectMany(b => b.Statements).SelectMany(ManagedValues.Of).SelectMany(ManagedValues.Walk).OfType<FieldValue>().Select(v => v.Field.Field.Name).Where(name => name != "Inner").Distinct()];
        }
        check.Equal("Unsigned", string.Join(" ", Used(0, 0, address: false)), "读出来当无符号数用：读无符号的那个字段");
        check.Equal("Unsigned", string.Join(" ", Used(8, 8, address: true)), "在无符号数上调用方法：传无符号的那个字段的地址");
        check.True(!Used(8, 0, address: false).Contains("Unsigned") && !Used(0, 8, address: true).Contains("Unsigned"), "反例：无符号的字段在别的位置，仍用这一处的");
        // 只读开头的几个字节再放宽着用：同一处还有更宽的字段，多出来的字节里是别的内容，不能拿它当放宽之后的值。
        foreach (var (type, bits, signed) in new[] { ("System.Byte", 8, false), ("System.SByte", 8, true), ("System.Int16", 16, true), ("System.UInt16", 16, false), ("System.Boolean", 8, false), ("System.Int32", 32, true), ("System.UInt32", 32, false) })
        {
            var f = new FoldedCallChecks.Fixture();
            string[] wider = [.. new[] { "System.Int16", "System.UInt16", "System.Int32", "System.UInt32", "System.Int64", "System.UInt64" }.Where(n => n != type && f.Types.Bits(f.Types.Corlib(n)!) > bits)];
            var union = f.AddType("Tests.dll", "Split", TypeAttributes.Public | TypeAttributes.ExplicitLayout, valueType: true);
            union.Size = 8;
            union.Fields = [.. wider.Prepend(type).Select((n, i) => new FieldDef { Index = i, Owner = union, Name = i == 0 ? "Low" : n, Type = f.Types.Corlib(n)!, Attributes = FieldAttributes.Public, Offset = 0 })];
            var low = new Load(new Use(new(Storage.Gpr(0), 0), 64), bits);
            Expr Wide(int width) => width == bits ? low : new Ir.Convert(signed ? ConvKind.SignExtend : ConvKind.ZeroExtend, low, width);
            Use Other(int width) => new(new(Storage.Gpr(1), 0), width);
            (string Name, Expr Value)[] uses = [("返回", Wide(64)), ("相加", new Binary(BinOp.Add, Wide(64), Expr.C(1, 64), 64)), ("相乘", new Binary(BinOp.Mul, Wide(64), Other(64), 64)), ("移位", new Binary(BinOp.Shl, Wide(64), Expr.C(4, 64), 64)),
                ("本宽比较", new Ir.Convert(ConvKind.ZeroExtend, new Compare(signed ? Cond.Slt : Cond.Ult, low, Expr.C(5, bits)), 64)), ("与参数比较", new Ir.Convert(ConvKind.ZeroExtend, new Compare(Cond.Eq, low, Other(bits)), 64)),
                ("放宽比较", new Ir.Convert(ConvKind.ZeroExtend, new Compare(Cond.Eq, Wide(64), Other(64)), 64)), ("本宽相加", new Ir.Convert(ConvKind.ZeroExtend, new Binary(BinOp.Add, low, Expr.C(1, bits), bits), 64)),
                ("选择", new Select(new Compare(Cond.Eq, Other(64), Expr.C(0, 64)), Wide(64), Other(64), 64)), ("取高位", new Ir.Convert(ConvKind.ZeroExtend, new Binary(BinOp.LShr, low, Expr.C(3, bits), bits), 64)), ("与掩码", new Binary(BinOp.And, Wide(64), Other(64), 64))];
            foreach (var (name, use) in uses)
            {
                var caller = f.AddMethod(f.AddType("Tests.dll", $"Host{name}", TypeAttributes.Public), "Caller", MethodAttributes.Public | MethodAttributes.Static, f.Int64, 0x06000a48, f.Param("value", new ByRefRef(new DefinitionRef(union, []))), f.Param("other", f.Int64));
                var (blocks, holes) = LocationChecks.Lowered(f, caller, [new Block(0) { End = 0x100, Statements = [new Return(0xf0) { Pieces = [new(0, use)] }] }]);
                var fields = blocks.SelectMany(b => b.Statements).SelectMany(ManagedValues.Of).SelectMany(ManagedValues.Walk).OfType<FieldValue>().Select(v => v.Field.Field.Name).Distinct().ToArray();
                check.True(holes > 0 || fields is ["Low"], $"反例：读 {type} 放宽着用（{name}），读的还是那个窄字段：{string.Join(' ', fields)}");
            }
        }
    }

    /// <summary>内联折回写出来的语句：值与放它的地方是不同的值类型、或引用与非引用时不采用；没有改动的语句不查。</summary>
    private static void Misfits(Assertions check)
    {
        var fixture = RuleCheckModel.Build(false);
        var types = fixture.Types;
        LocalValue Local(int n, TypeRef type) => new(new Variable(Storage.Temp(950 + n), 1), type, 64);
        ManagedBody Body(params ManagedStatement[] statements) => new(new(fixture.Callers["Store"], [], []), [new(0, statements)]);
        string? Placed(TypeRef value, TypeRef place) => InlineProof.Misfit(Body(new ManagedAssignment(0, Local(0, place), Local(1, value))), Body(), types);
        check.True(Placed(fixture.Target, fixture.HolderStruct) is not null && Placed(fixture.HolderClass, fixture.HolderStruct) is not null && Placed(types.Int64, fixture.HolderClass) is not null, "不同的结构体之间、引用与值之间放不进去");
        check.True(Placed(fixture.Target, fixture.Target) is null && Placed(fixture.HolderClass, types.Object) is null && Placed(types.Int64, types.Int32) is null, "同一个结构体、引用之间、数值之间不归这里管");
        check.True(Placed(new ByRefRef(fixture.Target), new ByRefRef(fixture.HolderStruct)) is not null && Placed(new ByRefRef(fixture.Target), new ByRefRef(fixture.Target)) is null, "引用所指的结构体同样比较");
        check.True(InlineProof.Misfit(Body(new ManagedAssignment(0, Local(0, fixture.HolderStruct), new TypeHandleValue(fixture.HolderClass, types.Int64, 64))), Body(), types) is null, "类型句柄按机器上的整数记类型，不查");
        var kept = new ManagedAssignment(0, Local(0, fixture.HolderStruct), Local(1, fixture.Target));
        check.True(InlineProof.Misfit(Body(kept), Body(kept), types) is null, "原来就有的语句不是替换写出来的，不查");
    }

    /// <summary>受保护区域的块排在一起，用到结果的块可能排在定义它的块之前：给结果一个局部，定义写进去；定义写不出来时仍是洞。</summary>
    private static void LaterResults(Assertions check)
    {
        (int Holes, bool Assigned) Ordered(bool known)
        {
            var f = new FoldedCallChecks.Fixture();
            f.AddType("mscorlib.dll", "Exception", TypeAttributes.Public, ns: "System");
            var host = f.AddType("Tests.dll", "Host", TypeAttributes.Public);
            var make = f.AddMethod(host, "Make", MethodAttributes.Public | MethodAttributes.Static, f.Int32, 0x06000a50);
            var take = f.AddMethod(host, "Take", MethodAttributes.Public | MethodAttributes.Static, f.Void, 0x06000a51, f.Param("x", f.Int32));
            var caller = f.AddMethod(host, "Caller", MethodAttributes.Public | MethodAttributes.Static, f.Void, 0x06000a52);
            Variable T(int id) => new(Storage.Temp(700 + id), 1);
            Call Invoke(ulong at, MethodDef? method, Expr[] arguments, params Variable[] results) => new(at, CallKind.Direct, Expr.C(0x5000, 64)) { Resolved = method is null ? null : new(method, [], []), Sources = [.. arguments.Select((_, i) => Storage.Gpr(i))], Arguments = arguments, Results = [.. results.Select(_ => Storage.Gpr(0))], Defines = results };
            Block[] blocks = [.. Enumerable.Range(0, 5).Select(i => new Block((ulong)i * 0x20) { End = (ulong)i * 0x20 + 0x20 })];
            blocks[0].Statements.AddRange([Invoke(0, take, [Expr.C(1, 32), Expr.C(0, 64)]), new Jump(8, 0x20)]);
            blocks[1].Statements.AddRange([Invoke(0x20, known ? make : null, [Expr.C(0, 64)], T(1)), new Jump(0x28, 0x40)]);
            blocks[2].Statements.AddRange([Invoke(0x40, take, [new Use(T(1), 32), Expr.C(0, 64)]), new Jump(0x48, 0x60)]);
            blocks[3].Statements.Add(new Return(0x60));
            blocks[4].IsLandingPad = true;
            blocks[4].Statements.AddRange([new Define(0x80, T(2), new Intrinsic("eh_exception", [], 64)), new Call(0x84, CallKind.Direct, Expr.C(0, 64)) { Op = new(OpKind.BeginCatch, null), Arguments = [new Use(T(2), 64)], Results = [Storage.Gpr(0)], Defines = [T(3)] }, new Jump(0x88, 0x60)]);
            foreach (var (from, to) in new[] { (0, 1), (1, 2), (2, 3), (4, 3) }) MachineFunction.AddEdge(blocks[from], blocks[to]);
            foreach (var i in new[] { 0, 2 }) MachineFunction.AttachHandler(blocks[i], blocks[4]);
            var (written, holes) = LocationChecks.Lowered(f, caller, blocks);
            return (holes, written.SelectMany(b => b.Statements).OfType<ManagedCall>().Any(c => c.Invocation.Method.Method == make && c.Result is not null));
        }
        check.True(Ordered(known: true) is (0, true), "定义排在使用之后：先给局部，再写进去");
        check.True(Ordered(known: false).Holes > 0, "反例：定义本身是洞，不当作已经写好");
    }

    /// <summary>声明成 object 的对象上调用接口的方法：先转成接口。声明的类型已经实现接口、或调用的不是接口的方法时不转。</summary>
    private static void InterfaceReceivers(Assertions check)
    {
        var f = new FoldedCallChecks.Fixture();
        const MethodAttributes Virtual = MethodAttributes.Public | MethodAttributes.Virtual;
        var closing = f.AddType("Tests.dll", "IClosing", TypeAttributes.Public | TypeAttributes.Interface | TypeAttributes.Abstract);
        var window = f.AddType("Tests.dll", "Window", TypeAttributes.Public);
        var (close, touch) = (f.AddMethod(closing, "Close", Virtual | MethodAttributes.Abstract, f.Void, 0x06000a60), f.AddMethod(window, "Touch", Virtual, f.Void, 0x06000a61));
        var caller = f.AddMethod(window, "Run", MethodAttributes.Public | MethodAttributes.Static, f.Void, 0x06000a62);
        int Casts(MethodDef called, TypeRef declared)
        {
            var body = new ManagedBody(new(caller, [], []), [new(0, [new ManagedCall(0, new ManagedInvocation(new(called, [], []), new LocalValue(new(Storage.Temp(910), 1), declared, 64), [], true), null), new ManagedReturn(4, null)])]);
            return new BodyEmitter(new Skeleton(f.Model, f.Types), f.Types).BuildInstance(body).Instructions.Count(i => i.OpCode.Code == Code.Castclass);
        }
        check.Equal(1, Casts(close, f.Object), "object 上调用接口的方法：转成接口");
        // 核心库里有不检查的写法时用它：机器码里没有检查。
        var parameter = new GenericParameterDef { Name = "T", Position = 0, Attributes = 0 };
        var open = f.AddMethod(f.AddType("mscorlib.dll", "Unsafe", TypeAttributes.Public, ns: "System.Runtime.CompilerServices"), "As", MethodAttributes.Public | MethodAttributes.Static, new GenericParameterRef("T", true, 0) { Parameter = parameter }, 0x06000a63, f.Param("o", f.Object));
        open.GenericParameters = [parameter];
        check.Equal(0, Casts(close, f.Object), "有不检查的写法：不写成检查的转换");
        check.True(Casts(close, new DefinitionRef(closing, [])) == 0 && Casts(touch, new DefinitionRef(window, [])) == 0, "反例：声明的类型就是接口、调用类自己的方法，不转");
    }

    /// <summary>编译器用掩码代替分支取舍一个对象：写成选择才说得出是哪个对象。</summary>
    private static void MaskedObjects(Assertions check)
    {
        var syms = new SymTable();
        var (subject, flags) = (syms.Arg(0, 64), syms.Arg(1, 64));
        Sym Spread(int bit) => syms.Convert(ConvKind.SignExtend, syms.Slice(flags, bit, 1), 64);
        foreach (var masked in new[] { syms.Binary(BinOp.And, subject, Spread(3), 64), syms.Binary(BinOp.And, Spread(3), subject, 64) })
            check.True(masked is OpSym { Op.Kind: OperatorKind.Select, Args: [var bit, var kept, ConstSym { Value: 0 }] } && ReferenceEquals(kept, subject) && ReferenceEquals(bit, syms.Slice(flags, 3, 1)), "与一位的符号扩展：那一位成立时是原来的对象，否则为空");
        check.True(syms.Binary(BinOp.And, subject, syms.Convert(ConvKind.SignExtend, syms.Slice(flags, 3, 2), 64), 64) is not OpSym { Op.Kind: OperatorKind.Select }, "反例：扩展的不止一位，两位不同时只取一部分");
        var negated = syms.Binary(BinOp.Sub, syms.Const(0, 64), subject, 64);
        foreach (var (condition, equal) in new[] { (Cond.Ugt, false), (Cond.Ne, false), (Cond.Ule, true), (Cond.Eq, true) })
            check.True(ReferenceEquals(syms.Compare(condition, negated, syms.Const(0, 64)), syms.Compare(equal ? Cond.Eq : Cond.Ne, subject, syms.Const(0, 64))), $"相反数与零比较（{condition}）就是判空");
        check.True(!ReferenceEquals(syms.Compare(Cond.Sgt, negated, syms.Const(0, 64)), syms.Compare(Cond.Ne, subject, syms.Const(0, 64))), "反例：有符号的大于零看的是正负");
        Masks(check);
    }

    /// <summary>掩码写成选择、相反数写成判空，逐位宽、逐条件随机求值，与按定义算出来的比。</summary>
    private static void Masks(Assertions check)
    {
        var random = new Random(20);
        ulong[] edges = [0, 1, 2, 3, 0x7f, 0x80, 0xff, 0x7fff, 0x8000, 0xffff, 0x7fffffff, 0x80000000, 0xffffffff, 1UL << 32, long.MaxValue, 1UL << 63, ulong.MaxValue];
        ulong Pick() => random.Next(3) == 0 ? edges[random.Next(edges.Length)] : (ulong)random.NextInt64(long.MinValue, long.MaxValue) >> random.Next(64);
        static ulong Extended(ulong value, int bits) => (value >> (bits - 1) & 1) != 0 ? value | ~Expr.Mask(bits) : value & Expr.Mask(bits);
        var wrong = new SortedSet<string>();
        foreach (var width in new[] { 8, 16, 32, 64 })
        {
            var syms = new SymTable();
            var (x, y) = (syms.Arg(0, width), syms.Arg(1, 64));
            Sym[] fields = [.. from bits in new[] { 1, 2, 7 } from low in new[] { 0, 3, 31, 57 } select syms.Slice(y, low, bits)];
            var cases = new List<(string Name, Sym Built, Func<ulong, ulong, ulong> Expected)>();
            foreach (var (field, i) in fields.Select((f, i) => (f, i)))
            {
                var (bits, low) = (field.Width, new[] { 0, 3, 31, 57 }[i % 4]);
                ulong Spread(ulong b) => Extended(b >> low & Expr.Mask(bits), bits) & Expr.Mask(width);
                var spread = syms.Convert(ConvKind.SignExtend, field, width);
                foreach (var op in new[] { BinOp.And, BinOp.Or, BinOp.Xor })
                {
                    ulong Apply(ulong a, ulong b) => op switch { BinOp.And => a & b, BinOp.Or => a | b, _ => a ^ b };
                    cases.Add(($"x {op} 扩展({bits}@{low})", syms.Binary(op, x, spread, width), (a, b) => Apply(a, Spread(b))));
                    cases.Add(($"扩展({bits}@{low}) {op} x", syms.Binary(op, spread, x, width), (a, b) => Apply(a, Spread(b))));
                    cases.Add(($"扩展 {op} 扩展({bits}@{low})", syms.Binary(op, spread, syms.Convert(ConvKind.SignExtend, syms.Slice(y, 9, 1), width), width), (a, b) => Apply(Extended(b >> 9 & 1, 1) & Expr.Mask(width), Spread(b))));
                }
                // 同样的内容经零扩展得来的不是每一位都相同。
                cases.Add(($"x And 零扩展({bits}@{low})", syms.Binary(BinOp.And, x, syms.ZeroExtend(field, width), width), (a, b) => a & (b >> low & Expr.Mask(bits)) & Expr.Mask(width)));
            }
            // 算术右移到只剩符号位，与一位的符号扩展是同一件事。
            var sign = syms.Binary(BinOp.AShr, x, syms.Const((ulong)width - 1, width), width);
            cases.Add(("x And 符号", syms.Binary(BinOp.And, x, sign, width), (a, _) => (a >> (width - 1) & 1) != 0 ? a : 0));
            var negated = syms.Binary(BinOp.Sub, syms.Const(0, width), x, width);
            foreach (var condition in new[] { Cond.Eq, Cond.Ne, Cond.Slt, Cond.Sle, Cond.Sgt, Cond.Sge, Cond.Ult, Cond.Ule, Cond.Ugt, Cond.Uge })
                foreach (var constant in new ulong[] { 0, 1 })
                {
                    cases.Add(($"0-x {condition} {constant}", syms.Compare(condition, negated, syms.Const(constant, width)), (a, _) => ContractChecks.Holds(condition, (0 - a) & Expr.Mask(width), constant, width) ? 1UL : 0));
                    cases.Add(($"{constant} {condition} 0-x", syms.Compare(condition, syms.Const(constant, width), negated), (a, _) => ContractChecks.Holds(condition, constant, (0 - a) & Expr.Mask(width), width) ? 1UL : 0));
                }
            for (var round = 0; round < 400; round++)
            {
                var (a, b) = (Pick() & Expr.Mask(width), Pick());
                foreach (var (name, built, expected) in cases)
                    if (ContractChecks.Evaluate(built, s => ReferenceEquals(s, x) ? a : ReferenceEquals(s, y) ? b : null) != expected(a, b)) wrong.Add($"{width} 位 {name}");
            }
        }
        check.True(wrong.Count == 0, $"掩码与相反数的改写逐点相同：{string.Join("；", wrong.Take(8))}");
    }

    /// <summary>入口处的代码读了哪些栈实参：地址有没有化简都算，转交给下一个函数的也算；取了地址另作他用时，从那里往上都算。</summary>
    private static void StackInputs(Assertions check)
    {
        const long first = 0x28;
        (long, long)[] Read(params Stmt[] statements) => [.. Cpp2CS.Machine.Lifting.NativeInputs.StackReads(Graph((0, [.. statements, new Return(0x8)])), first)];
        Expr Plain(long offset) => new FrameAddress(offset);
        Expr Sum(long offset, long by) => new Binary(BinOp.Add, new FrameAddress(offset), Expr.C((ulong)by, 64), 64);
        Stmt Given(Expr value) => new Call(0, CallKind.Tail, Expr.C(0x5000, 64)) { Arguments = [value], Sources = [Storage.Slot(0x20)] };
        check.True(Read(Given(new Load(Plain(0x28), 32))) is [(0x28, 0x2c)] && Read(Given(new Load(Sum(0, 0x28), 32))) is [(0x28, 0x2c)] && Read(Given(new Load(Sum(0x30, -8), 64))) is [(0x28, 0x30)], "转交出去的栈实参算读过，地址是不是已经化简没有关系");
        check.True(Read(Given(Sum(0, 0x30))) is [(0x30, long.MaxValue)], "栈实参的地址交了出去：从那里往上都算");
        check.True(Read(Given(new Load(Plain(-0x20), 64)), new Store(4, Plain(0x28), Expr.C(0, 64)), new Define(4, new(Storage.Temp(1), 1), new Load(Sum(0, 8), 64))).Length == 0, "反例：自己的局部、归位区和往槽里写都不是读实参");
    }

    /// <summary>类型检查的实参直接就是读对象的类，中间没有放进变量：检查通过之后，用到这个对象的地方同样换成转换的结果。</summary>
    private static void CheckedDirectly(Assertions check)
    {
        bool Refined(Variable tested)
        {
            var (flag, used) = (new Variable(Storage.Gpr(2), 1), new Variable(Storage.Gpr(3), 1));
            var type = new DefinitionRef(new TypeDef { Index = 931, Assembly = "Tests.dll", Namespace = "Tests", Name = "Checked", Token = 0, Attributes = TypeAttributes.Public, IsValueType = false, IsEnum = false }, []);
            var function = Graph((0, [new Call(0, CallKind.Direct, Expr.C(0, 64)) { Op = new(OpKind.TypeCheck, type), Arguments = [new Load(new Use(tested, 64), 64)], Results = [Storage.Gpr(2)], Defines = [flag] },
                    new Call(4, CallKind.Direct, Expr.C(0, 64)) { Op = new(OpKind.ThrowIf, "System.InvalidCastException"), Arguments = [new Compare(Cond.Eq, new Use(flag, 64), Expr.C(0, 64))] }, new Jump(8, 0x10)]),
                (0x10, [new Define(0x10, used, new Binary(BinOp.Add, new Use(Object, 64), Expr.C(0x18, 64), 64)), new Return(0x14) { Value = new Use(used, 64) }]));
            var (definitions, next) = (function.Blocks.SelectMany(b => b.Statements).OfType<Define>().ToDictionary(d => d.Target, d => d.Value), 100);
            SuccessfulTypeCheckValuesPass.Run(function, use => definitions.GetValueOrDefault(use.Variable), () => new(Storage.Gpr(20 + next++), 1));
            var cast = function.Blocks.SelectMany(b => b.Statements).OfType<Call>().SingleOrDefault(c => c.Op?.Kind == OpKind.IsInst);
            return cast is { Defines: [{ } result] } && function.Blocks.SelectMany(b => b.Statements).OfType<Define>().Any(d => d.Target == used && d.Value is Binary { Left: Use { Variable: var root } } && root == result);
        }
        check.True(Refined(Object), "检查的就是这个对象：之后按检查过的类型用");
        check.True(!Refined(Other), "反例：检查的是另一个对象");
    }

    /// <summary>字符串或数组里面的位置：和空比较时按指针比；作指针实参时就是那个位置，被调方不读也不换成空指针。整数加偏移不是。</summary>
    private static void InteriorPointers(Assertions check)
    {
        (TypeRef? Compared, ArgumentSupply Supplied) Of(Func<FoldedCallChecks.Fixture, TypeRef> parameter)
        {
            const ulong entry = 0x5f00;
            var f = new FoldedCallChecks.Fixture();
            var pointer = new PointerRef(f.Types.Char);
            var host = f.AddType("Tests.dll", "Host", TypeAttributes.Public);
            var take = f.AddMethod(host, "Take", MethodAttributes.Public | MethodAttributes.Static, f.Void, 0x06000a70, f.Param("start", pointer));
            var method = new MethodRef(f.AddMethod(host, "Scan", MethodAttributes.Public | MethodAttributes.Static, f.Void, 0x06000a71, f.Param("text", parameter(f))), [], []);
            var facts = f.BuildFacts(new Dictionary<ulong, MethodRef[]> { [entry] = [new(take, [], [])] });
            var call = new Call(4, CallKind.Direct, Expr.C(entry, 64)) { Sources = [Storage.Gpr(0)], Arguments = [new Binary(BinOp.Add, new Use(new Variable(Storage.Gpr(0), 0), 64), Expr.C((ulong)facts.RuntimeLayout.StringChars, 64), 64)] };
            var function = Graph((0, [call, new Return(8)]));
            var environment = new MethodEnvironment(method, facts.Abi.Machine(method, out _)!, new CallShapes(facts, facts.Abi, (_, _) => true));
            var values = ValueModel.Build(function, environment);
            var oracle = new TypeOracle(f.Types, facts, method, environment.Shape, values);
            var place = values.Operands(call)[1];
            var shape = environment.Shape(call);
            return (oracle.OperationTypes((OpSym)values.Syms.Compare(Cond.Ne, place, values.Syms.Const(0, 64)), null).Inputs[0], oracle.Supply(shape, shape.Signature!.Arguments[0], pointer, place));
        }
        check.True(Of(f => f.Types.String) is (PointerRef { Element: var element }, ArgumentSupply.Content) && ManagedTypes.PrimitiveName(element) == "Char", "字符串的第一个字符：按 char* 比较，照样传给被调方");
        check.True(Of(f => f.Int64) is (not PointerRef, ArgumentSupply.Default), "反例：整数加偏移说不出指着什么");
    }

    /// <summary>ref int 传给要 ref uint 的形参：两种引用不能互相代替，换元素类型要写出来。</summary>
    private static void ReinterpretedReferences(Assertions check)
    {
        var fixture = RuleCheckModel.Build(true);
        var types = fixture.Types;
        var (caller, callee) = (fixture.Callers["Store"], fixture.Callers["CallRead"]);
        bool Converted(TypeRef held, TypeRef wanted)
        {
            caller.Parameters = [new("place", new ByRefRef(held), 0, null, false)];
            callee.Parameters = [new("place", new ByRefRef(wanted), 0, null, false)];
            var call = new ManagedCall(0, new(new(callee, [], []), null, [new ArgumentValue(0, new ByRefRef(held), 64)], false), null);
            return new BodyEmitter(new Skeleton(fixture.Model, types), types).BuildInstance(new(new(caller, [], []), [new(0, [call, new ManagedReturn(4, null)])])).Instructions.Any(i => (i.Operand as Mono.Cecil.MethodReference)?.Name == "As");
        }
        check.True(Converted(types.Int32, types.Corlib("System.UInt32")!), "同宽、有无符号不同：换成要的那种引用");
        check.True(!Converted(types.Int32, types.Int32), "反例：类型本来就相同，不换");
    }

    /// <summary>存着引用的库结构体交给要指针的形参：取出里面的引用再转成指针，不把结构体本身当指针。</summary>
    private static void HeldReferences(Assertions check)
    {
        var f = new FoldedCallChecks.Fixture();
        var reference = f.AddType("mscorlib.dll", "ByReference`1", TypeAttributes.Public, valueType: true, ns: "System");
        reference.GenericParameters = [new() { Name = "T", Position = 0, Attributes = 0 }];
        reference.Size = 8;
        reference.Fields = [new() { Index = 0, Owner = reference, Name = "_value", Type = f.Types.Corlib("System.IntPtr")!, Attributes = FieldAttributes.Private, Offset = 0 }];
        f.AddMethod(reference, "get_Value", MethodAttributes.Public, new ByRefRef(new GenericParameterRef("T", false, 0) { Parameter = reference.GenericParameters[0] }), 0x06000a80);
        var host = f.AddType("Tests.dll", "Host", TypeAttributes.Public);
        var take = f.AddMethod(host, "Take", MethodAttributes.Public | MethodAttributes.Static, f.Void, 0x06000a81, f.Param("start", new PointerRef(f.Types.Char)));
        var caller = f.AddMethod(host, "Pass", MethodAttributes.Public | MethodAttributes.Static, f.Void, 0x06000a82, f.Param("held", new DefinitionRef(reference, [f.Types.Char])));
        var (statements, holes) = LocationChecks.Lowered(f, caller, new Call(0x10, CallKind.Direct, Expr.C(0x5000, 64)) { Resolved = new(take, [], []), Sources = [Storage.Gpr(0), Storage.Gpr(1)], Arguments = [new Use(new(Storage.Gpr(0), 0), 64), Expr.C(0, 64)] });
        check.True(holes == 0 && statements.OfType<ManagedCall>().Single().Invocation.Arguments is [FieldValue { Type: ByRefRef, Accessor.Method.Method.Name: "get_Value" }], "经它的 Value 取出引用");
    }
}
