using System.Reflection;
using Cpp2CS.Ir;
using Cpp2CS.Machine.Flow;
using Cpp2CS.Managed;
using Cpp2CS.Recovery;
using Cpp2CS.Recovery.Calls;
using Cpp2CS.Recovery.Values;

namespace Cpp2CS.Tests;

/// <summary>if (state == 0) h.Speed = 0f：寄存器里的 state 已知是零，编译器直接拿它存。</summary>
internal static class BorrowedZeroChecks
{
    public static void Run(Assertions check)
    {
        var known = Stored(Cond.Eq);
        check.True(known["Speed"] is ConstantValue { Bits: 0, Type: DefinitionRef { Definition.Name: "Single" } }, "已经判定为零的整数存进浮点字段：写 0f");
        check.True(known["Next"] is ConstantValue { Bits: 0, Type: DefinitionRef { Definition.Name: "Object" } }, "已经判定为零的整数存进引用字段：写 null");
        check.True(Stored(Cond.Eq, loaded: true)["Speed"] is ConstantValue { Bits: 0 }, "判定的是先读进局部的字段（协程的状态）");
        check.True(known["Count"] is ArgumentValue { Index: 0 }, "存进整数字段的照原样写变量");
        check.True(Stored(Cond.Ne)["Speed"] is ConversionValue { Kind: ConvKind.Bitcast, Operand: ArgumentValue { Index: 0 } }, "反例：判定的是不为零");
        check.True(Stored(Cond.Eq, compared: 1)["Speed"] is ConversionValue { Kind: ConvKind.Bitcast }, "反例：判定的是等于别的数");
        check.True(Stored(Cond.Eq, both: true)["Speed"] is ConversionValue { Kind: ConvKind.Bitcast }, "反例：另一条路径也走到这里，没有判定过");
    }

    /// <summary>static void Run(int state, Holder h)：条件成立的一侧把 state 存进三个字段。both：条件不成立时也走到那里。</summary>
    private static Dictionary<string, ManagedValue> Stored(Cond cond, ulong compared = 0, bool both = false, bool loaded = false)
    {
        var f = new FoldedCallChecks.Fixture();
        var holder = f.AddType("Tests.dll", "Holder", TypeAttributes.Public);
        holder.Size = 24;
        holder.Fields = [.. new (string Name, TypeRef Type, int Offset)[] { ("Speed", f.Types.Single, 0), ("Next", f.Object, 8), ("Count", f.Int32, 16) }
            .Select((x, i) => new FieldDef { Index = i, Owner = holder, Name = x.Name, Type = x.Type, Attributes = FieldAttributes.Public, Offset = x.Offset })];
        var caller = f.AddMethod(f.AddType("Tests.dll", "Host", TypeAttributes.Public), "Run", MethodAttributes.Public | MethodAttributes.Static, f.Void, 0x06000001,
            f.Param("state", f.Int32), f.Param("h", new DefinitionRef(holder, [])));
        var state = new Use(loaded ? new Variable(Storage.Temp(1), 1) : new Variable(Storage.Gpr(0), 0), 32);
        Expr Field(ulong offset) => new Binary(BinOp.Add, new Use(new Variable(Storage.Gpr(1), 0), 64), Expr.C(0x10 + offset, 64), 64);
        var head = new Block(0) { End = 0x10, Statements = [.. loaded ? [new Define(4, state.Variable, new Load(Field(16), 32))] : Array.Empty<Stmt>(), new Branch(8, new Compare(cond, state, Expr.C(compared, 32)), 0x10, both ? 0x18ul : 0x20ul)] };
        var side = new Block(0x18) { End = 0x20, Statements = [new Store(0x18, Field(16), Expr.C(5, 32)), new Jump(0x1c, 0x10)] };
        var body = new Block(0x10) { End = 0x18, Statements = [new Store(0x10, Field(0), state), new Store(0x12, Field(8), new Ir.Convert(ConvKind.ZeroExtend, state, 64)), new Store(0x14, Field(16), state), new Return(0x16)] };
        var other = new Block(0x20) { End = 0x24, Statements = [new Return(0x20)] };
        MachineFunction.AddEdge(head, body);
        MachineFunction.AddEdge(head, both ? side : other);
        if (both) MachineFunction.AddEdge(side, body);
        var function = new MachineFunction { Entry = 0, Range = new(0, 0x24, CodeRegion.Managed, default), Blocks = both ? [head, side, body] : [head, body, other] };
        function.Renumber();
        var facts = f.BuildFacts([]);
        var method = MethodRef.Open(caller);
        var environment = new MethodEnvironment(method, facts.Abi.Machine(method, out _)!, new CallShapes(facts, facts.Abi, (_, _) => false));
        var analysis = new MethodAnalysis(method, 0, environment.Signature, function, new(), new([]), ValueModel.Build(function, environment)) { Environment = environment };
        var lowered = MethodDecompiler.Lower(analysis, f.Types, facts, _ => null, _ => null);
        return (lowered.Body ?? lowered.Partial)!.Blocks.Single(b => b.Address == 0x10).Statements.OfType<ManagedStore>().ToDictionary(s => ((FieldValue)s.Target).Field.Field.Name, s => s.Value);
    }
}
