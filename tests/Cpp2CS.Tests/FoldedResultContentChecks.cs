using System.Reflection;
using Cpp2CS.Contracts;
using Cpp2CS.Ir;
using Cpp2CS.Machine.Flow;
using Cpp2CS.Model;
using Cpp2CS.Recovery.Calls;
using Cpp2CS.Recovery.Memory;

namespace Cpp2CS.Tests;

/// <summary>
/// 同址折叠的几个方法各返回一种单字段结构体，机器码相同。返回值只作为单元的内容按引用传给别的方法时，那个方法所指的类型就是它的用途，
/// 与直接按值传入、或存进那个类型的位置得到同样的结论。
/// </summary>
internal static class FoldedResultContentChecks
{
    public static void Run(Assertions check)
    {
        const ulong entry = 0x5000, others = 0x5100;
        const MethodAttributes shared = MethodAttributes.Public | MethodAttributes.Static, instance = MethodAttributes.Public;
        var f = new FoldedCallChecks.Fixture();
        uint token = 0x06000200;
        (TypeRef Type, MethodDef Getter, MethodDef Apply) Module(string name)
        {
            var owner = f.AddType("Types.dll", name, TypeAttributes.Public | TypeAttributes.SequentialLayout, valueType: true);
            owner.Size = 8;
            owner.Fields = [new FieldDef { Index = 0, Owner = owner, Name = "system", Type = f.Object, Attributes = FieldAttributes.Assembly, Offset = 0 }];
            var type = new DefinitionRef(owner, []);
            return (type, f.AddMethod(host ??= f.AddType("Types.dll", "Host", TypeAttributes.Public), "get_" + name, shared, type, token++, f.Param("system", f.Object)),
                f.AddMethod(owner, "Apply", instance, f.Void, token++));
        }
        var (first, second) = (Module("First"), Module("Second"));
        var replace = f.AddMethod(host!, "Replace", shared, f.Void, token++, f.Param("item", new ByRefRef(second.Type)));
        var caller = f.AddMethod(host!, "Caller", shared, f.Void, token++, f.Param("system", f.Object));
        var cell = new Cell(0, LocalSpace.Frame, -8, 8, null);
        var (value, after) = (new Variable(Storage.Gpr(0), 1), new Variable(cell.Storage, 1));

        CallBinding Resolve(MethodDef receiver, int parameter, bool reads, bool named = true)
        {
            var get = new Call(0x10, CallKind.Direct, Expr.C(entry, 64))
            {
                Sources = [Storage.Gpr(0), Storage.Gpr(1)], Arguments = [new Use(new Variable(Storage.Gpr(0), 0), 64), Expr.C(0, 64)], Results = [Storage.Gpr(0)], Defines = [value],
            };
            CellAccess Access(bool write) => new(cell.Storage, parameter, 64, 0, 0, 64, write);
            var pass = new Call(0x20, CallKind.Direct, Expr.C(others, 64))
            {
                Resolved = named ? new(receiver, [], []) : null, Sources = [Storage.Gpr(0), Storage.Gpr(1), cell.Storage],
                Arguments = [new FrameAddress(-8), Expr.C(0, 64), new Use(value, 64)], Results = [cell.Storage], Defines = [after],
                Memory = reads ? [Access(false), Access(true)] : [Access(true)],
            };
            FoldedCallChecks.AnalyzeFoldedMethodRefs(f, entry, [new(first.Getter, [], []), new(second.Getter, [], [])], caller,
                [new Block(0) { End = 0x30, Statements = [get, pass, new Return(0x24)] }], get, out var binding, out _, out _, new([cell]));
            return binding;
        }
        check.True(Resolve(second.Apply, -1, reads: true).Method?.Method == second.Getter && Resolve(first.Apply, -1, reads: true).Method?.Method == first.Getter,
            "返回值作为值类型的 this 按引用传入时，按被调方所在的类型选定");
        check.True(Resolve(replace, 0, reads: true).Method?.Method == second.Getter, "作为 ref 实参的内容传入时，按所指的类型选定");
        check.True(Resolve(replace, 0, reads: false).Method is null, "反例：被调方只写入那个单元时，原来的内容没有被使用");
        check.True(Resolve(second.Apply, -1, reads: true, named: false).Method is null, "反例：不知道传给哪个方法时没有依据");

        // 结果写在单元里：经缓冲区返回，或由 out 实参带出，之后只按 ref this 使用。有人用这个单元，不说明调用要有返回寄存器。
        var large = f.AddType("Types.dll", "Large", TypeAttributes.Public | TypeAttributes.SequentialLayout, valueType: true);
        large.Size = 24;
        large.Fields = [.. Enumerable.Range(0, 3).Select(i => new FieldDef { Index = i, Owner = large, Name = $"field{i}", Type = f.Int64, Attributes = FieldAttributes.Public, Offset = i * 8 })];
        var largeType = new DefinitionRef(large, []);
        var use = f.AddMethod(large, "Use", instance, f.Void, token++);
        MethodDef[] Pair(bool output) => [.. new[] { "First", "Second" }.Select(n => output
            ? f.AddMethod(host!, "Fill" + n, shared, f.Void, token++, new ParameterDef("item", new ByRefRef(largeType), ParameterAttributes.Out, null, false))
            : f.AddMethod(host!, "Make" + n, shared, largeType, token++, f.Param("system", f.Object)))];
        CallBinding Written(bool output)
        {
            var pair = Pair(output);
            var slot = new Cell(0, LocalSpace.Frame, -24, 24, null);
            var (made, used) = (new Variable(slot.Storage, 1), new Variable(slot.Storage, 2));
            Storage buffer = output ? Storage.Gpr(0) : Storage.Gpr(8);
            var make = new Call(0x10, CallKind.Direct, Expr.C(entry, 64))
            {
                Sources = output ? [buffer, Storage.Gpr(1)] : [Storage.Gpr(0), Storage.Gpr(1), buffer],
                Arguments = output ? [new FrameAddress(-24), Expr.C(0, 64)] : [new Use(new Variable(Storage.Gpr(0), 0), 64), Expr.C(0, 64), new FrameAddress(-24)],
                Results = [slot.Storage], Defines = [made], Memory = [new(slot.Storage, output ? 0 : MachineSignature.ReturnIndex, 192, 0, 0, 192, true)],
            };
            var consume = new Call(0x20, CallKind.Direct, Expr.C(others, 64))
            {
                Resolved = new(use, [], []), Sources = [Storage.Gpr(0), Storage.Gpr(1), slot.Storage], Arguments = [new FrameAddress(-24), Expr.C(0, 64), new Use(made, 192)],
                Results = [slot.Storage], Defines = [used], Memory = [new(slot.Storage, -1, 192, 0, 0, 192, false), new(slot.Storage, -1, 192, 0, 0, 192, true)],
            };
            FoldedCallChecks.AnalyzeFoldedMethodRefs(f, entry, [.. pair.Select(m => new MethodRef(m, [], []))], caller,
                [new Block(0) { End = 0x30, Statements = [make, consume, new Return(0x24)] }], make, out var binding, out _, out _, new([slot]));
            return binding;
        }
        check.True(Written(output: false) is { SurvivingCandidates.Count: 2 }, "经缓冲区返回、结果只按 ref this 使用时，候选不因为没有返回寄存器出局");
        check.True(Written(output: true) is { SurvivingCandidates.Count: 2 }, "out 实参带出的内容只按 ref this 使用时同样");

        // 单元的内容整个存进字段：字段的类型就是返回值的用途，与经返回的指针读出来再存一样。
        var twin = f.AddType("Types.dll", "Twin", TypeAttributes.Public | TypeAttributes.SequentialLayout, valueType: true);
        twin.Size = 24;
        twin.Fields = [.. Enumerable.Range(0, 3).Select(i => new FieldDef { Index = i, Owner = twin, Name = $"field{i}", Type = f.Int64, Attributes = FieldAttributes.Public, Offset = i * 8 })];
        MethodDef Maker(TypeDef type) => f.AddMethod(host!, "Make" + type.Name, shared, new DefinitionRef(type, []), token++, f.Param("system", f.Object));
        MethodDef[] makers = [Maker(twin), Maker(large)];
        MethodDef? Kept(TypeDef kept)
        {
            var holder = f.AddType("Types.dll", "Holder" + kept.Name, TypeAttributes.Public);
            holder.Size = 24;
            holder.Fields = [new FieldDef { Index = 0, Owner = holder, Name = "value", Type = new DefinitionRef(kept, []), Attributes = FieldAttributes.Public, Offset = 0 }];
            var keeper = f.AddMethod(host!, "Keep" + kept.Name, shared, f.Void, token++, f.Param("holder", new DefinitionRef(holder, [])));
            var slot = new Cell(0, LocalSpace.Frame, -24, 24, null);
            var (made, self) = (new Variable(slot.Storage, 1), new Use(new Variable(Storage.Gpr(0), 0), 64));
            var make = new Call(0x10, CallKind.Direct, Expr.C(entry, 64))
            {
                Sources = [Storage.Gpr(0), Storage.Gpr(1), Storage.Gpr(8)], Arguments = [self, Expr.C(0, 64), new FrameAddress(-24)],
                Results = [slot.Storage], Defines = [made], Memory = [new(slot.Storage, MachineSignature.ReturnIndex, 192, 0, 0, 192, true)],
            };
            FoldedCallChecks.AnalyzeFoldedMethodRefs(f, entry, [.. makers.Select(m => new MethodRef(m, [], []))], keeper,
                [new Block(0) { End = 0x30, Statements = [make, new Store(0x20, new Binary(BinOp.Add, self, Expr.C(16, 64), 64), new Use(made, 192)), new Return(0x24)] }], make, out var binding, out _, out _, new([slot]));
            return binding.Method?.Method ?? binding.SurvivingCandidates?[0].Method;
        }
        check.True(Kept(large) == makers[1] && Kept(twin) == makers[0], "结果缓冲区里的内容整个存进字段时，按字段的类型选定");
    }

    private static TypeDef? host;
}
