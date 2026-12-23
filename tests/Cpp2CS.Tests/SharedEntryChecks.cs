using System.Reflection;
using Cpp2CS.Facts;
using Cpp2CS.Idioms;
using Cpp2CS.Ir;
using Cpp2CS.Machine.Flow;
using Cpp2CS.Runtime;
using static Cpp2CS.Tests.IndirectCallChecks;

namespace Cpp2CS.Tests;

/// <summary>几个泛型方法共用一份机器码：类和泛型实参从各自的 MethodInfo 取，对每个方法分别成立。</summary>
internal static class SharedEntryChecks
{
    internal static void Run(Assertions check)
    {
        const ulong entry = 0x4000;
        var f = new FoldedCallChecks.Fixture();
        var token = 0x06000600u;
        (DefinitionRef Self, MethodRef Method) Declare(string name)
        {
            var parameter = new GenericParameterDef { Name = "T", Position = 0, Attributes = 0 };
            var type = f.AddType("Tests.dll", name, TypeAttributes.Public);
            type.GenericParameters = [parameter];
            return (new(type, [new GenericParameterRef("T", false, 0) { Parameter = parameter }]), new(f.AddMethod(type, "Create", MethodAttributes.Public | MethodAttributes.Static, f.Object, token++), [f.Object], []));
        }
        var (first, second, bare) = (Declare("First"), Declare("Second"), Declare("Bare"));
        var map = new StubCodeMap(f.Model.Image);
        var layout = RuntimeLayoutTable.Get(TargetAbi.Itanium);
        CodeEntry[] entries = [.. new[] { first, second, bare }.Select((m, i) => new CodeEntry(entry, EntryKind.GenericMethod, m.Method, i, null))];
        RgctxEntry[] Table(DefinitionRef type) => [new(RgctxKind.Class, type)];
        var facts = new ProgramFacts(new BaseFacts
        {
            Model = f.Model, Code = map, Scan = new StubScan(map), Machine = new StubMachine(f.Model.Image),
            Registrations = new Registrations
            {
                CodeRegistration = 0, MetadataRegistration = 0, Entries = entries, ByAddress = new Dictionary<ulong, CodeEntry[]> { [entry] = entries },
                // 第三个方法的类没有登记这个槽位。
                Rgctx = new Dictionary<(string, uint), RgctxEntry[]> { [("Tests.dll", first.Self.Definition.Token)] = Table(first.Self), [("Tests.dll", second.Self.Definition.Token)] = Table(second.Self) },
                MetadataUsageSlots = [], TypePointers = new Dictionary<ulong, int>(), InvokerOf = new Dictionary<MethodDef, int>(),
            },
            Usages = new UsageSlots { Slots = new Dictionary<ulong, UsageSlot>(), UnreferencedDecodable = new Dictionary<ulong, Usage>(), SlotAddressBeforeCall = new Dictionary<ulong, int>() },
            Helpers = HelperDirectory.Empty, Layouts = new FieldLayouts(f.Model), Abi = new ManagedAbi(new FoldedCallChecks.TestLayouts(), layout), RuntimeLayout = layout, Checks = new FactChecks(), Timings = new Dictionary<string, double>(),
        });
        // 从 MethodInfo 的类取 RGCTX 的第一项，作为结果返回。
        TypeRef? Taken(MethodRef? subject)
        {
            var info = facts.Abi.Classify(first.Method, out _)!.MethodInfo!.Register;
            static Expr At(Expr address, int offset) => new Load(new Binary(BinOp.Add, address, Expr.C((ulong)offset, 64), 64), 64);
            var value = new Load(At(At(new Use(new Variable(info, 0), 64), layout.MethodKlass), layout.ClassRgctxData), 64);
            var function = new MachineFunction { Entry = entry, Range = new(entry, entry + 0x10, CodeRegion.Managed, default), Blocks = [new Block(entry) { End = entry + 0x10, Statements = [new Return(entry + 8) { Pieces = [new(0, value)] }] }] };
            function.Renumber();
            new IdiomRewriter(facts).Run(function, subject);
            return function.EntryBlock.Statements.OfType<Return>().Single().Pieces[0].Value is Symbol { Kind: SymbolKind.Class, Value: TypeRef type } ? type : null;
        }
        check.True(first.Self.Equals(Taken(first.Method)) && second.Self.Equals(Taken(second.Method)), "同一份机器码按正在反编译的方法各取自己的类");
        check.True(first.Self.Equals(Taken(null)), "只求函数形状时取登记的第一个");
        check.True(Taken(bare.Method) is null, "反例：自己的表里没有这个槽位时取不到，不用别的方法的");
    }
}
