using Cpp2CS.Input;

namespace Cpp2CS.Judge.Execution;

internal sealed partial class ClassConstructorProof
{
    public static int Unit(string binary, string metadata)
    {
        var facts = FactsBuilder.Build(binary, metadata, derived: null);
        var index = new WorldIndex(facts, new ManagedTypes(facts.Model, facts.Layouts));
        using var proof = new ClassConstructorProof(index);
        var checks = new Assertions();
        proof.CheckArray(checks);
        return checks.Finish("静态构造证明");
    }

    private void CheckArray(Assertions checks)
    {
        checks.True(initializeArray != null, "字段句柄重载有登记入口");
        var destination = World.HeapBase;
        var handle = World.RuntimeBase;
        initializers.Add(handle, [1, 2, 3, 4]);
        InitializeArray(destination, handle);
        checks.Equal(ProofStatus.Call, status, "拒绝非本次分配的数组");
        status = null;
        arrays.Add(destination, 5);
        InitializeArray(destination, handle);
        checks.Equal(ProofStatus.Call, status, "拒绝过短的字段数据");
        status = null;
        arrays[destination] = 3;
        InitializeArray(destination, handle + 8);
        checks.Equal(ProofStatus.Call, status, "拒绝未从槽取得的句柄");
        status = null;
        InitializeArray(destination, handle);
        Span<byte> data = stackalloc byte[4];
        cpu.Read(destination + RuntimeLayout.ArrayData, data);
        checks.True(status == null && data.SequenceEqual(new byte[] { 1, 2, 3, 0 }), "只填充数组数据区");
    }
}
