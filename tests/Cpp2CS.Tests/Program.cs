namespace Cpp2CS.Tests;

/// <summary>测试入口：模型、布局表与合同检查。</summary>
internal static class Program
{
    private static int Main(string[] args)
    {
        Console.OutputEncoding = System.Text.Encoding.UTF8;
        return args switch
        {
            ["check-models", var binary, var metadata, var cache] => ArchitectureChecks.Run(binary, metadata, cache),
            ["check-layouts"] => LayoutTableChecks.Run(),
            ["check-contracts"] => ContractChecks.Run(),
            ["check-dependencies"] => DependencyChecks.Run(),
            ["check-promotion", var first, var count] => Promotion(int.Parse(first), int.Parse(count)),
            _ => Usage(),
        };
    }

    /// <summary>随机程序比检查里的多跑一些：从第几个种子起，跑多少个。</summary>
    private static int Promotion(int first, int count)
    {
        var check = new Assertions();
        PromotionEquivalence.Run(check, first, count);
        return check.Finish("内存提升前后");
    }

    private static int Usage()
    {
        Console.Error.WriteLine("用法: Cpp2CS.Tests check-models <libil2cpp.so> <global-metadata.dat> <事实缓存>");
        Console.Error.WriteLine("      Cpp2CS.Tests check-layouts");
        Console.Error.WriteLine("      Cpp2CS.Tests check-contracts");
        Console.Error.WriteLine("      Cpp2CS.Tests check-dependencies");
        Console.Error.WriteLine("      Cpp2CS.Tests check-promotion <第一个种子> <个数>");
        return 2;
    }
}

internal sealed class Assertions
{
    private int failures;
    private int passes;

    public void True(bool condition, string message)
    {
        if (condition) { passes++; return; }
        failures++;
        Console.WriteLine($"✗ {message}");
    }

    public void Equal<T>(T expected, T actual, string message) =>
        True(EqualityComparer<T>.Default.Equals(expected, actual), $"{message}：期望 {expected}，实际 {actual}");

    public int Finish(string name)
    {
        Console.WriteLine(failures == 0 ? $"✓ {name}：{passes} 项通过" : $"✗ {name}：{failures} 项失败，{passes} 项通过");
        return failures == 0 ? 0 : 1;
    }
}
