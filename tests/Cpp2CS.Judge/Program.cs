namespace Cpp2CS.Judge;

/// <summary>执行对照入口。execute：原生机器码与写出的 CIL 在同一合成内存上的执行对照。</summary>
internal static class Program
{
    private static int Main(string[] args)
    {
        Console.OutputEncoding = System.Text.Encoding.UTF8;
        return args switch
        {
            ["execute", var binary, var metadata, var list, .. var options] => Execution.ExecutionCheck.Run(binary, metadata, list, options),
            _ => Usage(),
        };
    }

    private static int Usage()
    {
        Console.Error.WriteLine("用法: Cpp2CS.Judge execute <libil2cpp.so> <global-metadata.dat> <方法清单> [--cases N] [--time-limit 秒] [--output 结果.tsv] [--csharp 程序集 --csharp-assembly 名称 --csharp-references 目录] [--verbose]");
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
