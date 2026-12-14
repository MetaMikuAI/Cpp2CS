namespace Cpp2CS.Judge;

/// <summary>裁判入口。execute：原生与 CIL 执行对照；adversarial：J6 对抗识别器验收。</summary>
internal static class Program
{
    private static int Main(string[] args)
    {
        Console.OutputEncoding = System.Text.Encoding.UTF8;
        return args switch
        {
            ["execute", var binary, var metadata, var list, .. var options] => Execution.ExecutionCheck.Run(binary, metadata, list, options),
            ["adversarial", var binary, var metadata, .. var options] => Adversarial.AdversarialCheck.Run(binary, metadata, options),
            ["x64-diff", var binary, var metadata, .. var options] => Differential.X64DifferentialCheck.Run(binary, metadata, options),
            ["helpers-diff", var binary, var metadata, .. var options] => HelpersDiffCheck.Run(binary, metadata, options),
            ["fh4-dump", var binary, .. var options] => Execution.IndependentFh4.DumpCommand(binary, options),
            ["native-trace", var binary, var metadata, var list, .. var options] => Execution.NativeTraceCheck.Run(binary, metadata, list, options),
            _ => Usage(),
        };
    }

    private static int Usage()
    {
        Console.Error.WriteLine("用法:");
        Console.Error.WriteLine("  Cpp2CS.Judge execute <binary> <global-metadata.dat> <方法清单> [--symbols 文件] [--cases N] [--extra-cases N] [--time-limit 秒] [--output 结果.tsv] [--csharp 程序集 --csharp-assembly 名称 --csharp-references 目录] [--verbose]");
        Console.Error.WriteLine("  Cpp2CS.Judge adversarial <binary> <global-metadata.dat> [--symbols 文件] [--assemblies 名称,...] [--output 目录] [--fact-cache-file 文件] [--exec-binary 二进制] [--exec-symbols 文件] [--only id,...] [--jobs N]");
        Console.Error.WriteLine("  Cpp2CS.Judge x64-diff <binary> <global-metadata.dat> [--symbols 文件] [--assemblies 名称,... | --truth 清单.json] [--all-section] [--trials N] [--seed N]");
        Console.Error.WriteLine("  Cpp2CS.Judge helpers-diff <binary> <global-metadata.dat> [--symbols 文件] [--output 结果.tsv]");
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
