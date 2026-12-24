namespace Cpp2CS.Judge;

/// <summary>裁判入口：judge：原生机器码与产物目录中已发布 CIL 的执行对照；x64-diff：x64 单指令差分检查。</summary>
internal static class Program
{
    private static int Main(string[] args)
    {
        Console.OutputEncoding = System.Text.Encoding.UTF8;
        if (args is ["judge", var binary, var metadata, var product, .. var rest])
        {
            string? manifest = null;
            string[] options;
            if (rest.Length > 0 && !rest[0].StartsWith("--", StringComparison.Ordinal))
            {
                manifest = rest[0];
                options = rest[1..];
            }
            else options = rest;
            return Execution.ExecutionCheck.Run(binary, metadata, product, manifest, options);
        }
        if (args is ["x64-diff", var x64Binary, var x64Metadata, .. var diffOptions])
            return Differential.X64DifferentialCheck.Run(x64Binary, x64Metadata, diffOptions);
        if (args is ["cctor-census", var input, var meta, var prefix, .. var censusOptions] && censusOptions is [] or ["--symbols", _])
            return Execution.ClassConstructorCensus.Run(input, meta, prefix, censusOptions.LastOrDefault());
        if (args is ["sysv-abi-unit"])
            return SysVClassifier.Check();
        if (args is ["win64-abi-unit"])
            return Win64Classifier.Check();
        if (args is ["cctor-unit", var inputImage, var inputData])
            return Execution.ClassConstructorProof.Unit(inputImage, inputData);
        if (args is ["execution-unit", var image, var data])
            return Execution.ExecutionUnit.Check(image, data);
        return Usage();
    }

    private static int Usage()
    {
        Console.Error.WriteLine("用法:");
        Console.Error.WriteLine("  Cpp2CS.Judge judge <binary> <global-metadata.dat> <产物目录> [清单] [--symbols 文件] [--cases N] [--extra-cases N] [--case-steps 步数] [--method-steps 步数] [--hang-limit 秒] [--jobs N] [--instances N] [--output 结果.tsv] [--verbose]");
        Console.Error.WriteLine("  Cpp2CS.Judge x64-diff <binary> <global-metadata.dat> [--truth 文件] [--assemblies 列表] [--symbols 文件] [--output 文件] [--all-section] [--trials N] [--seed 整数]");
        Console.Error.WriteLine("  Cpp2CS.Judge cctor-census <binary> <global-metadata.dat> <输出前缀> [--symbols 文件]");
        Console.Error.WriteLine("  Cpp2CS.Judge sysv-abi-unit");
        Console.Error.WriteLine("  Cpp2CS.Judge win64-abi-unit");
        Console.Error.WriteLine("  Cpp2CS.Judge cctor-unit <binary> <global-metadata.dat>");
        Console.Error.WriteLine("  Cpp2CS.Judge execution-unit <binary> <global-metadata.dat>");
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
