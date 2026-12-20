using System.Reflection;
using System.Text.Json;
using Cpp2CS.Facts;
using Cpp2CS.Pipeline;
using Cecil = Mono.Cecil;

namespace Cpp2CS.Tests;

/// <summary>从真实入口恢复导入桩，核对发布的程序集与分级。骨架的占位库名不能作为导入证据。</summary>
internal static class PlatformInvokePublicationChecks
{
    public static void Run(Assertions check, ProgramFacts facts, string binary, string metadata)
    {
        var imports = facts.Model.Methods.Where(m => m.Address != 0 && (m.Attributes & MethodAttributes.PinvokeImpl) != 0
            && m.GenericParameters.Count == 0 && m.Owner.GenericParameters.Count == 0).ToArray();
        var direct = imports.Take(8).ToArray();
        var console = imports.Single(m => m.Name == "GetConsoleCP");
        check.Equal(8, direct.Length, "直接转发或包装的导入桩数量");
        var temp = Directory.CreateTempSubdirectory();
        try
        {
            var list = Path.Combine(temp.FullName, "methods.tsv");
            var output = Path.Combine(temp.FullName, "output");
            File.WriteAllLines(list, direct.Append(console).Select(m => $"0x{m.Address:x}\t{MethodRef.Open(m)}"));
            RecoverySession.Run(new RecoveryRequest(binary, metadata, output)
            {
                Methods = list, Options = facts.Options, NoSource = true, KeepGoing = true,
            });
            var reports = File.ReadLines(Path.Combine(output, "recovery.jsonl"))
                .Select(line => JsonSerializer.Deserialize<JsonElement>(line)).ToArray();
            var grades = File.ReadLines(Path.Combine(output, "grades.tsv")).Select(line => line.Split('\t')).ToArray();
            foreach (var method in direct.Append(console))
            {
                var name = MethodRef.Open(method).ToString();
                var address = $"0x{method.Address:x}";
                var row = reports.Single(r => r.GetProperty("address").GetString() == address && r.GetProperty("method").GetString() == name);
                var grade = grades.Single(g => g[0] == address && g[3] == name);
                using var module = Cecil.ModuleDefinition.ReadModule(Path.Combine(output, "assemblies", grade[1]));
                var published = (Cecil.MethodDefinition)module.LookupToken(Convert.ToInt32(grade[2], 16));
                var known = method == console;
                var role = known ? "runtime-declaration" : "hole";
                var level = known ? "declaration" : "hole";
                var reason = known ? "PlatformInvoke" : "运行时 P/Invoke 桩的描述符不能识别";
                check.True(row.GetProperty("status").GetString() == role && row.GetProperty("grade").GetString() == level
                    && row.GetProperty("gradeReason").GetString() == reason && grade[5] == level && grade[6] == reason,
                    $"{name} 的角色为 {role}，等级为 {level}，原因为 {reason}");
                check.True(published.Name == method.Name && published.IsPInvokeImpl && !published.HasBody
                    && published.PInvokeInfo.EntryPoint == method.Name && published.PInvokeInfo.Module.Name == (known ? "kernel32.dll" : "待验证"),
                    $"{name} 发布为无托管体的导入桩，只有带描述符的入口能替换占位库名");
                var import = row.GetProperty("platformImport");
                if (known)
                    check.True(row.GetProperty("declaration").GetString() == "PlatformInvoke" && row.GetProperty("holes").GetArrayLength() == 0
                        && import.GetProperty("Library").GetString() == "kernel32.dll" && import.GetProperty("EntryPoint").GetString() == "GetConsoleCP"
                        && published.PInvokeInfo.Attributes == (Cecil.PInvokeAttributes.CallConvWinapi | Cecil.PInvokeAttributes.CharSetUnicode | Cecil.PInvokeAttributes.NoMangle),
                        "控制台代码页查询保留库名、入口、调用约定、字符集和精确拼写");
                else
                    check.True(row.GetProperty("declaration").ValueKind == JsonValueKind.Null && import.ValueKind == JsonValueKind.Null
                        && row.GetProperty("holes").EnumerateArray().Single().GetProperty("reason").GetString() == reason,
                        $"{name} 缺少解析描述符，保留缺口");
            }
        }
        finally
        {
            temp.Delete(recursive: true);
        }
    }
}
