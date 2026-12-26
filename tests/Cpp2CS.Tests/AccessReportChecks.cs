using Cpp2CS.Pipeline;

namespace Cpp2CS.Tests;

/// <summary>没折回的访问的归类：成员的取法、说法的代号与“仅此”的口径。</summary>
internal static class AccessReportChecks
{
    public static void Run(Assertions check)
    {
        const string failed = "，也不在可证明的内联方法体中；内联证明：";
        foreach (var (reason, member, cause) in new[]
        {
            ($"内存 字段 Core.Image.m_Type 对调用方不可访问，没有可证明的访问器（没有签名匹配的方法）{failed}Image.set_type：调用 SetStruct 对应 Return；Image.Fill：实参 0 没有确定", "Core.Image.m_Type", "P-EVT"),
            ($"内存 静态字段 Core.Pool.<>c.<>9__2_0 对调用方不可访问{failed}Pool.Get：模板的抛出 A对应调用方的调用 B", "Core.Pool.<>c.<>9__2_0", "P-THR"),
            ($"内存 调用 Core.Turn.Radians 对调用方不可访问{failed}Turn.Euler：出口语句中的 t 不能写成调用后的值", "Core.Turn.Radians", "P-LIVE"),
            ($"内存 调用 Core.Turn.Radians 对调用方不可访问{failed}没有可作模板的方法", "Core.Turn.Radians", "P-NONE"),
            ("内存 调用 Core.Turn.Radians 对调用方不可访问，也不在可证明的内联方法体中", "Core.Turn.Radians", "P-?"),
            ($"内存 构造 Core.Node..ctor 对调用方不可访问{failed}Node.Create：复核不成立：写入不同（a 与 b）", "Core.Node..ctor", "P-VAL"),
            ($"内存 字段 Core.Data.m_value 不可直接写入，结构体值按叶子组成{failed}没有可作模板的方法", "Core.Data.m_value", "P-NONE"),
            ("内存 写入经过不可访问的值类型字段 Core.Data.<Hit>k__BackingField", "Core.Data.<Hit>k__BackingField", "P-LEAF"),
            ("构造 Core.List<Core.Item<int>> 的构造函数整个内联了：.ctor(1)：调用方：未恢复的值：内存 读取位置", "Core.List..ctor", "P-HOLE"),
            ("构造 Core.Leaf 的构造函数被内联为 Core.Root：.ctor(0)：没有出口：模板写入 x 在调用方没有出现", "Core.Leaf..ctor", "P-WR"),
        })
        {
            check.Equal<(string, string)?>((member, cause), AccessReport.Of(reason), $"归类 {reason[..Math.Min(40, reason.Length)]}");
            check.True(AccessReport.Causes.ContainsKey(cause), $"代号有说明 {cause}");
        }
        foreach (var other in new[] { "内存 读取位置 &frame-70", "构造 对象在构造函数调用前被使用", "调用 目标或签名未知", "exit+copies" })
            check.True(AccessReport.Of(other) is null, $"反例：说的不是访问，{other}");

        // 两个方法同址，字节只算一次；碰到两个成员的方法两行都算，但不算“仅此”。
        AccessFailure Row(ulong entry, string name, string member, string cause, bool only) => new(entry, name, "illegal", member, cause, only, "");
        var text = AccessReport.Summarize(
        [
            Row(0x10, "A", "Core.X", "P-EVT", true), Row(0x10, "B", "Core.X", "P-EVT", true),
            Row(0x20, "C", "Core.X", "P-THR", false), Row(0x20, "C", "Core.Y", "P-THR", false),
        ], new Dictionary<ulong, long> { [0x10] = 100, [0x20] = 30 });
        var lines = text.Split('\n').Select(l => string.Join(' ', l.Split(' ', StringSplitOptions.RemoveEmptyEntries)).TrimEnd('\r')).ToArray();
        check.True(lines.Contains("2 130 1 100 合计"), "合计按入口去重");
        check.True(lines.Contains("2 130 1 100 Core.X P-EVT×2 P-THR×1"), "成员一行里列出各说法的次数");
        check.True(lines.Contains("1 30 0 0 Core.Y P-THR×1"), "反例：还有别的成员没折回，不算仅此");
    }
}
