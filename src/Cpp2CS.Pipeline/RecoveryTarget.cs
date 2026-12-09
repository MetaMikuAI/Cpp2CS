using System.Globalization;
using Cpp2CS.Facts;
using Cpp2CS.Managed;
using Cpp2CS.Model;

namespace Cpp2CS.Pipeline;

/// <summary>恢复入口与元数据身份；共享实例只提供原生入口，输出保留开放泛型参数。</summary>
public sealed record RecoveryTarget(MethodRef Instance, ulong Entry)
{
    public bool Shared => Instance.Method.GenericParameters.Count > 0 || Instance.Method.Owner.GenericParameters.Count > 0;
    public MethodRef Method => Shared ? MethodRef.Open(Instance.Method) : Instance;

    public MethodRecoveryResult Recover(IMethodRecovery recovery) => recovery.Recover(this);

    public static RecoveryTarget Find(ProgramFacts facts, ulong entry, string name) => Find(facts.Model, entry, name);

    /// <summary>清单每行给出入口和方法名，同址重载可再用程序集和定义令牌定位。</summary>
    public static RecoveryTarget[] ReadList(ProgramModel model, TextReader reader, bool forInspection = false)
    {
        var seen = new HashSet<MethodDef>();
        return ResolveRows(model, reader, selectDefinition: !forInspection).Select(row =>
        {
            if (!forInspection && !seen.Add(row.Target.Instance.Method))
                throw new InvalidDataException($"方法清单第 {row.Number} 行重复选择同一方法定义：{row.Text}");
            return row.Target;
        }).ToArray();
    }

    /// <summary>注册见证须指明实际实例；允许同一定义的不同原生入口或布局。</summary>
    public static RecoveryTarget[] ReadRegisteredList(ProgramModel model, TextReader reader)
    {
        var seen = new HashSet<(MethodDef, ulong, string)>();
        var targets = ResolveRows(model, reader, selectDefinition: false).Select(row =>
        {
            var target = row.Target;
            if (target.Entry == 0) throw new InvalidDataException($"注册见证缺少原生入口：{row.Text}");
            if (target.Instance.ToString() != row.Name) throw new InvalidDataException($"请给出注册入口的具体实例名：{row.Text}");
            if (!seen.Add((target.Instance.Method, target.Entry, NativeBindings.Key(target.Instance))))
                throw new InvalidDataException($"清单重复同一注册见证：{row.Text}");
            return target;
        }).ToArray();
        return targets.Length > 0 ? targets : throw new InvalidDataException("注册见证清单为空");
    }

    public static IEnumerable<(int Number, string Text, string Name, RecoveryTarget Target)> ResolveRows(
        ProgramModel model, TextReader reader, bool selectDefinition, bool allowAnnotations = false)
    {
        var number = 0;
        while (reader.ReadLine() is { } line)
        {
            number++;
            if (line.Length == 0 || line.StartsWith('#')) continue;
            var fields = line.Split('\t');
            // execute 也可重放旧式带诊断尾列的清单；四列正式身份一经指明就必须与元数据匹配。
            if (allowAnnotations && fields.Length > 2 && !(fields.Length == 4 &&
                (fields[2].EndsWith(".dll", StringComparison.OrdinalIgnoreCase)
                 || uint.TryParse(Hex(fields[3]), NumberStyles.AllowHexSpecifier, CultureInfo.InvariantCulture, out var id)
                    && id is > 0x06000000 and <= 0x06ffffff)))
                fields = fields[..2];
            if (fields.Length is not (2 or 4) || fields[1].Length == 0)
                throw new InvalidDataException($"方法清单第 {number} 行需要入口和方法名，消歧时再加程序集和十六进制定义令牌：{line}");
            var address = Hex(fields[0]);
            if (!ulong.TryParse(address, NumberStyles.AllowHexSpecifier, CultureInfo.InvariantCulture, out var entry))
                throw new InvalidDataException($"方法清单第 {number} 行的十六进制入口无效：{fields[0]}");
            (string Assembly, uint Token)? identity = null;
            if (fields.Length == 4)
            {
                if (fields[2].Length == 0 || !uint.TryParse(Hex(fields[3]), NumberStyles.AllowHexSpecifier, CultureInfo.InvariantCulture, out var token)
                    || token is <= 0x06000000 or > 0x06ffffff)
                    throw new InvalidDataException($"方法清单第 {number} 行需要程序集和有效的 MethodDef 令牌：{line}");
                identity = (fields[2], token);
            }
            yield return (number, line, fields[1], Find(model, entry, fields[1], identity, selectDefinition));
        }

        static ReadOnlySpan<char> Hex(string text) => text.StartsWith("0x", StringComparison.OrdinalIgnoreCase) ? text.AsSpan(2) : text.AsSpan();
    }

    public static RecoveryTarget Find(ProgramModel model, ulong entry, string name) => Find(model, entry, name, null, selectDefinition: false);

    private static RecoveryTarget Find(ProgramModel model, ulong entry, string name, (string Assembly, uint Token)? identity, bool selectDefinition)
    {
        IEnumerable<CodeOwner> owners = entry == 0
            ? model.Methods.Where(m => m.Address == 0).Select(m => new CodeOwner(new(m, [], []), false))
            : model.Code.GetValueOrDefault(entry) ?? [];
        var named = owners.Where(o => (o.IsInstance || o.Method.Method.Address == entry)
            && (o.Method.ToString() == name || o.IsInstance && MethodRef.Open(o.Method.Method).ToString() == name))
            .GroupBy(o => o.Method.Method).ToArray();
        var matches = named.Where(g => identity is null || (g.Key.Owner.Assembly, g.Key.Token) == identity.Value).ToArray();
        if (matches.Length != 1)
        {
            if (named.Length == 0) throw new InvalidDataException($"0x{entry:x} 处没有方法 {name}");
            var candidates = named.OrderBy(g => g.Key.Owner.Assembly, StringComparer.Ordinal).ThenBy(g => g.Key.Token).Select(g =>
                $"{g.Key.ReturnType} {name}({string.Join(", ", g.Key.Parameters.Select(p => p.Type))})\n  0x{entry:x}\t{name}\t{g.Key.Owner.Assembly}\t0x{g.Key.Token:x8}");
            var problem = identity is { } requested ? $"与 {requested.Assembly} 0x{requested.Token:x8} 不匹配" : "对应多个方法定义";
            throw new InvalidDataException($"0x{entry:x} 处的 {name} {problem}，请从下列实际匹配中选取清单行：\n{string.Join("\n", candidates)}");
        }
        var group = matches[0];
        var exact = group.Where(o => o.Method.ToString() == name).Select(o => o.Method).DistinctBy(NativeBindings.Key).ToArray();
        if (exact.Length > 1)
            throw new InvalidDataException($"0x{entry:x} 处的实例名称 {name} 对应同一定义的多个注册布局：{string.Join(", ", exact.Select(NativeBindings.Key))}");
        if (exact.Length == 1) return new(exact[0], entry);
        var bindings = group.Select(o => o.Method).DistinctBy(NativeBindings.Key).ToArray();
        if (bindings.Length == 1) return new(bindings[0], entry);
        if (!selectDefinition)
            throw new InvalidDataException($"0x{entry:x} 处的开放名称 {name} 对应多个注册布局，请指定具体实例名：\n{string.Join("\n", bindings.Select(m => $"  0x{entry:x}\t{m}\t{m.Method.Owner.Assembly}\t0x{m.Method.Token:x8}").Order(StringComparer.Ordinal))}");
        // 恢复定义沿用自动选取时的固定见证。完整发布由全部实例和无布局绑定的开放证明共同裁定。
        var witness = MethodEntries.SelectDefinition(bindings.Select(m => new NativeMethodEntry(m, entry)));
        return new(witness.Instance, entry);
    }
}
