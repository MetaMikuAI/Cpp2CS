using Cpp2CS.Facts;
using Cpp2CS.Idioms;
using Cpp2CS.Pipeline;

namespace Cpp2CS.Tests;

/// <summary>--without 断开 L2 规则：名字要登记过，断开规则时它在表外的重跑一并断开。</summary>
internal static class RuleSwitchChecks
{
    public static void Run(Assertions check, ProgramFacts facts)
    {
        RecoveryRequest Request(string rules) => RecoveryRequest.Parse("b", "m", "o", ["--all", "--without", rules]);
        var request = Request("once.guards, guards");
        request.Validate();
        check.True(request.Options.WithoutRules!.SetEquals(["once.guards", "guards"]), "--without 接受逗号分隔的规则名");
        check.True(RecoveryRequest.Parse("b", "m", "o", ["--all"]).Options.WithoutRules is null, "没有 --without 时选项为空，运行清单不多一栏");
        var refused = false;
        try { Request("once.guard").Validate(); }
        catch (ArgumentException error) { refused = error.Message.Contains("once.guards"); }
        check.True(refused, "规则名写错时报错并列出可用的名字");

        IdiomRewriter Without(params string[] rules) => new(facts) { Without = rules.ToHashSet() };
        check.True(!Without("once.guards").Enabled("once.guards@promoted"), "断开规则时表外的重跑也断开");
        check.True(Without("once.guards@promoted").Enabled("once.guards") && !Without("once.guards@promoted").Enabled("once.guards@promoted"), "只断开重跑时表内照常运行");
        check.True(IdiomRewriter.Rules.All(Without("guards").Enabled) == false && IdiomRewriter.Rules.Count(rule => !Without("guards").Enabled(rule)) == 1, "断开一条不影响名字相近的规则");
    }
}
