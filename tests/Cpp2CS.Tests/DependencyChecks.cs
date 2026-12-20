using Cpp2CS.Facts;
using Cpp2CS.Output;
using Cpp2CS.Pipeline;

namespace Cpp2CS.Tests;

internal static class DependencyChecks
{
    public static int Run()
    {
        var check = new Assertions();
        var model = RuleCheckModel.Build(includeUnsafe: false);
        var root = MethodRef.Open(model.Callers["CallRead"]);
        var method = model.Read;
        method.GenericParameters = [new GenericParameterDef { Name = "T", Position = 0, Attributes = 0 }];
        var bound = new MethodRef(method, [], [model.Types.String]);
        var shared = new MethodRef(method, [], [model.Types.Object]);
        var other = new MethodRef(method, [], [model.Types.Int32]);
        CodeEntry[] entries = [
            new(10, EntryKind.GenericMethod, bound, 0, null),
            new(20, EntryKind.GenericMethod, shared, 1, null),
            new(30, EntryKind.GenericMethod, other, 2, null),
            new(40, EntryKind.GenericMethod, bound, 3, null),
        ];
        var registrations = new Registrations
        {
            CodeRegistration = 0, MetadataRegistration = 0, Entries = entries,
            ByAddress = entries.ToDictionary(e => e.Address, e => new[] { e }),
            Rgctx = new Dictionary<(string, uint), RgctxEntry[]>(), MetadataUsageSlots = [],
            TypePointers = new Dictionary<ulong, int>(), InvokerOf = new Dictionary<MethodDef, int>(),
        };
        var calls = new LocalBodyCalls(registrations, model.Types, site => site == 0 ? null : site * 10,
            address => address switch { 50 => 60, 60 => 20, 70 => 70, _ => null });

        bool Requires(ulong site, IReadOnlyList<(ulong, MethodRef)>? original = null)
        {
            var result = Caller(root, bound, site) with { CallsBeforeSourceForm = original };
            var dependencies = new List<MethodRecoveryResult>();
            DependencyClosure.Complete([result], dependencies, [], new Missing(), calls.Of);
            return dependencies.SingleOrDefault()?.Method.Method == method;
        }

        check.True(!Requires(1) && !Requires(4), "任一闭合入口均无需补体");
        check.True(!Requires(2) && !Requires(5), "共享入口及指向它的纯跳板无需补体");
        check.True(Requires(3), "同一定义的其他值类型实例不代表当前实例");
        check.True(Requires(8), "未登记的直接调用需要补体");
        check.True(Requires(7), "跳板环未到达登记入口");
        check.True(!Requires(0), "间接调用没有已知的原生目标");
        check.True(!Requires(8, [(1, bound)]), "移动调用仍按原调用点核对");
        check.True(Requires(1, [(1, bound), (8, bound)]), "合并多条路径保留全部本地体来源");
        check.True(Requires(8, [(8, other)]), "重组新增的被调实例没有原调用见证");
        check.True(Requires(0, []) && !Requires(2, []), "重组调用仅在缺少登记入口调用时补体");

        var import = new MethodDef
        {
            Index = -1, Owner = method.Owner, Name = "External", Token = 0, Slot = -1,
            Attributes = System.Reflection.MethodAttributes.Static | System.Reflection.MethodAttributes.PinvokeImpl,
            ImplAttributes = 0, NativeImport = new("native", "external"),
        };
        var imports = new List<MethodRecoveryResult>();
        DependencyClosure.Complete([Caller(root, MethodRef.Open(import), 8)], imports, [], new Missing(), calls.Of);
        check.True(imports.Count == 0, "按模块生成的导入声明没有可恢复的定义");

        var chain = model.Model.Methods.Take(6).Select(MethodRef.Open).ToArray();
        var known = chain.Zip(chain.Skip(1), (a, b) => Caller(a, b, 8)).ToDictionary(r => r.Method.Method);
        var reached = new List<MethodRecoveryResult>();
        DependencyClosure.Complete([known[chain[0].Method]], reached, known, new Missing(), calls.Of);
        check.True(reached.Select(r => r.Method.Method).SequenceEqual(chain.Skip(1).Take(4).Select(m => m.Method)),
            "从目标逐层补本地体，最多进入四层");
        return check.Finish("依赖闭包");
    }

    private static MethodRecoveryResult Caller(MethodRef caller, MethodRef target, ulong site)
    {
        var call = new ManagedCall(site, new ManagedInvocation(target, null, [], false), null);
        return new(caller, 1, new ManagedBody(caller, [new(1, [call])]), []);
    }

    private sealed class Missing : IMethodResults
    {
        public MethodRecoveryResult RecoverDefinition(MethodDef method) => new(MethodRef.Open(method), 0, null, [new(0, "无定义体")]);
        public MethodRecoveryResult Recover(MethodRef method, ulong entry) => throw new NotSupportedException();
        public MethodRecoveryResult RecoverInstance(MethodRef method, ulong entry) => throw new NotSupportedException();
    }
}
