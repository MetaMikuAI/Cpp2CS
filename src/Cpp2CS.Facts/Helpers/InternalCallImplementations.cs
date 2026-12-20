using System.Collections.Frozen;

namespace Cpp2CS.Facts;

/// <summary>
/// 内部调用实现地址表：元数据标记 InternalCall 的方法，其入口包装直接调用或跳转到的、
/// 不是已知调用身份的目标，连同从目标起只经跳转到达的函数；以及沿只有一条跳转的跳板能走到这些地址的入口。
/// 在恢复开始前建好并冻结。
/// </summary>
public sealed class InternalCallImplementations
{
    public static readonly InternalCallImplementations Empty = new(
        FrozenDictionary<ulong, MethodDef[]>.Empty, FrozenSet<ulong>.Empty);

    /// <summary>实现地址 → 对应的 InternalCall 方法（一个地址可对应多个方法）。</summary>
    public IReadOnlyDictionary<ulong, MethodDef[]> Methods { get; }

    /// <summary>实现地址和沿只有跳转的跳板走到实现地址的入口地址。</summary>
    public IReadOnlySet<ulong> Blocked { get; }

    public InternalCallImplementations(IReadOnlyDictionary<ulong, MethodDef[]> methods, IReadOnlySet<ulong> blocked)
    {
        Methods = methods as FrozenDictionary<ulong, MethodDef[]> ?? methods.ToFrozenDictionary();
        Blocked = blocked as FrozenSet<ulong> ?? blocked.ToFrozenSet();
    }

    /// <summary>该地址对应的 InternalCall 方法；不是内部调用实现或跳板入口时为空。</summary>
    public MethodDef[] At(ulong address) => Methods.TryGetValue(address, out var methods) ? methods : [];

    public bool Contains(ulong address) => Blocked.Contains(address);

    public static InternalCallImplementations Build(ProgramModel model, ICodeMap code, ICodeScan scan,
        IHelperDirectory helpers, Registrations registrations, IMachine machine)
    {
        bool KnownIdentity(ulong target) =>
            registrations.At(target).Length != 0 || helpers.FrozenAt(target) is { Kind: not HelperKind.Unknown };

        var direct = new Dictionary<ulong, List<MethodDef>>();
        foreach (var method in model.Methods)
        {
            if ((method.ImplAttributes & System.Reflection.MethodImplAttributes.InternalCall) == 0 || method.Address == 0) continue;
            var index = code.EntryIndex(method.Address);
            if (index < 0) continue;
            var shape = scan.ShapeOf(index);
            // 惰性解析包装在解析后经间接跳转调用实现，不属于直接调用/跳转形态。
            if (shape.IndirectCalls != 0 || shape.IndirectJumps != 0) continue;
            var targets = scan.Of(index).ToArray()
                .Where(r => r.Kind is RefKind.Call or RefKind.TailCall && !KnownIdentity(r.Target))
                .Select(r => r.Target).Distinct().ToArray();
            if (targets is not [var target]) continue;
            if (code.At(target) is not { } function || function.Start != target) continue;
            if (!direct.TryGetValue(target, out var methods)) direct[target] = methods = [];
            if (!methods.Contains(method)) methods.Add(method);
        }

        var implementationMethods = new Dictionary<ulong, HashSet<MethodDef>>();
        foreach (var (target, methods) in direct)
        {
            var pending = new Queue<ulong>();
            var seen = new HashSet<ulong>();
            pending.Enqueue(target);
            while (pending.TryDequeue(out var address))
            {
                if (!seen.Add(address)) continue;
                if (KnownIdentity(address)) continue;
                if (!implementationMethods.TryGetValue(address, out var set)) implementationMethods[address] = set = [];
                foreach (var method in methods) set.Add(method);
                foreach (var next in JumpTargets(address, code, scan, machine))
                    pending.Enqueue(next);
            }
        }

        // 纯跳转跳板：函数体内除空操作外只有一条无条件跳转。已登记入口仍按登记的方法身份处理，不并入。
        var trampolines = new Dictionary<ulong, ulong>();
        for (var i = 0; i < code.Functions.Count; i++)
        {
            var function = code.Functions[i];
            if (registrations.At(function.Start).Length != 0) continue;
            var refs = scan.Of(i);
            if (refs.Length != 1 || refs[0].Kind != RefKind.TailCall) continue;
            if (TrySingleJump(function, machine, out var target))
                trampolines[function.Start] = target;
        }

        var blocked = new HashSet<ulong>(implementationMethods.Keys);
        var methodsByAddress = implementationMethods.ToDictionary(p => p.Key, p => new HashSet<MethodDef>(p.Value));
        bool changed;
        do
        {
            changed = false;
            foreach (var (entry, target) in trampolines)
            {
                if (!blocked.Contains(target)) continue;
                if (blocked.Add(entry)) changed = true;
                if (!methodsByAddress.TryGetValue(entry, out var methods)) methodsByAddress[entry] = methods = [];
                foreach (var method in methodsByAddress[target])
                    if (methods.Add(method)) changed = true;
            }
        } while (changed);

        var frozenMethods = methodsByAddress.ToDictionary(
            p => p.Key, p => p.Value.OrderBy(m => m.Index).ToArray());
        return new(frozenMethods, blocked);
    }

    private static IEnumerable<ulong> JumpTargets(ulong address, ICodeMap code, ICodeScan scan, IMachine machine)
    {
        var index = code.EntryIndex(address);
        if (index < 0) yield break;
        foreach (var reference in scan.Of(index).ToArray())
        {
            if (reference.Kind != RefKind.TailCall) continue;
            var statements = new List<Stmt>();
            if (machine.Lift(reference.Site, statements) == 0) continue;
            if (statements.Any(s => s is Jump jump && jump.Address == reference.Site && jump.Target == reference.Target)
                && code.At(reference.Target) is { } target && target.Start == reference.Target)
                yield return reference.Target;
        }
    }

    internal static bool TrySingleJump(CodeFunction function, IMachine machine, out ulong target)
    {
        target = 0;
        var sawJump = false;
        for (var position = function.Start; position < function.End;)
        {
            var statements = new List<Stmt>();
            var size = machine.Lift(position, statements);
            if (size <= 0 || position + (ulong)size > function.End) return false;
            Stmt? jump = null;
            var meaningful = 0;
            foreach (var statement in statements)
            {
                if (statement is Nop) continue;
                meaningful++;
                jump = statement;
            }
            if (meaningful != 0)
            {
                if (sawJump || meaningful != 1 || jump is not Jump branch || branch.Address != position) return false;
                target = branch.Target;
                sawJump = true;
            }
            position += (ulong)size;
        }
        return sawJump;
    }
}
