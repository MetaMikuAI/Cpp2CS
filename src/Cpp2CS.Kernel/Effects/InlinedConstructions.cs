using Cpp2CS.Ir;
using Cpp2CS.Recovery.Typing;
using Cpp2CS.Recovery.Values;

namespace Cpp2CS.Recovery.Effects;

/// <summary>
/// 分配出来的对象没有调用自己类型的构造函数：那个构造函数整个内联了。基类的构造调用可能还看得见，
/// 也可能连它一起没了（object 的构造函数是空的）。这里只认出这种情形，写成哪个构造函数由内联的逆以它的方法体为模板证明，证不出就留洞。
/// </summary>
internal sealed class InlinedConstructions(MethodAnalysis analysis, TypeOracle oracle)
{
    private readonly Dictionary<ResultSym, (MethodRef Constructor, ulong Address)> parents = new(ReferenceEqualityComparer.Instance);
    /// <summary>调用了自己的构造函数，或者接收者说不清的：不归这里管。</summary>
    private readonly HashSet<ResultSym> others = new(ReferenceEqualityComparer.Instance);
    private bool collected;

    internal (DefinitionRef Type, MethodRef? Base, ulong Address)? Find(Call allocation)
    {
        Collect();
        if (oracle.ClassOperand(allocation) is not DefinitionRef allocated
            || SymTable.Resolve(analysis.Values.Syms.Result(allocation, 0, 64)) is not ResultSym result || others.Contains(result)) return null;
        return parents.TryGetValue(result, out var parent) ? (allocated, parent.Constructor, parent.Address) : (allocated, null, allocation.Address);
    }

    private void Collect()
    {
        if (collected) return;
        collected = true;
        var values = analysis.Values;
        foreach (var call in values.Function.Blocks.SelectMany(b => b.Statements).OfType<Call>())
        {
            if (call.Op is not null && analysis.Environment.Shape(call).IsRuntime) continue;
            var operands = values.Operands(call);
            var arguments = operands.Skip(1).Take(call.Arguments.Length).ToArray();
            var ancestor = analysis.ConstructorInput(call);
            var signature = ancestor is null ? analysis.Environment.Shape(call).Signature : oracle.Abi.Machine(ancestor, out _);
            if (signature is null || (ancestor ?? oracle.Callee(call)) is not { } callee)
            {
                // 不知道调用的是谁，它也可能就是构造函数。
                foreach (var argument in arguments) Exclude(argument);
                continue;
            }
            if (callee.Method is not { Name: ".ctor", IsStatic: false } || signature.This is not { } position) continue;
            var receiver = SymTable.Resolve(values.ArgumentContent(call, position, arguments));
            if (receiver is ResultSym { Site: { Op.Kind: OpKind.NewObject } site } created && callee.DeclaringType is DefinitionRef declaring
                && oracle.ClassOperand(site) is DefinitionRef type && declaring.Definition != type.Definition) parents.TryAdd(created, (callee, call.Address));
            else Exclude(receiver);
        }
    }

    private void Exclude(Sym value)
    {
        var pending = new Stack<Sym>([value]);
        var seen = new HashSet<Sym>(ReferenceEqualityComparer.Instance);
        while (pending.TryPop(out var next))
        {
            next = SymTable.Resolve(next);
            if (!seen.Add(next)) continue;
            if (next is ResultSym { Site.Op.Kind: OpKind.NewObject } created) others.Add(created);
            else if (next is PhiSym phi) foreach (var source in phi.Sources.OfType<Sym>()) pending.Push(source);
            else if (next is OpSym { Op.Kind: OperatorKind.Select } select) foreach (var source in select.Args.Skip(1)) pending.Push(source);
        }
    }
}
