using Cpp2CS.Facts;
using Cpp2CS.Model;
using Mono.Cecil;
using Mono.Cecil.Cil;

namespace Cpp2CS.Judge.Execution;

/// <summary>单元用例里手写的 CIL 方法体。用到的类型、方法、字段按程序模型在内存里的程序集中现建，不读产物。</summary>
internal sealed class UnitBody
{
    private readonly ModuleDefinition module = ModuleDefinition.CreateModule("Unit", new ModuleParameters { Kind = ModuleKind.Dll });
    private readonly Dictionary<TypeDefinition, TypeDef> types = [];
    private readonly Dictionary<MethodDefinition, MethodDef> methods = [];
    private readonly Dictionary<FieldDefinition, FieldDef> fields = [];
    private readonly Dictionary<TypeDef, TypeDefinition> typeOf = [];
    private readonly Dictionary<MethodDef, MethodDefinition> methodOf = [];
    private readonly Dictionary<FieldDef, FieldDefinition> fieldOf = [];
    private readonly HashSet<MethodDefinition> published = [];

    public MethodRef Tested { get; }
    public MethodDefinition Definition { get; }

    public UnitBody(MethodRef tested, Action<UnitBody, ILProcessor> write)
    {
        Tested = tested;
        Definition = Method(tested.Method);
        write(this, Definition.Body.GetILProcessor());
        // 没有写进文件的方法体没有偏移，调用点靠它区分。
        foreach (var method in published.Prepend(Definition))
            for (var i = 0; i < method.Body.Instructions.Count; i++) method.Body.Instructions[i].Offset = i;
    }

    public CecilModel Model() => new(types, methods, fields, published.Contains);

    /// <summary>给被调方法也写一个方法体，对照时可以进入。</summary>
    public ILProcessor Publish(MethodReference method)
    {
        var definition = method.Resolve();
        published.Add(definition);
        return definition.Body.GetILProcessor();
    }

    public VariableDefinition Local(TypeRef type)
    {
        var local = new VariableDefinition(Type(type));
        Definition.Body.Variables.Add(local);
        return local;
    }

    public TypeReference Type(TypeRef type) => type switch
    {
        DefinitionRef { Arguments.Count: > 0 } d => Generic(Type(d.Definition), d.Arguments),
        DefinitionRef d => Type(d.Definition),
        ArrayRef a => new ArrayType(Type(a.Element)),
        PointerRef p => new PointerType(Type(p.Element)),
        ByRefRef r => new ByReferenceType(Type(r.Element)),
        GenericParameterRef g => g.IsMethod ? module.TypeSystem.Object : throw new NotSupportedException(g.ToString()),
        _ => throw new NotSupportedException(type.ToString()),
    };

    public MethodReference Method(MethodRef method)
    {
        MethodReference reference = Method(method.Method);
        if (method.TypeArguments.Count > 0)
        {
            var host = new MethodReference(reference.Name, reference.ReturnType, Type(method.DeclaringType)) { HasThis = reference.HasThis };
            foreach (var parameter in reference.Parameters) host.Parameters.Add(new(parameter.ParameterType));
            reference = host;
        }
        if (method.MethodArguments.Count == 0) return reference;
        var instance = new GenericInstanceMethod(reference);
        foreach (var argument in method.MethodArguments) instance.GenericArguments.Add(Type(argument));
        return instance;
    }

    public FieldReference Field(FieldRef field)
    {
        var owner = Type(field.DeclaringType);
        if (!fieldOf.TryGetValue(field.Field, out var definition))
        {
            definition = new(field.Field.Name, (Mono.Cecil.FieldAttributes)field.Field.Attributes, module.TypeSystem.Object);
            Type(field.Field.Owner).Fields.Add(definition);
            fieldOf.Add(field.Field, definition);
            fields.Add(definition, field.Field);
        }
        return owner is GenericInstanceType ? new FieldReference(definition.Name, definition.FieldType, owner) : definition;
    }

    private static GenericInstanceType Generic(TypeReference element, IEnumerable<TypeReference> arguments)
    {
        var instance = new GenericInstanceType(element);
        foreach (var argument in arguments) instance.GenericArguments.Add(argument);
        return instance;
    }

    private GenericInstanceType Generic(TypeReference element, IEnumerable<TypeRef> arguments) => Generic(element, arguments.Select(Type));

    private TypeDefinition Type(TypeDef type)
    {
        if (typeOf.TryGetValue(type, out var definition)) return definition;
        definition = new(type.DeclaringType is null ? type.Namespace : type.Namespace + ".Nested", type.Name, (Mono.Cecil.TypeAttributes)type.Attributes & Mono.Cecil.TypeAttributes.ClassSemanticMask);
        typeOf.Add(type, definition);
        types.Add(definition, type);
        foreach (var parameter in type.GenericParameters) definition.GenericParameters.Add(new GenericParameter(parameter.Name, definition));
        module.Types.Add(definition);
        return definition;
    }

    private MethodDefinition Method(MethodDef method)
    {
        if (methodOf.TryGetValue(method, out var definition)) return definition;
        var owner = Type(method.Owner);
        definition = new(method.Name, (Mono.Cecil.MethodAttributes)method.Attributes, module.TypeSystem.Object) { HasThis = !method.IsStatic };
        // 同名重载靠形参类型区分；泛型参数用位置表示，足够解析到同一个定义。
        foreach (var parameter in method.GenericParameters) definition.GenericParameters.Add(new GenericParameter(parameter.Name, definition));
        TypeReference Open(TypeRef type) => type switch
        {
            GenericParameterRef g => g.IsMethod ? definition.GenericParameters[g.Position] : owner.GenericParameters[g.Position],
            ByRefRef r => new ByReferenceType(Open(r.Element)),
            PointerRef p => new PointerType(Open(p.Element)),
            ArrayRef a => new ArrayType(Open(a.Element)),
            DefinitionRef { Arguments.Count: > 0 } d => Generic(Type(d.Definition), d.Arguments.Select(Open)),
            _ => Type(type),
        };
        methodOf.Add(method, definition);
        methods.Add(definition, method);
        definition.ReturnType = Open(method.ReturnType);
        foreach (var parameter in method.Parameters) definition.Parameters.Add(new(Open(parameter.Type)));
        owner.Methods.Add(definition);
        return definition;
    }
}

/// <summary>拿手写的方法体与映像里的机器码走一遍完整的判定。</summary>
internal sealed class UnitJudge(NativeMachine machine, WorldIndex index)
{
    public ExecutionCheck.Outcome Run(UnitBody body, int cases = 32, int extra = 0, ExecutionBudget? budget = null, ulong? entry = null, bool contracts = false, int identified = 32, bool other = false)
    {
        var model = body.Model();
        var interpreter = new CilInterpreter(model, index) { ChecksContracts = contracts, OtherInstance = other };
        interpreter.SetNoReturn(machine.NoReturn);
        interpreter.SetConstructorCode(machine);
        return ExecutionCheck.Check(body.Tested, body.Definition, model, interpreter, machine, index, false, cases, extra, entry, budget, identified);
    }

    /// <summary>一组输入里最多走进登记方法多少次。</summary>
    public int MaxSteps { set => machine.MaxSteps = value; }

    /// <summary>把一个方法的机器码当成直接调用了这些方法。</summary>
    public void Calls(MethodRef method, params MethodRef[] targets) => machine.AssumeDirectCallees(index.CodeAddress(method), targets.Select(index.CodeAddress));

    /// <summary>当作被测方法的机器码调用 method 时没有给出第几个实参（从 0 起）。不列就是都给了。</summary>
    public void Omits(MethodRef method, params int[] arguments) => index.StructAbi.Assume(method, arguments);

    /// <summary>同一台机器，把一个方法的入口当成没有登记：原生调用它时照机器码走进去，与调用没有登记的副本一样。</summary>
    public UnitJudge Unregistered(MethodRef method)
    {
        var other = new WorldIndex(index.Facts, index.Types);
        other.Unregister(index.CodeAddress(method));
        return new(machine, other);
    }

    /// <summary>同一台机器，把另一个方法也登记在这个方法的入口上，与链接器把相同的机器码折叠在一起一样。first 时排在它前面。</summary>
    public UnitJudge Folded(MethodRef method, MethodRef other, bool first = false)
    {
        var folded = new WorldIndex(index.Facts, index.Types);
        folded.Fold(index.CodeAddress(method), other, first);
        return new(machine, folded);
    }

    /// <summary>同一台机器，转手的方法与它调用的方法折叠在一个入口上。原生走进转手的那一个，记下的是里面的调用，地址却相同。</summary>
    public UnitJudge Merged(MethodRef method, MethodRef into)
    {
        var merged = new WorldIndex(index.Facts, index.Types);
        merged.Merge(method, into);
        return new(machine, merged);
    }

    /// <summary>在给定的合成内存上只执行一次原生。</summary>
    public NativeSide Native(MethodRef method, World world)
    {
        var signature = index.StructAbi.Signature(method);
        return machine.Run(world, method, signature, ExecutionCheck.ArgumentBytes(world, method, signature), []);
    }

    /// <summary>同一组输入在同一份合成内存上连着执行两次原生。头一次就没有结论时 Ran 为假；两次不同时 Difference 是差别。</summary>
    /// <param name="walked">走进过的没有身份的函数都加到这里。</param>
    /// <param name="helpers">走进过的运行时 helper 都加到这里。</param>
    public (bool Ran, string? Difference) Twice(UnitBody body, ulong entry, int seed, HashSet<ulong> walked, HashSet<ulong> helpers)
    {
        index.BeginMethod();
        var world = new World(index, seed, new Hints([], []), null);
        try
        {
            var signature = index.StructAbi.Signature(body.Tested);
            var (bits, _) = ExecutionCheck.Arguments(world, new CilInterpreter(body.Model(), index), body.Tested, signature);
            var first = machine.Run(world, body.Tested, signature, bits, [], entry);
            helpers.UnionWith(first.Helpers);
            walked.UnionWith(first.Unidentified.Select(u => u.Address));
            try { return (true, Trace.Compare(world, first, machine.Run(world, body.Tested, signature, bits, [], entry), out _)); }
            catch (Unsupported e) { return (true, e.Message); }
        }
        catch (Unsupported) { return (false, null); }
    }
}
