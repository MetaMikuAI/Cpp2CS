using Cpp2CS.Output;
using Mono.Cecil;
using Mono.Cecil.Cil;

namespace Cpp2CS.Tests;

/// <summary>可读性变换的正反例：lambda 里多余的检查、字面量的判断、?? 的还原。写出的 C# 与 CIL 的行为相同是前提，反例各少一个条件。</summary>
internal static class ReadabilityChecks
{
    public static void Run(Assertions check)
    {
        var temp = Directory.CreateTempSubdirectory("cpp2cs-read-check-").FullName;
        try
        {
            var text = Decompiled(temp);
            string Body(string name)
            {
                var start = text.IndexOf($" {name}(", StringComparison.Ordinal);
                var end = start < 0 ? -1 : text.IndexOf("\n\t\t}", start, StringComparison.Ordinal);
                return end < 0 ? "" : text[start..end];
            }
            void Has(string method, string expected, string name) => check.True(Body(method).Contains(expected, StringComparison.Ordinal), name);
            void Lacks(string method, string unwanted, string name) => check.True(Body(method) is { Length: > 0 } body && !body.Contains(unwanted, StringComparison.Ordinal), name);

            check.True(!text.Contains("could not decompile", StringComparison.Ordinal), "可读性变换：每个方法都反编译成功");
            Lacks("Literal", "throw", "字面量存入 string 数组：恒成立的类型检查去掉");
            Lacks("Literal", "== null", "字面量的判空去掉");
            Has("Literal", "return \"A\"", "字面量：留下会走的一边");
            Lacks("Saved", "throw", "类型检查的结果先存进局部：同样去掉");
            Lacks("Saved", " is string", "类型检查的结果先存进局部：判断不留下");
            Has("Saved", "return \"A\"", "类型检查的结果先存进局部：留下会走的一边");
            Has("Filled", "{ \"A\" }", "字面量的检查去掉以后，数组初始化能还原");
            Has("Kept", "throw new ArrayTypeMismatchException", "反例：参数的实际类型不定，先存进局部也保留");
            Lacks("Fits", "throw", "lambda：字面量的类型检查去掉");
            Has("Fits", "Set(\"A\")", "lambda：检查后面的调用留下");
            Lacks("Nested", "if (", "lambda：判空里面套着类型检查，两层都去掉");
            Has("Nested", "\"A\"", "lambda：判空里面套着类型检查，值留下");
            Lacks("Chosen", "if (", "lambda：字面量的判空去掉");
            Has("Chosen", "Set(\"A\")", "lambda：判空成立的一边留下");
            Has("Unknown", "throw new ArrayTypeMismatchException", "反例：参数的实际类型不定，类型检查保留");
            Has("Coalesce", "a ?? b", "先存进局部再判空：还原成 ??");
            Has("Reads", "== null", "反例：后备值读这个局部时不还原");
            Has("Lambda", "?? ", "后备值是 lambda：还原成 ??");
            Lacks("Touches", "throw", "lambda：判空后紧接着的调用自己会判空，检查去掉");
            Has("Between", "throw new NullReferenceException", "反例：判空和调用之间还有别的调用，检查保留");
            Lacks("Element", "throw", "lambda：越界检查、判空、存入元素三步都由最后的访问代替");
            Has("Other", "throw new IndexOutOfRangeException", "反例：访问的下标和检查的不同，越界检查保留");
            Lacks("Cached", "??", "缓存的委托：两边是同一个方法组，?? 去掉");
            Has("Cached", "b__9_0;", "缓存的委托：留下委托本身");
            Has("_003CCached_003Eb__9_0", "b__9_2)", "缓存的委托：lambda 里再用到的 lambda 仍按名字引用");
            check.True(text.Contains("void _003CCached_003Eb__9_2(", StringComparison.Ordinal), "缓存的委托：只被另一个 lambda 用到的 lambda 也要写出（CS1061）");
            Has("Fallback", "?? ", "反例：左边是参数，?? 保留");
        }
        finally
        {
            Directory.Delete(temp, recursive: true);
        }
    }

    private static string Decompiled(string root)
    {
        var input = Directory.CreateDirectory(Path.Combine(root, "in")).FullName;
        var corlib = SourceProjectLegalityChecks.BuildCorlib(Path.Combine(input, "mscorlib.dll"), includeAwaiter: false, includeSpecialNames: true, makeUnsafePublic: true, includeAddByteOffset: true, externalRefName: null);
        var resolver = new DefaultAssemblyResolver();
        resolver.AddSearchDirectory(input);
        var path = Path.Combine(input, "AppRead.dll");
        using (var core = AssemblyDefinition.ReadAssembly(corlib))
        using (var assembly = AssemblyDefinition.CreateAssembly(new AssemblyNameDefinition("AppRead", new Version(1, 0, 0, 0)), "AppRead.dll", new ModuleParameters { Kind = ModuleKind.Dll, AssemblyResolver = resolver }))
        {
            Build(assembly.MainModule, core.MainModule);
            assembly.Write(path);
        }
        var references = Path.Combine(root, "refs");
        SourceReferences.Prepare(path, input, references);
        return string.Concat(Decompilation.Decompile(Path.Combine(references, "AppRead.dll"), references, _ => true, assemblyAttributes: false, groupByName: true).Select(s => s.Source));
    }

    private static void Build(ModuleDefinition module, ModuleDefinition core)
    {
        TypeReference Core(string name) => module.ImportReference(core.GetType(name));
        MethodReference Created(string name) => module.ImportReference(core.GetType(name).Methods.First(m => m.Name == ".ctor"));
        var (voidType, objectType, stringType, intType) = (Core("System.Void"), Core("System.Object"), Core("System.String"), Core("System.Int32"));
        const MethodAttributes Static = MethodAttributes.Public | MethodAttributes.Static | MethodAttributes.HideBySig;
        TypeDefinition Type(string name, TypeReference parent, TypeAttributes more = 0)
        {
            var type = new TypeDefinition("Sample", name, TypeAttributes.Public | TypeAttributes.Class | more, parent);
            module.Types.Add(type);
            return type;
        }
        MethodDefinition Method(TypeDefinition owner, string name, MethodAttributes attributes, TypeReference returned, TypeReference[] parameters, params object[] code)
        {
            var method = new MethodDefinition(name, attributes, returned);
            for (var i = 0; i < parameters.Length; i++) method.Parameters.Add(new ParameterDefinition(((char)('a' + i)).ToString(), ParameterAttributes.None, parameters[i]));
            owner.Methods.Add(method);
            Emit(method, code);
            return method;
        }

        var widget = Type("Widget", objectType);
        var touch = Method(widget, "Touch", MethodAttributes.Public | MethodAttributes.HideBySig, voidType, [], OpCodes.Ret);
        var set = Method(widget, "Set", MethodAttributes.Public | MethodAttributes.HideBySig, voidType, [stringType], OpCodes.Ret);
        var handler = Type("Handler", Core("System.MulticastDelegate"), TypeAttributes.Sealed);
        var handlerCtor = new MethodDefinition(".ctor", MethodAttributes.Public | MethodAttributes.HideBySig | MethodAttributes.SpecialName | MethodAttributes.RTSpecialName, voidType)
        {
            ImplAttributes = MethodImplAttributes.Runtime, Parameters = { new ParameterDefinition(objectType), new ParameterDefinition(Core("System.IntPtr")) },
        };
        handler.Methods.Add(handlerCtor);
        handler.Methods.Add(new MethodDefinition("Invoke", MethodAttributes.Public | MethodAttributes.HideBySig | MethodAttributes.NewSlot | MethodAttributes.Virtual, voidType)
        {
            ImplAttributes = MethodImplAttributes.Runtime, Parameters = { new ParameterDefinition("x", ParameterAttributes.None, widget) },
        });

        var host = Type("Host", objectType);
        var names = new FieldDefinition("names", FieldAttributes.Public | FieldAttributes.Static, new ArrayType(stringType));
        host.Fields.Add(names);
        var other = Method(host, "Step", Static, voidType, [], OpCodes.Ret);
        var use = Method(host, "Use", Static, voidType, [handler], OpCodes.Ret);
        var same = Method(host, "Same", Static, stringType, [stringType], OpCodes.Ldarg_0, OpCodes.Ret);

        // 恢复出的数组存入：值为空时存空，否则查类型。
        void Stored(string name, TypeReference[] parameters, object load) => Method(host, name, Static, objectType, parameters,
            load, (OpCodes.Brtrue, "some"), OpCodes.Ldnull, OpCodes.Stloc_0, (OpCodes.Br, "end"),
            "some", load, (OpCodes.Isinst, stringType), (OpCodes.Brtrue, "fits"), (OpCodes.Newobj, Created("System.ArrayTypeMismatchException")), OpCodes.Throw,
            "fits", load, OpCodes.Stloc_0, "end", OpCodes.Ldloc_0, OpCodes.Ret);
        Stored("Literal", [], (OpCodes.Ldstr, "A"));
        Stored("Unknown", [objectType], OpCodes.Ldarg_0);

        // 恢复出的 CIL 的实际写法：判断是和 null 比较再跳转，isinst 的结果先存进局部。
        void Actual(string name, TypeReference[] parameters, object load) => Method(host, name, Static, objectType, parameters, new TypeReference[] { objectType, stringType },
            load, OpCodes.Ldnull, OpCodes.Ceq, (OpCodes.Brtrue, "none"), (OpCodes.Br, "some"), "none", OpCodes.Ldnull, OpCodes.Stloc_0, (OpCodes.Br, "end"),
            "some", load, (OpCodes.Isinst, stringType), OpCodes.Stloc_1, OpCodes.Ldloc_1, OpCodes.Ldnull, OpCodes.Ceq, (OpCodes.Brtrue, "wrong"),
            load, OpCodes.Stloc_0, (OpCodes.Br, "end"), "wrong", (OpCodes.Newobj, Created("System.ArrayTypeMismatchException")), OpCodes.Throw,
            "end", OpCodes.Ldloc_0, OpCodes.Ret);
        var filled = new ArrayType(stringType);
        Method(host, "Filled", Static, filled, [], new TypeReference[] { stringType, stringType, filled },
            OpCodes.Ldc_I4_1, (OpCodes.Newarr, stringType), OpCodes.Stloc_2,
            (OpCodes.Ldstr, "A"), OpCodes.Ldnull, OpCodes.Ceq, (OpCodes.Brtrue, "none"), (OpCodes.Br, "some"), "none", OpCodes.Ldnull, OpCodes.Stloc_0, (OpCodes.Br, "end"),
            "some", (OpCodes.Ldstr, "A"), (OpCodes.Isinst, stringType), OpCodes.Stloc_1, OpCodes.Ldloc_1, OpCodes.Ldnull, OpCodes.Ceq, (OpCodes.Brtrue, "wrong"),
            (OpCodes.Ldstr, "A"), OpCodes.Stloc_0, (OpCodes.Br, "end"), "wrong", (OpCodes.Newobj, Created("System.ArrayTypeMismatchException")), OpCodes.Throw,
            "end", OpCodes.Ldloc_2, OpCodes.Ldc_I4_0, OpCodes.Ldloc_0, OpCodes.Stelem_Ref, OpCodes.Ldloc_2, OpCodes.Ret);
        Actual("Saved", [], (OpCodes.Ldstr, "A"));
        Actual("Kept", [objectType], OpCodes.Ldarg_0);

        Method(host, "Coalesce", Static, stringType, [stringType, stringType],
            OpCodes.Ldarg_0, OpCodes.Stloc_0, OpCodes.Ldloc_0, (OpCodes.Brtrue, "end"), OpCodes.Ldarg_1, OpCodes.Stloc_0, "end", OpCodes.Ldloc_0, OpCodes.Ret);
        Method(host, "Reads", Static, stringType, [stringType],
            OpCodes.Ldarg_0, OpCodes.Stloc_0, OpCodes.Ldloc_0, (OpCodes.Brtrue, "end"), OpCodes.Ldloc_0, (OpCodes.Call, same), OpCodes.Stloc_0, "end", OpCodes.Ldloc_0, OpCodes.Ret);

        // 编译器生成的 lambda 方法：静态、名字含 <方法名>b__。
        var generated = Created("System.Runtime.CompilerServices.CompilerGeneratedAttribute");
        MethodDefinition Closure(string method, params object[] code)
        {
            var lambda = Method(host, $"<{method}>b__0", MethodAttributes.Private | MethodAttributes.Static | MethodAttributes.HideBySig, voidType, [widget], code);
            lambda.CustomAttributes.Add(new CustomAttribute(generated));
            return lambda;
        }
        void Passed(string name, params object[] code) => Method(host, name, Static, voidType, [],
            OpCodes.Ldnull, (OpCodes.Ldftn, Closure(name, code)), (OpCodes.Newobj, handlerCtor), (OpCodes.Call, use), OpCodes.Ret);
        object[] NullCheck(string next) => [OpCodes.Ldarg_0, (OpCodes.Brtrue, next), (OpCodes.Newobj, Created("System.NullReferenceException")), OpCodes.Throw, next];
        object[] BoundsCheck(string next) => [OpCodes.Ldc_I4_1, OpCodes.Ldloc_0, OpCodes.Ldlen, OpCodes.Conv_I4, (OpCodes.Blt_Un, next), (OpCodes.Newobj, Created("System.IndexOutOfRangeException")), OpCodes.Throw, next];
        Method(host, "Lambda", Static, handler, [handler],
            OpCodes.Ldarg_0, OpCodes.Stloc_0, OpCodes.Ldloc_0, (OpCodes.Brtrue, "end"),
            OpCodes.Ldnull, (OpCodes.Ldftn, Closure("Lambda", OpCodes.Ret)), (OpCodes.Newobj, handlerCtor), OpCodes.Stloc_0, "end", OpCodes.Ldloc_0, OpCodes.Ret);
        Passed("Touches", [.. NullCheck("ok"), OpCodes.Ldarg_0, (OpCodes.Callvirt, touch), OpCodes.Ret]);
        Passed("Between", [.. NullCheck("ok"), (OpCodes.Call, other), OpCodes.Ldarg_0, (OpCodes.Callvirt, touch), OpCodes.Ret]);
        object[] Set = [OpCodes.Ldarg_0, (OpCodes.Ldstr, "A"), (OpCodes.Callvirt, set)];
        Passed("Fits", [(OpCodes.Ldstr, "A"), (OpCodes.Isinst, stringType), (OpCodes.Brtrue, "ok"), (OpCodes.Newobj, Created("System.ArrayTypeMismatchException")), OpCodes.Throw, "ok", .. Set, OpCodes.Ret]);
        Passed("Nested", [new TypeReference[] { stringType, stringType }, (OpCodes.Ldstr, "A"), OpCodes.Ldnull, OpCodes.Ceq, (OpCodes.Brtrue, "none"), (OpCodes.Br, "some"), "none", OpCodes.Ldnull, OpCodes.Stloc_0, (OpCodes.Br, "end"),
            "some", (OpCodes.Ldstr, "A"), (OpCodes.Isinst, stringType), OpCodes.Stloc_1, OpCodes.Ldloc_1, OpCodes.Ldnull, OpCodes.Ceq, (OpCodes.Brtrue, "wrong"),
            (OpCodes.Ldstr, "A"), OpCodes.Stloc_0, (OpCodes.Br, "end"), "wrong", (OpCodes.Newobj, Created("System.ArrayTypeMismatchException")), OpCodes.Throw,
            "end", OpCodes.Ldarg_0, OpCodes.Ldloc_0, (OpCodes.Callvirt, set), OpCodes.Ret]);
        Passed("Chosen", [(OpCodes.Ldstr, "A"), (OpCodes.Brfalse, "end"), .. Set, "end", OpCodes.Ret]);
        object[] Read(OpCode index) => [(OpCodes.Ldsfld, names), OpCodes.Stloc_0, .. BoundsCheck("inside"), .. NullCheck("ok"),
            OpCodes.Ldarg_0, OpCodes.Ldloc_0, index, OpCodes.Ldelem_Ref, (OpCodes.Callvirt, set), OpCodes.Ret];
        // 不捕获的 lambda：单例 <>c.<>9 上的方法，委托缓存在 <>9__9_0。
        var closures = new TypeDefinition("", "<>c", TypeAttributes.NestedPrivate | TypeAttributes.Class | TypeAttributes.Sealed, objectType);
        closures.CustomAttributes.Add(new CustomAttribute(generated));
        host.NestedTypes.Add(closures);
        var single = new FieldDefinition("<>9", FieldAttributes.Public | FieldAttributes.Static | FieldAttributes.InitOnly, closures);
        var cache = new FieldDefinition("<>9__9_0", FieldAttributes.Public | FieldAttributes.Static, handler);
        closures.Fields.Add(single);
        closures.Fields.Add(cache);
        var inner = Method(closures, "<Cached>b__9_2", MethodAttributes.Assembly | MethodAttributes.HideBySig, voidType, [widget], OpCodes.Ret);
        var cached = Method(closures, "<Cached>b__9_0", MethodAttributes.Assembly | MethodAttributes.HideBySig, voidType, [widget],
            (OpCodes.Ldsfld, single), (OpCodes.Ldftn, inner), (OpCodes.Newobj, handlerCtor), (OpCodes.Call, use), OpCodes.Ret);
        var captured = new TypeDefinition("", "<>c__DisplayClass9_0", TypeAttributes.NestedPrivate | TypeAttributes.Class | TypeAttributes.Sealed, objectType);
        captured.CustomAttributes.Add(new CustomAttribute(generated));
        widget.NestedTypes.Add(captured);
        var created = new MethodDefinition(".ctor", MethodAttributes.Public | MethodAttributes.HideBySig | MethodAttributes.SpecialName | MethodAttributes.RTSpecialName, voidType);
        captured.Methods.Add(created);
        Emit(created, [OpCodes.Ldarg_0, (OpCodes.Call, Created("System.Object")), OpCodes.Ret]);
        var unfolded = Method(captured, "<Cached>b__1", MethodAttributes.Assembly | MethodAttributes.HideBySig, voidType, [widget], OpCodes.Ret);
        // 开头那个委托的接收者是别的类型里的闭包类，反编译器折不回 lambda，整个方法改用不折叠的写法。
        object[] Fill(object load) => [new TypeReference[] { handler, closures, captured },
            OpCodes.Ldarg_0, (OpCodes.Brtrue, "one"), (OpCodes.Newobj, created), OpCodes.Stloc_2, (OpCodes.Br, "both"), "one", OpCodes.Ldnull, OpCodes.Stloc_2,
            "both", OpCodes.Ldloc_2, (OpCodes.Ldftn, unfolded), (OpCodes.Newobj, handlerCtor), (OpCodes.Call, use),
            load, OpCodes.Stloc_0, OpCodes.Ldloc_0, OpCodes.Ldnull, OpCodes.Ceq, OpCodes.Ldc_I4_0, OpCodes.Ceq, (OpCodes.Brtrue, "end"),
            (OpCodes.Ldsfld, single), OpCodes.Stloc_1, OpCodes.Ldloc_1, (OpCodes.Ldftn, cached), (OpCodes.Newobj, handlerCtor), OpCodes.Stloc_0, OpCodes.Ldloc_0, (OpCodes.Stsfld, cache), "end", OpCodes.Ldloc_0, OpCodes.Ret];
        Method(host, "Cached", Static, handler, [handler], Fill((OpCodes.Ldsfld, cache)));
        Method(host, "Fallback", Static, handler, [handler], Fill(OpCodes.Ldarg_0));
        Passed("Element", Read(OpCodes.Ldc_I4_1));
        Passed("Other", Read(OpCodes.Ldc_I4_2));
    }

    /// <summary>按次序写出指令；字符串是标签，指向它后面的指令。开头可以给出各个局部的类型，不给时只有第 0 个局部，按返回值或第一个静态字段定型。</summary>
    private static void Emit(MethodDefinition method, object[] code)
    {
        var body = method.Body;
        body.InitLocals = true;
        var local = method.ReturnType.FullName != "System.Void" ? method.ReturnType
            : code.OfType<ValueTuple<OpCode, FieldDefinition>>().Select(c => c.Item2.FieldType).FirstOrDefault();
        if (code[0] is TypeReference[] declared)
        {
            foreach (var type in declared) body.Variables.Add(new VariableDefinition(type));
            code = code[1..];
        }
        else if (local is not null) body.Variables.Add(new VariableDefinition(local));
        var labels = new Dictionary<string, Instruction>();
        var jumps = new List<(Instruction At, string Label)>();
        var waiting = new List<string>();
        foreach (var item in code)
        {
            if (item is string label) { waiting.Add(label); continue; }
            var instruction = item switch
            {
                OpCode op => Instruction.Create(op),
                (OpCode op, string text) when op == OpCodes.Ldstr => Instruction.Create(op, text),
                (OpCode op, string target) => Jump(op, target),
                (OpCode op, MethodDefinition called) => Instruction.Create(op, called),
                (OpCode op, MethodReference called) => Instruction.Create(op, called),
                (OpCode op, FieldDefinition field) => Instruction.Create(op, field),
                (OpCode op, TypeReference type) => Instruction.Create(op, type),
                _ => throw new InvalidOperationException(item.ToString()),
            };
            body.Instructions.Add(instruction);
            foreach (var name in waiting) labels[name] = instruction;
            waiting.Clear();
        }
        foreach (var (at, label) in jumps) at.Operand = labels[label];

        Instruction Jump(OpCode op, string target)
        {
            var jump = Instruction.Create(op, Instruction.Create(OpCodes.Nop));
            jumps.Add((jump, target));
            return jump;
        }
    }
}
