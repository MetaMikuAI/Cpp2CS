using System.Security.Cryptography;
using Mono.Cecil;
using Mono.Cecil.Cil;

namespace Cpp2CS.Output;

// 带单一回边的数组搜索。记录每条边的外部操作和返回值，以入口值命名循环变量，再独立核对一轮循环。
internal sealed class CilValueSearch
{
    private sealed record Value(string Text, bool Boolean = false, bool Negated = false, int Address = -1, string? NullOf = null)
    {
        internal Value Not() => Text switch { "0" => new("1", true), "1" => new("0", true), _ => this with { Negated = !Negated, Boolean = true } };
        internal string Key => Negated ? "not(" + Text + ")" : Text;
    }
    private sealed class State(Value[] slots)
    {
        internal Value[] Slots = slots;
        internal List<Value> Stack = [];
        internal List<string> Events = [];
        internal bool Constrained;
        internal bool Terminal;
        internal Dictionary<string,bool> Nulls = [];
        internal State Fork() => new((Value[])Slots.Clone()) { Stack = [.. Stack], Events = [.. Events], Constrained = Constrained, Nulls = new(Nulls) };
        internal void Branch(Value predicate,bool yes)
        {
            Events.Add((yes?"if(":"unless(")+predicate.Text+")");
            if (predicate.NullOf is { } source) Nulls[source]=yes;
        }
        internal Value Pop()
        {
            var top = Stack[^1];
            Stack.RemoveAt(Stack.Count - 1);
            return top;
        }
        internal Value PushEvent(string op, params IEnumerable<Value> values)
        {
            Events.Add(op + "(" + string.Join(',', values.Select(v => v.Key)) + ")");
            return new("r" + Events.Count);
        }
    }
    private readonly MethodBody body;
    private readonly bool readOnly;
    private readonly bool nonNullable;
    private readonly bool reference;
    private readonly Instruction[] ops;
    private readonly Dictionary<Instruction, int> positions;
    private readonly Dictionary<Instruction, string> identity = [];
    private readonly int argument;
    private readonly int header;
    private readonly int[] live;
    private readonly List<string> paths = [];
    private string[]? names;
    private State? induction;
    private int steps;

    private CilValueSearch(MethodBody body, bool readOnly, bool nonNullable, bool reference, int header, Dictionary<Instruction, int> positions)
    {
        this.body = body;
        this.readOnly = readOnly;
        this.nonNullable = nonNullable;
        this.reference = reference;
        this.header = header;
        this.positions = positions;
        ops = body.Instructions.ToArray();
        argument = body.Variables.Count;
        live = LiveAtHeader();
        var boundaries = new List<int>();
        var bytes = CilBodyFingerprint.Describe(body.Method, body, boundaries);
        foreach (var op in ops.Where(o => o.Operand is MethodReference or TypeReference or string))
        {
            var i = positions[op];
            identity[op] = Convert.ToHexString(SHA256.HashData(bytes.AsSpan(boundaries[i], boundaries[i + 1] - boundaries[i])));
        }
    }

    internal static string[]? Describe(MethodBody body, bool readOnly, bool nonNullable, bool reference=false)
    {
        if (!body.InitLocals || body.HasExceptionHandlers || body.Instructions.Count is < 12 or > 384
            || body.Method is not { IsStatic: false, GenericParameters.Count: 1, Parameters.Count: 1 }
            || body.Method.DeclaringType.FullName != "System.Array"
            || body.Method.Parameters[0].ParameterType != body.Method.GenericParameters[0]
            || body.Variables.Any(v => v.IsPinned || v.VariableType is ByReferenceType or PointerType
                || v.VariableType.MetadataType is MetadataType.IntPtr or MetadataType.UIntPtr or MetadataType.Single or MetadataType.Double)) return null;
        var positions = body.Instructions.Select((op, i) => (op, i)).ToDictionary(x => x.op, x => x.i);
        var backs = body.Instructions.Where(op => op.Operand is Instruction target && positions[target] <= positions[op]).ToArray();
        if (backs is not [{ OpCode.Code: Code.Br, Operand: Instruction head }]) return null;
        var check = new CilValueSearch(body, readOnly, nonNullable, reference, positions[head], positions);
        return check.Run();
    }

    private string[]? Run()
    {
        var start = new State(Enumerable.Repeat(new Value("unset"), argument + 1).ToArray());
        start.Slots[argument] = new("item");
        if (!Trace(0, start, false, false) || induction == null || !Trace(header, induction, true, true)) return null;
        paths.Sort(StringComparer.Ordinal);
        return [.. paths];
    }

    private bool Trace(int index, State s, bool cycle, bool first)
    {
        while ((uint)index < (uint)ops.Length && ++steps <= 8192)
        {
            if (index == header && !first) return Header(s, cycle);
            first = false;
            var op = ops[index++];
            switch (op.OpCode.Code)
            {
                case Code.Nop: break;
                case Code.Br: index = positions[(Instruction)op.Operand]; break;
                case Code.Ldarg_0: s.Stack.Add(new("this")); break;
                case Code.Ldarg when op.Operand == body.Method.Parameters[0]: s.Stack.Add(s.Slots[argument]); break;
                case Code.Ldarga when op.Operand == body.Method.Parameters[0]: s.Stack.Add(new("address", Address: argument)); break;
                case Code.Ldloca: s.Stack.Add(new("address", Address: ((VariableDefinition)op.Operand).Index)); break;
                case Code.Ldloc:
                    {
                        var v = s.Slots[((VariableDefinition)op.Operand).Index];
                        if (v.Text == "unset") return false;
                        s.Stack.Add(v); break;
                    }
                case Code.Stloc:
                    {
                        var v = s.Pop();
                        if (v.Address >= 0) return false;
                        var slot = (VariableDefinition)op.Operand;
                        if (slot.VariableType.MetadataType is MetadataType.SByte or MetadataType.Byte or MetadataType.Int16
                            or MetadataType.UInt16 or MetadataType.Char or MetadataType.Boolean && !(v.Boolean || v.Text is "0" or "1"))
                            v = new("narrow" + slot.VariableType.MetadataType + "(" + v.Key + ")");
                        s.Slots[slot.Index] = v; break;
                    }
                case Code.Ldc_I4: s.Stack.Add(new(((int)op.Operand).ToString(System.Globalization.CultureInfo.InvariantCulture))); break;
                case Code.Ldc_I4_0: s.Stack.Add(new("0")); break;
                case Code.Ldnull: s.Stack.Add(new("null")); break;
                case Code.Initobj when Parameter(op) && s.Pop() is { Address: >= 0 and var a }:
                    s.Slots[a] = new("defaultT"); break;
                case Code.Ldtoken:
                    s.Stack.Add(Parameter(op) ? new("typeT") : s.PushEvent(identity[op])); break;
                case Code.Ldstr: s.Stack.Add(s.PushEvent(identity[op])); break;
                case Code.Box when Parameter(op):
                    {
                        var value = s.Pop();
                        if (value.Address >= 0) return false;
                        if (reference) s.Stack.Add(value);
                        else if (op.Next is { OpCode.Code: Code.Ldnull, Next.OpCode.Code: Code.Ceq })
                            s.Stack.Add(nonNullable ? new("definitelyBoxed") : new("boxForNull(" + value.Key + ")"));
                        else s.Stack.Add(s.PushEvent("boxT", value));
                        break;
                    }
                case Code.Constrained when Parameter(op) && op.Next?.OpCode.Code == Code.Callvirt: s.Constrained = true; break;
                case Code.Call or Code.Callvirt or Code.Newobj:
                    if (!Call(s, op,cycle)) return false;
                    if (s.Terminal) return true;
                    break;
                case Code.Conv_U1 or Code.Conv_U2 or Code.Conv_U4 or Code.Conv_I4 or Code.Conv_U8 or Code.Conv_I8:
                    {
                        var v = s.Pop();
                        if (v.Address >= 0) return false;
                        s.Stack.Add(op.OpCode.Code == Code.Conv_U1 && (v.Boolean || v.Text is "0" or "1") ? v : new(op.OpCode.Name + "(" + v.Key + ")"));
                        break;
                    }
                case Code.Ceq or Code.Cgt or Code.Clt or Code.Add or Code.Sub:
                    {
                        var r = s.Pop(); var l = s.Pop();
                        if (l.Address >= 0 || r.Address >= 0) return false;
                        s.Stack.Add(reference && op.OpCode.Code==Code.Ceq && r.Text=="null" ? NullPredicate(l) :
                            op.OpCode.Code == Code.Ceq && l.Text == "definitelyBoxed" && r.Text == "null" ? new("0", true) :
                            op.OpCode.Code == Code.Ceq && l.Boolean && r.Text == "0" ? l.Not() :
                            new(op.OpCode.Name + "(" + l.Key + "," + r.Key + ")", op.OpCode.Code is Code.Ceq or Code.Cgt or Code.Clt));
                        break;
                    }
                case Code.Brfalse or Code.Brtrue:
                    {
                        var value = s.Pop();
                        var (yes, no) = op.OpCode.Code == Code.Brtrue ? (positions[(Instruction)op.Operand], index) : (index, positions[(Instruction)op.Operand]);
                        if (value.Negated) (yes, no) = (no, yes);
                        if (value.Text is "0" or "1") { index = value.Text == "1" ? yes : no; break; }
                        if (!value.Boolean || s.Stack.Count != 0) return false;
                        if (value.NullOf is { } source && s.Nulls.TryGetValue(source,out var known)) {index=known?yes:no;break;}
                        var alt = s.Fork();
                        s.Branch(value,true);
                        alt.Branch(value,false);
                        return Trace(yes, s, cycle, false) && Trace(no, alt, cycle, false);
                    }
                case Code.Throw or Code.Ret:
                    if (s.Stack.Count != 1 || s.Constrained) return false;
                    s.Events.Add(op.OpCode.Name + "(" + s.Pop().Key + ")");
                    paths.Add((cycle ? "cycle;" : "entry;") + string.Join(';', s.Events));
                    return true;
                default: return false;
            }
        }
        return false;
    }

    private static Value NullPredicate(Value value) => new("isNull("+value.Key+")",true,NullOf:value.Key);

    private bool Call(State s, Instruction op,bool cycle)
    {
        var target = (MethodReference)op.Operand;
        var args = new Value[target.Parameters.Count];
        for (var i = args.Length - 1; i >= 0; i--) args[i] = s.Pop();
        var ctor = op.OpCode.Code == Code.Newobj;
        var self = target.HasThis && !ctor ? s.Pop() : null;
        if (s.Constrained)
        {
            s.Constrained = false;
            if (target.Name != "Equals" || target.DeclaringType.MetadataType != MetadataType.Object
                || target.Parameters is not [{ ParameterType.MetadataType: MetadataType.Object }] || target.ReturnType.MetadataType != MetadataType.Boolean
                || self is not { Address: >= 0 and var a } || args[0].Address >= 0 || s.Slots[a].Text == "unset") return false;
            var source = s.Slots[a];
            // constrained. 对引用实参从槽中取出引用再 callvirt，空接收者在同一调用点抛出默认 NullReferenceException。
            if (reference)
            {
                var guard=NullPredicate(source);
                if (!s.Nulls.TryGetValue(source.Key,out var known))
                {
                    var missing=s.Fork();
                    missing.Branch(guard,true);
                    NullReceiver(missing);
                    s.Branch(guard,false);
                }
                else if (known) {NullReceiver(s);return true;}
            }
            var ret = s.PushEvent(identity[op], source, args[0]) with { Boolean = true };
            if (!readOnly && !reference) s.Slots[a] = new(ret.Text + ".receiver");
            s.Stack.Add(ret);
            return true;
        }
        if (target.DeclaringType.Resolve() == body.Method.DeclaringType && target.Name == "GetGenericValueImpl"
            && target is GenericInstanceMethod generic && generic.GenericArguments is [var t] && IsParameter(t)
            && self is { Address: < 0 } && args is [var index, { Address: >= 0 and var dest }] && index.Address < 0 && dest != argument
            && target.ReturnType.MetadataType == MetadataType.Void)
        {
            var read = s.PushEvent(identity[op], self, index, s.Slots[dest]);
            s.Slots[dest] = read; return true;
        }
        if (self?.Address >= 0 || args.Any(v => v.Address >= 0)) return false;
        if (ctor)
        {
            if (target.Name != ".ctor" || target.DeclaringType.Module != body.Method.Module
                || target.DeclaringType.FullName is not ("System.RankException" or "System.NullReferenceException")) return false;
        }
        else if (target.DeclaringType.Resolve() != body.Method.DeclaringType || self?.Text != "this"
            || target.Name is not ("get_Rank" or "get_Length" or "GetLowerBound") || target.ReturnType.MetadataType != MetadataType.Int32) return false;
        var name=reference && ctor && args.Length==0 && target.DeclaringType.FullName=="System.NullReferenceException" ? "newNullReference" : identity[op];
        var result = s.PushEvent(name, self == null ? args : [self, .. args]);
        if (ctor || target.ReturnType.MetadataType != MetadataType.Void) s.Stack.Add(result);
        return true;

        void NullReceiver(State path)
        {
            var exception=path.PushEvent("newNullReference");
            path.Events.Add("throw("+exception.Key+")");
            paths.Add((cycle?"cycle;":"entry;")+string.Join(';',path.Events));
            path.Terminal=true;
        }
    }

    private bool Header(State state, bool cycle)
    {
        if (state.Stack.Count != 0 || state.Constrained || live.Any(i => state.Slots[i].Text == "unset")) return false;
        if (!cycle)
        {
            // 单一循环入口的活跃槽须能由首轮值分别标识。之后以任意同类型值验证一次回边。
            if (induction != null) return false;
            names = live.Select(i => (i == argument ? body.Method.Parameters[0].ParameterType : body.Variables[i].VariableType).FullName
                + "(" + state.Slots[i].Key + ")").ToArray();
            if (names.Distinct().Count() != names.Length) return false;
            induction = new State(Enumerable.Repeat(new Value("unset"), argument + 1).ToArray());
            for (var i = 0; i < live.Length; i++) induction.Slots[live[i]] = new("head(" + names[i] + ")");
        }
        var outputs = live.Select((slot, i) => names![i] + "=" + state.Slots[slot].Key).Order(StringComparer.Ordinal);
        state.Events.Add("loop(" + string.Join(',', outputs) + ")");
        paths.Add((cycle ? "cycle;" : "entry;") + string.Join(';', state.Events));
        return true;
    }

    private int[] LiveAtHeader()
    {
        var found = new HashSet<int>();
        // 遇到写入前可被读取的局部是本轮输入。initobj 的独占目标可在第一次取地址时重新初始化。
        for (var slot = 0; slot <= argument; slot++)
        {
            object location = slot == argument ? body.Method.Parameters[0] : body.Variables[slot];
            var work = new Stack<int>(); work.Push(header);
            var seen = new HashSet<int>();
            while (work.TryPop(out var i) && i < ops.Length)
            {
                if (!seen.Add(i)) continue;
                var op = ops[i];
                if (op.Operand == location)
                {
                    if (op.OpCode.Code == Code.Stloc || op.OpCode.Code == Code.Ldloca && op.Next?.OpCode.Code == Code.Initobj) continue;
                    found.Add(slot); break;
                }
                if (op.Operand is Instruction to) work.Push(positions[to]);
                if (op.OpCode.FlowControl is not (FlowControl.Branch or FlowControl.Return or FlowControl.Throw)) work.Push(i + 1);
            }
        }
        return found.Order().ToArray();
    }
    private bool IsParameter(object? operand) => operand is GenericParameter { Type: GenericParameterType.Method, Position: 0, Owner: MethodReference owner }
        && owner.Resolve() == body.Method;
    private bool Parameter(Instruction op) => IsParameter(op.Operand);
}
