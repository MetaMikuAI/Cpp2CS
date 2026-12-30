#nullable enable
using System;
using System.Collections.Generic;
using System.IO;
using System.Linq;
using Cpp2CS.Facts;
using Cpp2CS.Image;
using Cpp2CS.Model;
using Cpp2CS.Runtime;

namespace Cpp2CS.Input
{
    /// <summary>从映像读取 CodeRegistration / MetadataRegistration 中的代码入口表。结构由 <see cref="Il2CppFormat"/> 给出，指针都经加载器重定位。</summary>
    public sealed class RegistrationReader
    {
        private readonly ImageDocument image;
        private readonly ProgramModel model;
        private readonly Il2CppFormat format;
        private readonly RuntimeTables runtime;
        private readonly List<string> problems = new();

        private RegistrationReader(ProgramModel model, RuntimeTables runtime, Il2CppFormat format)
        {
            image = model.Image;
            this.model = model;
            this.runtime = runtime;
            this.format = format;
        }

        public static (Registrations Registrations, IReadOnlyList<string> Problems) Read(ProgramModel model, ModelBuilder builder)
        {
            var reader = new RegistrationReader(model, builder.Runtime, builder.Formats[0]);
            return (reader.Build(builder.CodeRegistration, builder.MetadataRegistration), reader.problems);
        }

        private ulong Pointer(ulong address) => runtime.Pointer(address);
        private uint U32(ulong address) => image.ReadU32(address);
        private int I32(ulong address) => image.ReadI32(address);

        private Registrations Build(ulong code, ulong meta)
        {
            var entries = new List<CodeEntry>();
            void Add(ulong address, EntryKind kind, MethodRef? method, int index, string? detail)
            {
                if (address == 0) return;
                if (!image.IsExecutable(address)) { problems.Add($"{kind} #{index} 指向非代码地址 0x{address:x}"); return; }
                entries.Add(new CodeEntry(address, kind, method, index, detail));
            }

            var typePointers = runtime.TypePointers();
            if (typePointers.Length != model.RuntimeTypes.Count)
                throw new InvalidDataException($"types 数量 {typePointers.Length} 与模型 {model.RuntimeTypes.Count} 不一致");
            var typeIndex = new Dictionary<ulong, int>(typePointers.Length);
            for (var i = 0; i < typePointers.Length; i++) typeIndex.TryAdd(typePointers[i], i);

            // 非泛型方法、this 调整桩、反向 P/Invoke、模块初始化、RGCTX：逐个 CodeGenModule
            var byImage = model.Assemblies.ToDictionary(a => a.Name, a => a.Types.SelectMany(t => t.Methods).ToDictionary(m => m.Token));
            var invokerOf = new Dictionary<MethodDef, int>();
            var rgctx = new Dictionary<(string, uint), RgctxEntry[]>();
            var reverseWrappers = runtime.CodeArray("CodeReversePInvoke", "CodeReversePInvokeCount");
            foreach (var module in runtime.CodeArray("CodeModules", "CodeModuleCount"))
            {
                var name = runtime.CString(Pointer(module + (ulong)format.Offset("ModuleName")));
                if (!byImage.TryGetValue(name, out var tokens)) throw new InvalidDataException($"CodeGenModule {name} 没有对应的程序集");
                var methods = runtime.Array(module, "ModuleMethods", "ModuleMethodCount");
                var invokerIndices = Pointer(module + (ulong)format.Offset("ModuleInvokerIndices"));
                for (var rid = 1u; rid <= methods.Length; rid++)
                {
                    var token = 0x06000000u | rid;
                    if (!tokens.TryGetValue(token, out var method)) { if (methods[rid - 1] != 0) problems.Add($"{name} 方法令牌 0x{token:x8} 有代码但没有定义"); continue; }
                    Add(methods[rid - 1], EntryKind.Method, new MethodRef(method, [], []), (int)rid - 1, name);
                    if (invokerIndices != 0) invokerOf[method] = I32(invokerIndices + (rid - 1) * 4);
                    if (method.Address != methods[rid - 1]) problems.Add($"{method} 的 Address 0x{method.Address:x} 与 methodPointers 0x{methods[rid - 1]:x} 不一致");
                }
                var adjustors = runtime.Table(module, "ModuleAdjustors", "ModuleAdjustorCount");
                for (var i = 0u; i < adjustors.Count; i++)
                {
                    var pair = adjustors.Start + i * (ulong)format.Offset("AdjustorPairSize");
                    var token = U32(pair);
                    if (!tokens.TryGetValue(token, out var method)) { problems.Add($"{name} adjustor 令牌 0x{token:x8} 没有定义"); continue; }
                    Add(Pointer(pair + 8), EntryKind.AdjustorThunk, new MethodRef(method, [], []), (int)i, name);
                }
                var tuples = runtime.Table(module, "ModuleReversePInvokeIndices", "ModuleReversePInvokeCount");
                for (var i = 0u; i < tuples.Count; i++)
                {
                    var tuple = tuples.Start + i * (ulong)format.Offset("ReversePInvokeTupleSize");
                    var token = U32(tuple);
                    var index = I32(tuple + 4);
                    var generic = I32(tuple + (ulong)format.Offset("ReversePInvokeTupleGenericMethod"));
                    // 不是泛型的方法那个序号填的是 0，不是第 0 个泛型实例：实例的定义就是令牌说的方法时才用它。
                    MethodRef? method = !tokens.TryGetValue(token, out var def) ? null
                        : generic >= 0 && generic < model.MethodSpecs.Count && model.MethodSpecs[generic].Method == def ? model.MethodSpecs[generic] : new MethodRef(def, [], []);
                    if (index < 0 || index >= reverseWrappers.Length) { problems.Add($"{name} 反向 P/Invoke 序号越界 {index}"); continue; }
                    Add(reverseWrappers[index], EntryKind.ReversePInvoke, method, index, name);
                }
                Add(Pointer(module + (ulong)format.Offset("ModuleInitializer")), EntryKind.ModuleInitializer, null, 0, name);
                ReadRgctx(name, module, rgctx);
            }

            // 泛型方法实例与泛型 this 调整桩
            var genericPointers = runtime.CodeArray("CodeGenericMethods", "CodeGenericMethodCount");
            var genericAdjustors = runtime.Field(code, "CodeGenericAdjustors") is { } thunks ? Pointer(thunks) : 0;
            foreach (var (i, (spec, methodIndex, adjustorIndex)) in runtime.GenericMethods().Index())
            {
                if (spec < 0 || spec >= model.MethodSpecs.Count || methodIndex < 0 || methodIndex >= genericPointers.Length)
                { problems.Add($"genericMethodTable[{i}] 序号越界：spec {spec}, method {methodIndex}"); continue; }
                Add(genericPointers[methodIndex], EntryKind.GenericMethod, model.MethodSpecs[spec], methodIndex, null);
                if (adjustorIndex >= 0 && genericAdjustors != 0)
                    Add(Pointer(genericAdjustors + (ulong)adjustorIndex * 8), EntryKind.GenericAdjustorThunk, model.MethodSpecs[spec], adjustorIndex, null);
            }

            var invokers = runtime.CodeArray("CodeInvokers", "CodeInvokerCount");
            for (var i = 0; i < invokers.Length; i++) Add(invokers[i], EntryKind.Invoker, null, i, null);
            foreach (var (table, kind) in new[] { ("CodeUnresolvedVirtual", EntryKind.UnresolvedVirtualCall), ("CodeUnresolvedInstance", EntryKind.UnresolvedInstanceCall), ("CodeUnresolvedStatic", EntryKind.UnresolvedStaticCall) })
            {
                var pointers = runtime.CodeArray(table, "CodeUnresolvedCount");
                for (var i = 0; i < pointers.Length; i++) Add(pointers[i], kind, null, i, null);
            }
            var interop = runtime.Table(code, "CodeInterop", "CodeInteropCount");
            for (var i = 0u; i < interop.Count; i++)
            {
                var row = interop.Start + i * (ulong)format.Offset("InteropSize");
                var type = Pointer(row + (ulong)format.Offset("InteropType"));
                var detail = typeIndex.TryGetValue(type, out var t) ? model.RuntimeTypes[t].ToString() : $"type@0x{type:x}";
                Add(Pointer(row), EntryKind.DelegatePInvokeWrapper, null, (int)i, detail);
                Add(Pointer(row + 8), EntryKind.MarshalToNative, null, (int)i, detail);
                Add(Pointer(row + 16), EntryKind.MarshalFromNative, null, (int)i, detail);
                Add(Pointer(row + 24), EntryKind.MarshalCleanup, null, (int)i, detail);
                Add(Pointer(row + 32), EntryKind.CreateCcw, null, (int)i, detail);
            }

            return new Registrations
            {
                CodeRegistration = code,
                MetadataRegistration = meta,
                Entries = entries,
                ByAddress = entries.GroupBy(e => e.Address).ToDictionary(g => g.Key, g => g.ToArray()),
                Rgctx = rgctx,
                MetadataUsageSlots = runtime.MetadataArray("RegistrationUsages", "RegistrationUsageCount"),
                TypePointers = typeIndex,
                InvokerOf = invokerOf,
            };
        }

        /// <summary>
        /// Il2CppRGCTXDefinition { type; data }，data 是指向只读区中定义数据的指针，更早的版本直接写在 data 里：
        /// TYPE/CLASS/ARRAY 为 int32 类型表序号，METHOD 为 int32 methodSpec 序号，
        /// CONSTRAINED 为 Il2CppRGCTXConstrainedData { int32 typeIndex; uint32 encodedMethodIndex }。
        /// </summary>
        private void ReadRgctx(string name, ulong module, Dictionary<(string, uint), RgctxEntry[]> rgctx)
        {
            var ranges = runtime.Table(module, "ModuleRgctxRanges", "ModuleRgctxRangeCount");
            var (definitions, count) = runtime.Table(module, "ModuleRgctxs", "ModuleRgctxCount");
            var size = (ulong)format.Offset("RgctxSize");
            var dataOffset = (ulong)format.Offset("RgctxData");
            var indirect = format.Offset("RgctxIndirect") != 0;
            for (var r = 0u; r < ranges.Count; r++)
            {
                var pair = ranges.Start + r * (ulong)format.Offset("TokenRangeSize");
                var token = U32(pair);
                var start = I32(pair + 4);
                var length = I32(pair + 8);
                if (start < 0 || length < 0 || (long)start + length > count) { problems.Add($"{name} RGCTX 区间越界 0x{token:x8}"); continue; }
                var list = new RgctxEntry[length];
                for (var k = 0; k < length; k++)
                {
                    var def = definitions + (ulong)(start + k) * size;
                    var kind = (RgctxKind)U32(def);
                    var data = indirect ? Pointer(def + dataOffset) : def + dataOffset;
                    object? value = null;
                    switch (kind)
                    {
                        case RgctxKind.Type or RgctxKind.Class or RgctxKind.Array:
                            var t = I32(data);
                            if (t >= 0 && t < model.RuntimeTypes.Count) value = model.RuntimeTypes[t];
                            else problems.Add($"{name} 0x{token:x8} RGCTX[{k}] {kind} 类型序号越界 {t}");
                            break;
                        case RgctxKind.Method:
                            var m = I32(data);
                            if (m >= 0 && m < model.MethodSpecs.Count) value = model.MethodSpecs[m];
                            else problems.Add($"{name} 0x{token:x8} RGCTX[{k}] methodSpec 序号越界 {m}");
                            break;
                        case RgctxKind.Constrained:
                            var constrainedType = I32(data);
                            var encoded = U32(data + 4);
                            var method = model.DecodeToken(encoded >> 29, (encoded & 0x1FFFFFFF) >> 1)?.Value as MethodRef;
                            if (constrainedType < 0 || constrainedType >= model.RuntimeTypes.Count || method is null)
                                problems.Add($"{name} 0x{token:x8} RGCTX[{k}] Constrained 无法解析 ({constrainedType}, 0x{encoded:x})");
                            else value = (model.RuntimeTypes[constrainedType], method);
                            break;
                        default:
                            problems.Add($"{name} 0x{token:x8} RGCTX[{k}] 未知种类 {(int)kind}");
                            break;
                    }
                    list[k] = new RgctxEntry(kind, value);
                }
                if (!rgctx.TryAdd((name, token), list)) problems.Add($"{name} RGCTX 令牌 0x{token:x8} 重复");
            }
        }
    }
}
