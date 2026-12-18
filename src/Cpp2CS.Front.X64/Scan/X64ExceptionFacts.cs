using System.Text;
using Cpp2CS.Ir;
using Iced.Intel;

namespace Cpp2CS.Front.X64;

using IcedOpKind = Iced.Intel.OpKind;
using Storage = Cpp2CS.Ir.Storage;

/// <summary>x86_64 ELF（SysV Itanium）全程序异常事实核验（E1、E2）。只增加检查；不改变 helper 分类、异常边或恢复判定。</summary>
public static class X64ExceptionFacts
{
    public const string WrapperName = "22Il2CppExceptionWrapper";
    public const string ThrowWrapperCheck = "eh.E1.throw-wrapper";
    public const string SelectorWrapperCheck = "eh.E2.selector-wrapper";

    public static bool WrapperWithoutDestructor(FactChecks checks) =>
        checks.All.Any(c => c.Name == ThrowWrapperCheck && c.Passed)
        && checks.All.Any(c => c.Name == SelectorWrapperCheck && c.Passed);

    public sealed record ThrowSite(ulong Entry, ulong Site, CodeRegion Region, bool CalledByManaged, bool ThrowHelperPath, ulong? TypeInfo, ulong? Destructor, string? Name);

    /// <summary>逐点核验传给 __cxa_throw 的 rsi（RTTI）与 rdx（析构器），不能以“函数引用过 wrapper 名”替代实参证明。</summary>
    public static ThrowSite[] Throws(X64CodeMap map, X64CodeScan scan, IHelperDirectory helpers)
    {
        var result = new List<ThrowSite>();
        var targets = map.Functions.Where(f => f.Import == "__cxa_throw").Select(f => f.Start).ToHashSet();
        if (map.Image.Exports.TryGetValue("__cxa_throw", out var implementation)) targets.Add(implementation);

        // Raise/Rethrow/Throw 也有只含一次调用的导出/包装；顺着唯一调用走到真正抛出点。
        var paths = new HashSet<ulong>();
        var roots = helpers.Helpers.Values.Where(h => h.Kind is HelperKind.Raise or HelperKind.Rethrow or HelperKind.Throw).Select(h => h.Address).ToList();
        if (map.Image.Exports.TryGetValue("il2cpp_raise_exception", out var raise)) roots.Add(raise);
        foreach (var root in roots)
        {
            var current = root;
            while (paths.Add(current) && map.EntryIndex(current) is var index and >= 0)
            {
                var calls = scan.Of(index).ToArray().Where(r => r.Kind is RefKind.Call or RefKind.TailCall).ToArray();
                if (calls.Length != 1) break;
                current = calls[0].Target;
            }
        }

        for (var i = 0; i < map.Functions.Count; i++)
        {
            var function = map.Functions[i];
            var sites = scan.Of(i).ToArray().Where(r => r.Kind is RefKind.Call or RefKind.TailCall && targets.Contains(r.Target)).Select(r => r.Site).ToHashSet();
            if (sites.Count == 0) continue;

            var bytes = map.Slice(function.Start, function.End);
            if (bytes.IsEmpty) continue;
            var decoded = DecodeAll(bytes, function.Start);
            var leaders = new HashSet<ulong>(function.ExceptionRegions.Where(r => r.LandingPad != 0).Select(r => r.LandingPad));
            foreach (var ins in decoded)
            {
                if (ins.Mnemonic == Mnemonic.Jmp && ins.Op0Kind is IcedOpKind.NearBranch64 or IcedOpKind.NearBranch32 or IcedOpKind.NearBranch16 && function.Contains(ins.NearBranchTarget))
                    leaders.Add(ins.NearBranchTarget);
                else if ((ins.IsJccShortOrNear || ins.Mnemonic is Mnemonic.Jrcxz or Mnemonic.Jecxz) && function.Contains(ins.NearBranchTarget))
                    leaders.Add(ins.NearBranchTarget);
            }

            var registers = new ulong?[16];
            foreach (var ins in decoded)
            {
                var pc = ins.IP;
                if (leaders.Contains(pc)) Array.Clear(registers);
                if (sites.Contains(pc))
                {
                    var typeInfo = registers[X64Registers.Rsi] ?? AcrossBlocks(map, function, decoded, pc, X64Registers.Rsi);
                    var destructor = registers[X64Registers.Rdx] ?? AcrossBlocks(map, function, decoded, pc, X64Registers.Rdx);
                    // 直接调用证据只来自扫描生成的目录。按需识别也能给未被托管代码直接调用的入口分类。
                    result.Add(new(function.Start, pc, function.Region, helpers.Helpers.ContainsKey(function.Start),
                        paths.Contains(function.Start), typeInfo, destructor, typeInfo is { } type ? TypeName(map.Image, type) : null));
                }

                if (ins.Mnemonic is Mnemonic.Nop or Mnemonic.Endbr64) continue;
                if (ins.Mnemonic == Mnemonic.Lea && ins.Op0Kind == IcedOpKind.Register && ins.IsIPRelativeMemoryOperand
                    && X64Registers.TryMap(ins.Op0Register) is { Slot.Bank: Bank.Gpr, BitWidth: 64 } leaDst)
                {
                    registers[leaDst.Slot.Index] = ins.IPRelativeMemoryAddress;
                }
                else if (ins.Mnemonic == Mnemonic.Mov && ins.Op0Kind == IcedOpKind.Register && ins.IsIPRelativeMemoryOperand
                    && X64Registers.TryMap(ins.Op0Register) is { Slot.Bank: Bank.Gpr, BitWidth: 64 } movLoadDst)
                {
                    var slot = ins.IPRelativeMemoryAddress;
                    registers[movLoadDst.Slot.Index] = map.Image.Section(".got")?.Contains(slot) == true
                        ? map.Image.RelocatedPointer(slot)
                        : null;
                }
                else if (ins.Mnemonic == Mnemonic.Xor && ins.Op0Kind == IcedOpKind.Register && ins.Op1Kind == IcedOpKind.Register
                    && ins.Op0Register == ins.Op1Register
                    && X64Registers.TryMap(ins.Op0Register) is { Slot.Bank: Bank.Gpr, BitWidth: 32 or 64 } xorDst)
                {
                    registers[xorDst.Slot.Index] = 0;
                }
                else if (ins.Mnemonic == Mnemonic.Mov && ins.Op0Kind == IcedOpKind.Register
                    && ins.Op1Kind is IcedOpKind.Immediate8 or IcedOpKind.Immediate16 or IcedOpKind.Immediate32 or IcedOpKind.Immediate32to64 or IcedOpKind.Immediate64
                    && X64Registers.TryMap(ins.Op0Register) is { Slot.Bank: Bank.Gpr, BitWidth: 32 or 64 } immDst)
                {
                    registers[immDst.Slot.Index] = ins.Op1Kind switch
                    {
                        IcedOpKind.Immediate64 => ins.Immediate64,
                        IcedOpKind.Immediate32to64 => unchecked((ulong)(long)ins.Immediate32to64),
                        IcedOpKind.Immediate32 => ins.Immediate32,
                        IcedOpKind.Immediate16 => ins.Immediate16,
                        _ => ins.Immediate8,
                    };
                }
                else if (ins.Mnemonic == Mnemonic.Mov && ins.Op0Kind == IcedOpKind.Register && ins.Op1Kind == IcedOpKind.Register
                    && X64Registers.TryMap(ins.Op0Register) is { Slot.Bank: Bank.Gpr, BitWidth: 64 } regDst
                    && X64Registers.TryMap(ins.Op1Register) is { Slot.Bank: Bank.Gpr, BitWidth: 64 } regSrc)
                {
                    registers[regDst.Slot.Index] = registers[regSrc.Slot.Index];
                }
                else if (ins.Mnemonic == Mnemonic.Mov && ins.Op0Kind == IcedOpKind.Memory)
                {
                    // 纯内存写入不改通用寄存器。
                }
                else
                {
                    Array.Clear(registers);
                }
                registers[X64Registers.Rsp] = null;
            }
        }
        return result.ToArray();
    }

    private static List<Instruction> DecodeAll(ReadOnlySpan<byte> bytes, ulong start)
    {
        var list = new List<Instruction>();
        var decoder = Iced.Intel.Decoder.Create(64, new ByteArrayCodeReader(bytes.ToArray()), start);
        var limit = start + (ulong)bytes.Length;
        while (decoder.IP < limit)
        {
            decoder.Decode(out var ins);
            if (ins.IsInvalid || ins.Length == 0) break;
            list.Add(ins);
        }
        return list;
    }

    // 直线证明失败处，沿全部原生前驱（含 LSDA 边）反查同一个常量；未知跳转/写入/入口值一律拒绝。
    private static ulong? AcrossBlocks(X64CodeMap map, CodeFunction function, List<Instruction> instructions, ulong site, int targetRegister)
    {
        var predecessors = new Dictionary<ulong, List<ulong>>();
        var decoded = new Dictionary<ulong, List<Stmt>>();
        void Edge(ulong from, ulong to)
        {
            if (!function.Contains(to)) return;
            if (!predecessors.TryGetValue(to, out var list)) predecessors[to] = list = [];
            list.Add(from);
        }

        foreach (var ins in instructions)
        {
            var pc = ins.IP;
            var statements = new List<Stmt>();
            var len = X64Lifter.Lift(map.Image, pc, statements);
            if (len <= 0) return null;
            decoded[pc] = statements;
            switch (statements.LastOrDefault())
            {
                case IndirectJump or Opaque: return null;
                case Return or Trap: continue;
                case Jump jump: Edge(pc, jump.Target); continue;
                case Branch branch: Edge(pc, branch.Target); Edge(pc, branch.Fallthrough); continue;
            }
            Edge(pc, ins.NextIP);
            if (statements.Any(s => s is Call))
                foreach (var region in function.ExceptionRegions.Where(r => r.Start <= pc && pc < r.End && r.LandingPad != 0))
                    Edge(pc, region.LandingPad);
        }

        static bool IsSysVPreserved(int gpr) => gpr is X64Registers.Rbx or X64Registers.Rbp
            or X64Registers.R12 or X64Registers.R13 or X64Registers.R14 or X64Registers.R15;

        var pending = new Stack<(ulong Pc, int Register, ulong Offset)>();
        pending.Push((site, targetRegister, 0));
        var seen = new HashSet<(ulong, int, ulong)>();
        var constants = new HashSet<ulong>();

        while (pending.TryPop(out var state))
        {
            if (!seen.Add(state)) continue;
            if (seen.Count > 10000 || state.Pc == function.Start || !predecessors.TryGetValue(state.Pc, out var previous)) return null;
            foreach (var pc in previous)
            {
                if (!decoded.TryGetValue(pc, out var statements)) return null;
                if (statements.Any(s => s is Opaque)) return null;
                if (statements.Any(s => s is Call) && !IsSysVPreserved(state.Register)) return null;

                var temps = new Dictionary<Storage, Expr>();
                Expr? assigned = null;
                var writeCount = 0;
                foreach (var stmt in statements)
                {
                    if (stmt is not Assign a) continue;
                    var rhs = temps.Count == 0 ? a.Value : ExprMap.Map(a.Value, e => e is Read r && temps.TryGetValue(r.Storage, out var v) ? v : null);
                    if (a.Target.Bank == Bank.Temp) { temps[a.Target] = rhs; continue; }
                    if (a.Target == Storage.Gpr(state.Register))
                    {
                        assigned = rhs;
                        writeCount++;
                    }
                }
                if (writeCount == 0) { pending.Push((pc, state.Register, state.Offset)); continue; }
                if (writeCount != 1 || assigned is null) return null;

                var value = Fold.Simplify(assigned);
                var offset = state.Offset;
                if (value is Ir.Convert { Kind: ConvKind.ZeroExtend, Operand: Const zeroConst })
                    value = new Const(zeroConst.Value, value.Width);
                if (value is Binary { Op: BinOp.Add, Right: Const add } sum)
                {
                    value = sum.Left;
                    offset = unchecked(offset + add.Value);
                }
                if (value is Load { Width: 64, Address: Const gotSlot }
                    && map.Image.Section(".got")?.Contains(gotSlot.Value) == true
                    && map.Image.RelocatedPointer(gotSlot.Value) is { } ptr)
                {
                    constants.Add(unchecked(ptr + offset));
                }
                else if (value is Const constant)
                {
                    constants.Add(unchecked(constant.Value + offset));
                }
                else if (value is Read { Width: 64, Storage.Bank: Bank.Gpr } read)
                {
                    pending.Push((pc, read.Storage.Index, offset));
                }
                else
                {
                    return null;
                }
            }
        }
        return constants.Count == 1 ? constants.Single() : null;
    }

    public static string? TypeName(ImageDocument image, ulong type)
    {
        if (image.Resolve(type).AvailableBytes < 16 || image.ReadPointer(type + 8) is not { } name) return null;
        var bytes = image.ReadUpTo(name, 256);
        var end = bytes.IndexOf((byte)0);
        return end < 0 ? null : Encoding.UTF8.GetString(bytes[..end]);
    }

    public static bool IsWrapperTypeInfo(ImageDocument image, ulong address)
    {
        if (TypeName(image, address) == WrapperName) return true;
        if (image.Section(".got")?.Contains(address) == true
            && image.RelocatedPointer(address) is { } ptr
            && TypeName(image, ptr) == WrapperName)
            return true;
        return false;
    }

    public static void Check(FactChecks checks, X64CodeMap map, X64CodeScan scan, IHelperDirectory helpers)
    {
        var throws = Throws(map, scan, helpers);
        var relevant = throws.Where(s => s.Region == CodeRegion.Managed || s.CalledByManaged || s.ThrowHelperPath).ToArray();
        var errors = relevant.Where(s => s.Name != WrapperName || s.Destructor != 0)
            .Select(s => $"0x{s.Entry:x}@0x{s.Site:x} rsi=0x{s.TypeInfo:x} destructor=0x{s.Destructor:x} RTTI={s.Name ?? "未解析"}").ToList();
        if (relevant.Length == 0) errors.Add("没有找到托管 __cxa_throw 见证");
        checks.Add(ThrowWrapperCheck, "Error", relevant.Length, errors,
            $"全映像 __cxa_throw {throws.Length} 处；托管直接抛出 {relevant.Count(s => s.Region == CodeRegion.Managed)} 处；" +
            $"抛出 helper 终端 {relevant.Count(s => s.Region != CodeRegion.Managed)} 处（含 Raise/Rethrow 唯一调用包装链）。逐点核验 rsi 的 RTTI 名为 {WrapperName}，rdx 析构器为空；不证明任意原生服务不会抛出外来异常。");

        var typed = new List<string>();
        long total = 0, cleanup = 0, catchAll = 0;
        foreach (var function in map.Functions.Where(f => f.Region == CodeRegion.Managed))
            foreach (var region in function.ExceptionRegions.Where(r => r.LandingPad != 0))
            {
                if (region.Actions.Length == 0) cleanup++;
                foreach (var action in region.Actions)
                {
                    if (action.Filter == 0) { cleanup++; continue; }
                    total++;
                    if (action.Filter < 0) { typed.Add($"0x{function.Start:x}: filter {action.Filter}"); continue; }
                    var slot = action.TypeInfo;
                    if (slot == 0)
                    {
                        catchAll++;
                        if (action.Filter != 2) typed.Add($"0x{function.Start:x}: catch-all 占用序号 {action.Filter}，预期 wrapper 为 1、catch-all 为 2");
                        continue;
                    }
                    // indirect 类型表必须由加载器重定位证明槽位内容；direct 类型表直接指向类型信息。
                    var indirect = (action.TypeEncoding & 0x80) != 0;
                    var type = slot is > 0
                        ? (indirect ? map.Image.RelocatedPointer(slot.Value) : slot.Value)
                        : null;
                    if (action.Filter != 1 || type is null || TypeName(map.Image, type.Value) != WrapperName)
                        typed.Add($"0x{function.Start:x}@0x{region.LandingPad:x} filter={action.Filter} slot=0x{slot:x} type=0x{type:x}");
                }
            }
        if (total == 0) typed.Add("没有找到托管 LSDA 类型见证");
        checks.Add(SelectorWrapperCheck, "Error", total, typed,
            $"全托管 LSDA 正类型 action（按 call-site 计）；非空类型槽的序号必须为 1，解析后的 RTTI 名必须为 {WrapperName}。" +
            $"cleanup {cleanup} 条；catch-all {catchAll} 条另计，不冒充 wrapper catch。");
    }

    public static bool IsWrapperTypeInfoPe64(ImageDocument image, ulong address) =>
        WindowsExceptionTable.IsWrapperThrowInfo(image, address)
        || (image.SectionAt(address) is { Executable: false }
            && WindowsExceptionTable.ReadTypeDescriptorName(image, address) == WindowsExceptionTable.WrapperTypeName);

    /// <summary>PE64（MSVC FH4）全程序异常事实核验：逐点核验 _CxxThrowException 的 ThrowInfo 与托管 FH4 handler 类型。</summary>
    public static void CheckPe64(FactChecks checks, X64CodeMap map, X64CodeScan scan, IHelperDirectory helpers, WindowsExceptionTable? table = null)
    {
        table ??= WindowsExceptionTable.Read(map.Image);
        var targets = new HashSet<ulong>();
        foreach (var f in map.Functions.Where(f => StripAt(f.Import) == "_CxxThrowException")) targets.Add(f.Start);
        foreach (var h in helpers.Helpers.Values.Where(h => h.Kind == HelperKind.Import && StripAt(h.Detail) == "_CxxThrowException"))
            targets.Add(h.Address);
        foreach (var (addr, syms) in map.Image.DebugFunctionSymbols)
            if (syms.Any(s => s.QualifiedName == "_CxxThrowException" || s.RawName == "_CxxThrowException"))
                targets.Add(addr);

        var paths = new HashSet<ulong>();
        var roots = helpers.Helpers.Values.Where(h => h.Kind is HelperKind.Raise or HelperKind.Rethrow or HelperKind.Throw).Select(h => h.Address).ToList();
        if (map.Image.Exports.TryGetValue("il2cpp_raise_exception", out var raise)) roots.Add(raise);
        foreach (var root in roots)
        {
            var current = root;
            while (paths.Add(current) && map.EntryIndex(current) is var index and >= 0)
            {
                var calls = scan.Of(index).ToArray().Where(r => r.Kind is RefKind.Call or RefKind.TailCall).ToArray();
                if (calls.Length != 1) break;
                current = calls[0].Target;
            }
        }
        var managedFunclets = new HashSet<ulong>();
        foreach (var function in map.Functions.Where(f => f.Region == CodeRegion.Managed))
        {
            if (table.RootsByStart.TryGetValue(function.Start, out var rootFn) && rootFn.HandlerKind == WindowsHandlerKind.Fh4 && rootFn.Fh4 is { } fh4)
                foreach (var tb in fh4.Tries)
                    foreach (var h in tb.Handlers)
                        managedFunclets.Add(h.EntryVa);
        }

        var throwErrors = new List<string>();
        var throwSites = 0;
        var relevantThrowSites = 0;
        for (var i = 0; i < map.Functions.Count; i++)
        {
            var function = map.Functions[i];
            var sites = scan.Of(i).ToArray().Where(r => r.Kind is RefKind.Call or RefKind.TailCall && targets.Contains(r.Target)).Select(r => r.Site).ToHashSet();
            if (sites.Count == 0) continue;

            var bytes = map.Slice(function.Start, function.End);
            if (bytes.IsEmpty) continue;
            var decoded = DecodeAll(bytes, function.Start);
            var leaders = new HashSet<ulong>();
            foreach (var ins in decoded)
            {
                if (ins.Mnemonic == Mnemonic.Jmp && ins.Op0Kind is IcedOpKind.NearBranch64 or IcedOpKind.NearBranch32 or IcedOpKind.NearBranch16 && function.Contains(ins.NearBranchTarget))
                    leaders.Add(ins.NearBranchTarget);
                else if ((ins.IsJccShortOrNear || ins.Mnemonic is Mnemonic.Jrcxz or Mnemonic.Jecxz) && function.Contains(ins.NearBranchTarget))
                    leaders.Add(ins.NearBranchTarget);
            }

            var registers = new ulong?[16];
            foreach (var ins in decoded)
            {
                var pc = ins.IP;
                if (leaders.Contains(pc)) Array.Clear(registers);
                if (sites.Contains(pc))
                {
                    throwSites++;
                    var relevant = function.Region == CodeRegion.Managed || helpers.Helpers.ContainsKey(function.Start)
                        || paths.Contains(function.Start) || managedFunclets.Contains(function.Start);
                    if (relevant)
                    {
                        relevantThrowSites++;
                        var pObj = registers[X64Registers.Rcx] ?? AcrossBlocks(map, function, decoded, pc, X64Registers.Rcx);
                        var pThrowInfo = registers[X64Registers.Rdx] ?? AcrossBlocks(map, function, decoded, pc, X64Registers.Rdx);
                        var isEmptyRethrow = pObj == 0 && pThrowInfo == 0;
                        if (!isEmptyRethrow && (pThrowInfo is not { } ti || !WindowsExceptionTable.IsWrapperThrowInfo(map.Image, ti)))
                            throwErrors.Add($"0x{function.Start:x}@0x{pc:x} rcx=0x{pObj:x} rdx=0x{pThrowInfo:x}");
                    }
                }
                UpdateRegisterConst(map.Image, ins, registers, gotSectionName: null);
            }
        }
        if (relevantThrowSites == 0) throwErrors.Add("没有找到托管 _CxxThrowException 见证");
        checks.Add(ThrowWrapperCheck, "Error", relevantThrowSites, throwErrors,
            $"全映像 _CxxThrowException {throwSites} 处；托管与抛出路径 {relevantThrowSites} 处。逐点核验 rdx 的 ThrowInfo 无析构且仅含 8 字节 {WindowsExceptionTable.WrapperTypeName}（或空再抛）。");

        var handlerErrors = new List<string>();
        long totalTyped = 0, catchAll = 0;
        foreach (var function in map.Functions.Where(f => f.Region == CodeRegion.Managed))
        {
            if (!table.RootsByStart.TryGetValue(function.Start, out var rootFn) || rootFn.HandlerKind != WindowsHandlerKind.Fh4 || rootFn.Fh4 is not { } fh4)
                continue;
            foreach (var tb in fh4.Tries)
                foreach (var h in tb.Handlers)
                {
                    if (h.IsCatchAll) { catchAll++; continue; }
                    totalTyped++;
                    if (h.TypeName != WindowsExceptionTable.WrapperTypeName)
                        handlerErrors.Add($"0x{function.Start:x}@{h.EntryVa:x} type={h.TypeName ?? "未解析"}");
                }
        }
        if (totalTyped == 0) handlerErrors.Add("没有找到托管 FH4 类型见证");
        checks.Add(SelectorWrapperCheck, "Error", totalTyped, handlerErrors,
            $"全托管 FH4 类型处理体；全部类型化描述符必须为 {WindowsExceptionTable.WrapperTypeName}。catch-all {catchAll} 条另计。");
    }

    private static string? StripAt(string? name)
    {
        if (name is null) return null;
        var at = name.IndexOf('@');
        return at > 0 ? name[..at] : name;
    }

    private static void UpdateRegisterConst(ImageDocument image, Instruction ins, ulong?[] registers, string? gotSectionName)
    {
        if (ins.Mnemonic is Mnemonic.Nop or Mnemonic.Endbr64) return;
        if (ins.Mnemonic == Mnemonic.Lea && ins.Op0Kind == IcedOpKind.Register && ins.IsIPRelativeMemoryOperand
            && X64Registers.TryMap(ins.Op0Register) is { Slot.Bank: Bank.Gpr, BitWidth: 64 } leaDst)
        {
            registers[leaDst.Slot.Index] = ins.IPRelativeMemoryAddress;
        }
        else if (ins.Mnemonic == Mnemonic.Mov && ins.Op0Kind == IcedOpKind.Register && ins.IsIPRelativeMemoryOperand
            && X64Registers.TryMap(ins.Op0Register) is { Slot.Bank: Bank.Gpr, BitWidth: 64 } movLoadDst)
        {
            var slot = ins.IPRelativeMemoryAddress;
            registers[movLoadDst.Slot.Index] = gotSectionName is not null && image.Section(gotSectionName)?.Contains(slot) == true
                ? image.RelocatedPointer(slot)
                : null;
        }
        else if (ins.Mnemonic == Mnemonic.Xor && ins.Op0Kind == IcedOpKind.Register && ins.Op1Kind == IcedOpKind.Register
            && ins.Op0Register == ins.Op1Register
            && X64Registers.TryMap(ins.Op0Register) is { Slot.Bank: Bank.Gpr, BitWidth: 32 or 64 } xorDst)
        {
            registers[xorDst.Slot.Index] = 0;
        }
        else if (ins.Mnemonic == Mnemonic.Mov && ins.Op0Kind == IcedOpKind.Register
            && ins.Op1Kind is IcedOpKind.Immediate8 or IcedOpKind.Immediate16 or IcedOpKind.Immediate32 or IcedOpKind.Immediate32to64 or IcedOpKind.Immediate64
            && X64Registers.TryMap(ins.Op0Register) is { Slot.Bank: Bank.Gpr, BitWidth: 32 or 64 } immDst)
        {
            registers[immDst.Slot.Index] = ins.Op1Kind switch
            {
                IcedOpKind.Immediate64 => ins.Immediate64,
                IcedOpKind.Immediate32to64 => unchecked((ulong)(long)ins.Immediate32to64),
                IcedOpKind.Immediate32 => ins.Immediate32,
                IcedOpKind.Immediate16 => ins.Immediate16,
                _ => ins.Immediate8,
            };
        }
        else if (ins.Mnemonic == Mnemonic.Mov && ins.Op0Kind == IcedOpKind.Register && ins.Op1Kind == IcedOpKind.Register
            && X64Registers.TryMap(ins.Op0Register) is { Slot.Bank: Bank.Gpr, BitWidth: 64 } regDst
            && X64Registers.TryMap(ins.Op1Register) is { Slot.Bank: Bank.Gpr, BitWidth: 64 } regSrc)
        {
            registers[regDst.Slot.Index] = registers[regSrc.Slot.Index];
        }
        else if (ins.Mnemonic == Mnemonic.Mov && ins.Op0Kind == IcedOpKind.Memory)
        {
            // 纯内存写入不改通用寄存器。
        }
        else
        {
            Array.Clear(registers);
        }
        registers[X64Registers.Rsp] = null;
    }
}
