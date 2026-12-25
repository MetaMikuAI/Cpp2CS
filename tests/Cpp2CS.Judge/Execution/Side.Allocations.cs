using System.Buffers.Binary;
using Cpp2CS.Model;

namespace Cpp2CS.Judge.Execution;

/// <summary>
/// newobj 的分配。对象在第一次可观察地使用之前，它的分配与别的行为没有先后：原生先分配、后求值实参，构造函数内联之后，
/// 里面的分配、屏障和调用也都落在外层对象露出去之前。事件与初始写入先暂挂，用到时再提交；两侧共用这一套判据。
/// </summary>
internal abstract partial class Side
{
    private sealed record PendingNew(ulong Address, int Size, TypeRef Type, List<(ulong Address, byte Value)> InitialWrites,
        string? CctorEvent, List<(ulong Address, byte Value)> CctorWrites);

    /// <summary>已分配但尚未提交 new 事件的对象，按分配顺序排列。异常对象不在其中，它的分配不产生事件。</summary>
    private readonly List<PendingNew> pendingNews = [];

    /// <summary>newobj：分配对象，类初始化随分配触发。内存立即就绪，事件推迟到第一次可观察的使用。</summary>
    public ulong NewObject(TypeRef type, int size, bool initializes)
    {
        if (IsException(type))
        {
            var exception = New(type, size);
            if (initializes) RunClassConstructor(type);
            return exception;
        }
        var initial = new List<(ulong Address, byte Value)>();
        var address = NewPending(type, size, initial);
        var (cctorEvent, cctorWrites) = initializes ? TriggerPendingClassConstructor(type) : (null, []);
        pendingNews.Add(new(address, size, type, initial, cctorEvent, cctorWrites));
        return address;
    }

    /// <summary>
    /// 分配非异常堆对象但不记事件也不写入写入日志：事件与初始零填充、写 klass 的日志条目暂挂。
    /// </summary>
    private ulong NewPending(TypeRef type, int size, List<(ulong Address, byte Value)> initial)
    {
        heapTop = (heapTop + 15) & ~15UL;
        var address = heapTop;
        heapTop += (ulong)size;
        if (heapTop > World.HeapBase + World.HeapSize) throw new Unsupported("堆已满");
        World.RegisterObject(address, type);
        Store(address, new byte[size]);
        for (var i = 0; i < size; i++)
            if (World.Observable(address + (ulong)i)) initial.Add((address + (ulong)i, 0));
        Span<byte> klass = stackalloc byte[8];
        BinaryPrimitives.WriteUInt64LittleEndian(klass, World.Klass(type));
        Store(address + RuntimeLayout.ObjectKlass, klass);
        for (var i = 0; i < klass.Length; i++)
            if (World.Observable(address + RuntimeLayout.ObjectKlass + (ulong)i))
                initial.Add((address + RuntimeLayout.ObjectKlass + (ulong)i, klass[i]));
        return address;
    }

    /// <summary>
    /// 立即完成类初始化状态转换但不记日志与事件：类初始化的观察事件与标志写入随挂起的分配一起提交。
    /// 类已经初始化时不返回事件。
    /// </summary>
    private (string? Event, List<(ulong Address, byte Value)> Writes) TriggerPendingClassConstructor(TypeRef type)
    {
        if (!World.Uninitialized(type) || !initialized.Add(type)) return (null, []);
        var klass = World.Klass(type);
        var writes = new List<(ulong Address, byte Value)>();
        void SilentWrite(ulong address)
        {
            Span<byte> bytes = stackalloc byte[4];
            BinaryPrimitives.WriteUInt32LittleEndian(bytes, 1);
            Store(address, bytes);
            for (var i = 0; i < bytes.Length; i++)
                if (World.Observable(address + (ulong)i)) writes.Add((address + (ulong)i, bytes[i]));
        }
        SilentWrite(klass + World.Index.Offsets.ClassCctorStarted);
        SilentWrite(klass + World.Index.Offsets.ClassCctorFinished);
        return ($"cctor {type}", writes);
    }

    private void Commit(PendingNew pending)
    {
        void Append(IReadOnlyList<(ulong Address, byte Value)> entries)
        {
            foreach (var (address, value) in entries)
            {
                if (!World.Observable(address)) continue;
                written[address] = value;
                if (log.Count >= LogLimit) throw new Unsupported("写入记录超过上限");
                log.Add((address, value));
            }
        }
        pendingNews.Remove(pending);
        Append(pending.InitialWrites);
        Event($"new {pending.Type}");
        if (pending.CctorEvent is null) return;
        Event(pending.CctorEvent);
        Append(pending.CctorWrites);
    }

    /// <summary>值是这个对象的地址，或落在它里面。</summary>
    internal static bool Within(ulong value, ulong address, int size) => value - address < (ulong)size;

    private static bool Mentions(ReadOnlySpan<byte> bytes, PendingNew pending)
    {
        for (var i = 0; i + 8 <= bytes.Length; i++)
            if (Within(BinaryPrimitives.ReadUInt64LittleEndian(bytes.Slice(i, 8)), pending.Address, pending.Size)) return true;
        return false;
    }

    /// <summary>写入对象的内存，或把它的地址写入可观察内存。</summary>
    protected void CommitForWrite(ulong address, ReadOnlySpan<byte> bytes)
    {
        if (pendingNews.Count == 0) return;
        foreach (var pending in pendingNews.ToArray())
        {
            var overlaps = address < pending.Address + (ulong)pending.Size && address + (ulong)bytes.Length > pending.Address;
            var observable = World.Observable(address) || World.Observable(address + (ulong)Math.Max(0, bytes.Length - 1));
            if (overlaps || observable && Mentions(bytes, pending)) Commit(pending);
        }
    }

    /// <summary>作为调用的实参交出去：实参的字节、按引用传的地址指着它，或指着的内容里有它。</summary>
    public void CommitForCall(IReadOnlyList<byte[]> rawArguments, IReadOnlyList<ulong> addresses)
    {
        if (pendingNews.Count == 0) return;
        foreach (var pending in pendingNews.ToArray())
            if (rawArguments.Any(bytes => Mentions(bytes, pending)) || addresses.Any(value => Within(value, pending.Address, pending.Size))) Commit(pending);
    }

    /// <summary>被测方法正常返回：一直没有用到的分配也是它的行为。</summary>
    protected void CommitAll()
    {
        foreach (var pending in pendingNews.ToArray()) Commit(pending);
    }

    /// <summary>异常离开被测方法：抛出的就是它时提交，其余没有用到的按放弃的未构造对象丢弃。</summary>
    private void CommitForThrow(ulong value)
    {
        foreach (var pending in pendingNews.ToArray())
            if (Within(value, pending.Address, pending.Size)) Commit(pending);
        pendingNews.Clear();
    }
}
