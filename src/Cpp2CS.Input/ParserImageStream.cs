#nullable enable
using System;
using System.IO;

namespace Cpp2CS.Input;

/// <summary>解析器使用的定长可写视图。未写的页直接读取已载入的文件快照。</summary>
internal sealed class ParserImageStream(ReadOnlyMemory<byte> image) : Stream
{
    private const int PageSize = 4096;
    private ReadOnlyMemory<byte> source = image;
    private byte[]?[]? pages;
    private int position;
    private bool closed;

    public override bool CanRead => !closed;
    public override bool CanSeek => !closed;
    public override bool CanWrite => !closed;
    public override long Length { get { EnsureOpen(); return source.Length; } }
    public override long Position
    {
        get { EnsureOpen(); return position; }
        set
        {
            EnsureOpen();
            if (value is < 0 or > int.MaxValue) throw new ArgumentOutOfRangeException(nameof(value));
            position = (int)value;
        }
    }

    private void EnsureOpen() => ObjectDisposedException.ThrowIf(closed, this);
    public override void Flush() { }
    public override long Seek(long offset, SeekOrigin origin)
    {
        EnsureOpen();
        var start = origin switch
        {
            SeekOrigin.Begin => 0L, SeekOrigin.Current => position, SeekOrigin.End => source.Length,
            _ => throw new ArgumentOutOfRangeException(nameof(origin)),
        };
        if (offset < -start) throw new IOException("不能定位到映像起点之前");
        return Position = checked(start + offset);
    }

    public override int Read(byte[] buffer, int offset, int count) => Read(buffer.AsSpan(offset, count));
    public override int Read(Span<byte> buffer)
    {
        EnsureOpen();
        if (position >= source.Length) return 0;
        var count = Math.Min(buffer.Length, source.Length - position);
        if (pages is null)
        {
            source.Span.Slice(position, count).CopyTo(buffer);
            position += count;
            return count;
        }
        buffer = buffer[..count];
        while (!buffer.IsEmpty)
        {
            var offset = position % PageSize;
            var chunk = Math.Min(buffer.Length, PageSize - offset);
            if (pages[position / PageSize] is { } page) page.AsSpan(offset, chunk).CopyTo(buffer);
            else source.Span.Slice(position, chunk).CopyTo(buffer);
            buffer = buffer[chunk..];
            position += chunk;
        }
        return count;
    }

    public override int ReadByte()
    {
        EnsureOpen();
        if (position >= source.Length) return -1;
        var at = position++;
        return pages?[at / PageSize] is { } page ? page[at % PageSize] : source.Span[at];
    }

    public override void Write(byte[] buffer, int offset, int count) => Write(buffer.AsSpan(offset, count));
    public override void WriteByte(byte value) => Write(stackalloc byte[] { value });
    public override void Write(ReadOnlySpan<byte> buffer)
    {
        EnsureOpen();
        if (buffer.Length > source.Length - position) throw new NotSupportedException("解析视图不能扩长");
        while (!buffer.IsEmpty)
        {
            var index = position / PageSize;
            var offset = position % PageSize;
            var chunk = buffer[..Math.Min(buffer.Length, PageSize - offset)];
            var page = pages?[index];
            if (page is null && !chunk.SequenceEqual(source.Span.Slice(position, chunk.Length)))
            {
                pages ??= new byte[(source.Length - 1) / PageSize + 1][];
                var start = position - offset;
                pages[index] = page = source.Slice(start, Math.Min(PageSize, source.Length - start)).ToArray();
            }
            if (page is not null) chunk.CopyTo(page.AsSpan(offset));
            position += chunk.Length;
            buffer = buffer[chunk.Length..];
        }
    }

    public override void SetLength(long value)
    {
        if (value != Length) throw new NotSupportedException("解析视图的长度固定");
    }

    protected override void Dispose(bool disposing)
    {
        closed = true;
        pages = null;
        source = default;
        base.Dispose(disposing);
    }
}
