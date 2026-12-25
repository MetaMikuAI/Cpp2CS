#nullable enable
using System;
using System.Buffers.Binary;
using System.IO;
using System.Text;

namespace Cpp2CS.Input
{
    /// <summary>
    /// 元数据里编码过的值：字段与参数的默认值、特性的实参。文件头 29 起整数和字符串长度用压缩编码，更早的按原样存放。
    /// </summary>
    internal ref struct ValueReader(ReadOnlySpan<byte> bytes, bool compressed)
    {
        private readonly ReadOnlySpan<byte> bytes = bytes;
        public int Position { get; set; }

        public byte Byte() => bytes[Position++];

        public ReadOnlySpan<byte> Bytes(int count)
        {
            var result = bytes.Slice(Position, count);
            Position += count;
            return result;
        }

        public int Int32() => BinaryPrimitives.ReadInt32LittleEndian(Bytes(4));

        /// <summary>1、2、4 字节按高位在前存放，首字节的高位给出长度；放不下的另用 0xF0 开头写满 4 字节，两个最大值各有专用的首字节。</summary>
        public uint CompressedUInt32()
        {
            var first = Byte();
            if ((first & 0x80) == 0) return first;
            if ((first & 0xC0) == 0x80) return (uint)(first & 0x7F) << 8 | Byte();
            if ((first & 0xE0) == 0xC0) return (uint)(first & 0x3F) << 24 | (uint)Byte() << 16 | (uint)Byte() << 8 | Byte();
            return first switch
            {
                0xF0 => BinaryPrimitives.ReadUInt32LittleEndian(Bytes(4)),
                0xFE => uint.MaxValue - 1,
                0xFF => uint.MaxValue,
                _ => throw new InvalidDataException($"压缩整数的首字节 0x{first:x2} 无效"),
            };
        }

        /// <summary>符号放在最低位。</summary>
        public int CompressedInt32()
        {
            var encoded = CompressedUInt32();
            if (encoded == uint.MaxValue) return int.MinValue;
            return (encoded & 1) != 0 ? -(int)(encoded >> 1) - 1 : (int)(encoded >> 1);
        }

        /// <summary>按种类读一个简单值；不是简单值的种类返回 false。</summary>
        public bool TryScalar(ElementKind kind, out object? value)
        {
            value = null;
            if (kind is < ElementKind.Boolean or > ElementKind.String) return false;
            value = kind switch
            {
                ElementKind.Boolean => Byte() != 0,
                ElementKind.U1 => Byte(),
                ElementKind.I1 => (sbyte)Byte(),
                ElementKind.Char => (char)BinaryPrimitives.ReadUInt16LittleEndian(Bytes(2)),
                ElementKind.U2 => BinaryPrimitives.ReadUInt16LittleEndian(Bytes(2)),
                ElementKind.I2 => BinaryPrimitives.ReadInt16LittleEndian(Bytes(2)),
                ElementKind.U4 => compressed ? CompressedUInt32() : BinaryPrimitives.ReadUInt32LittleEndian(Bytes(4)),
                ElementKind.I4 => compressed ? CompressedInt32() : Int32(),
                ElementKind.U8 => BinaryPrimitives.ReadUInt64LittleEndian(Bytes(8)),
                ElementKind.I8 => BinaryPrimitives.ReadInt64LittleEndian(Bytes(8)),
                ElementKind.R4 => BinaryPrimitives.ReadSingleLittleEndian(Bytes(4)),
                ElementKind.R8 => BinaryPrimitives.ReadDoubleLittleEndian(Bytes(8)),
                _ => Text(),
            };
            return true;
        }

        private string? Text()
        {
            var length = compressed ? CompressedInt32() : Int32();
            return length < 0 ? null : Encoding.UTF8.GetString(Bytes(length));
        }
    }
}
