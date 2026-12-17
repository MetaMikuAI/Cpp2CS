namespace Cpp2CS.Runtime;

public enum MemoryAccess : byte { None = 0, Read = 1, Write = 2, ReadWrite = Read | Write }
