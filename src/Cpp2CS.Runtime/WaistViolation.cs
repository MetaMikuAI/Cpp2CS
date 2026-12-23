namespace Cpp2CS.Diagnostics;

/// <summary>腰上一条不变量的一处违例：第几条、是哪种写法、在哪条语句、那里的式子。</summary>
public sealed record WaistViolation(int Invariant, string Shape, ulong Address, string Text);
