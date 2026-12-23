using Cpp2CS.Contracts;
using Cpp2CS.Front.X64;
using Cpp2CS.Machine.Flow;

namespace Cpp2CS.Tests;

/// <summary>PE 的异常表不列落地块：只经 catch 才返回的函数仍然会返回，判成不返回会静默截掉调用方后面的代码。</summary>
internal static partial class Win64ExceptionChecks
{
    private static void NoReturnThroughCatch(Assertions check)
    {
        byte[] returns = [0x31, 0xC0, 0xC3], loops = [0xEB, 0xFE];
        // 保护区里只有一次不返回的调用；处理体做完回到接续地址，那里才有返回。
        check.True(!NoReturn(funclet: returns, continuation: 14), "只经 catch 返回的函数会返回");
        check.True(!NoReturn(funclet: returns, continuation: null), "处理体自己给出接续地址时按会返回处理");
        check.True(NoReturn(funclet: loops, continuation: 14), "反例：处理体自己不返回（总是再次抛出）时，函数不返回");
        check.True(NoReturn(funclet: returns, continuation: 10), "反例：接续之后仍然不返回");
        check.True(NoReturn(funclet: null, continuation: null), "反例：异常表里只有清理、没有 catch 时，函数不返回");
        check.True(!NoReturn(funclet: returns, continuation: null, known: false), "异常表读不出来时按会返回处理");

        // sub rsp, 28h；call 不返回的函数；int3；接续 10：死循环；接续 14：add rsp, 28h；ret
        static bool NoReturn(byte[]? funclet, uint? continuation, bool known = true)
        {
            var pe = new SyntheticPeBuilder();
            var iat = pe.AddImport("VCRUNTIME140.dll", known ? "__CxxFrameHandler4" : "__C_specific_handler");
            var stub = pe.AllocText(6);
            pe.WriteText(stub, 0xFF, 0x25);
            pe.WriteTextI32(stub + 2, unchecked((int)(iat - (stub + 6))));
            var wrapper = pe.AddTypeDescriptor(".?AUIl2CppExceptionWrapper@@");
            var never = pe.AllocText(4);
            pe.WriteText(never, 0xEB, 0xFE, 0x90, 0x90);
            pe.AddRuntimeFunction(never, never + 2, pe.AddUnwindInfo([0x01, 0x02]));
            var handler = pe.AllocText(8);
            pe.WriteText(handler, funclet ?? [0xC3]);
            var end = handler + (uint)(funclet?.Length ?? 1);
            pe.AddRuntimeFunction(handler, end, pe.AddUnwindInfo([0x01, 0x02]));
            var fn = pe.AllocText(0x20);
            pe.WriteText(fn, 0x48, 0x83, 0xEC, 0x28, 0xE8);
            pe.WriteTextI32(fn + 5, unchecked((int)(never - (fn + 9))));
            pe.WriteText(fn + 9, 0xCC, 0xEB, 0xFE, 0x90, 0x90, 0x48, 0x83, 0xC4, 0x28, 0xC3);
            var info = pe.AddFh4FuncInfo(0x38, [(-1, 0, 0u, 0u)], funclet is null ? [] : [(0, 0, 0, [(8u, wrapper, 0x20u, handler, continuation is { } at ? [at] : [])])], [(0x04u, 0), (0x05u, -1)]);
            pe.AddRuntimeFunction(fn, fn + 19, pe.AddUnwindInfo([0x04, 0x42], handlerRva: stub, handlerDataWords: [info]));
            var map = new StubCodeMap(pe.Build(),
                new CodeFunction(ImageBase + fn, ImageBase + fn + 19, CodeRegion.Managed, BoundaryEvidence.Reference),
                new CodeFunction(ImageBase + never, ImageBase + never + 2, CodeRegion.Managed, BoundaryEvidence.Reference),
                new CodeFunction(ImageBase + handler, ImageBase + end, CodeRegion.Managed, BoundaryEvidence.Reference));
            return new NoReturnOracle(new X64Machine(map), map).IsNoReturn(ImageBase + fn);
        }
    }
}
