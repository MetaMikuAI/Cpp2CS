# F12 完全栅栏

## f12.memory-barrier

```
id:        f12.memory-barrier
出处:      模板目录 §2.20；图纸 K12；il2cpp-codegen-il2cpp.cpp:194-197、icalls/mscorlib/System.Threading/Thread.cpp:307-310
产物:      调用事实（CallFact），绑定为 RuntimeOp(OpKind.MemoryBarrier, null)，无参数、无结果
用词汇表达:
  直接调用点 c 尚未绑定托管方法或运行时操作
  Helper(c) 的种类为 HelperKind.MemoryBarrier，原型由辅助函数表给出
平台条件:  无
```
