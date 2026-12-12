# F6 分配与构造

## f6.object-new

```
id:        f6.object-new
出处:      模板目录 §2.8、§2.13；il2cpp-codegen-il2cpp.cpp（il2cpp_codegen_object_new → vm::Object::New）；ECMA-335 III.4.21
产物:      调用事实（CallFact），绑定为 RuntimeOp(OpKind.NewObject, allocatedType)，C 原型 (IntegerOrPointer) -> IntegerOrPointer
用词汇表达:
  直接调用点 c 尚未绑定托管方法，且尚未绑定运行时操作（或已绑定为未定类操作数的 OpKind.NewObject 且实参 0 现已解析为类实体）
  Helper(c) 为 HelperKind.ObjectNew 且带有效 C 原型
  若 Argument(c, 0) 经 Entity 解析为非槽地址的类元数据实体 Class(allocatedType)，则携带类操作数 allocatedType；
  否则暂以 null 类操作数绑定以收窄签名并允许后续路径拆分或上游模板就绪后单调精化为具体类操作数
平台条件:  无
```
