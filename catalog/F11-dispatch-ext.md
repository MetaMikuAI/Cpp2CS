# F11 泛型虚方法、受约束调用与分派扩展

## f11.generic-virtual-resolve

```
id:        f11.generic-virtual-resolve
出处:      模板目录 §2.11；il2cpp-codegen-il2cpp.h:398-423（GenericVirtualFuncInvoker / GenericInterfaceFuncInvoker，il2cpp_codegen_get_generic_virtual_method_internal）；ECMA-335 III.4.2
产物:      调用事实（CallFact），RuntimeOpCallIdentity(RuntimeOp(OpKind.ResolveGenericVirtual, requested)) 与 CPrototypeSignatureSpec([IntegerOrPointer, IntegerOrPointer], IntegerOrPointer)
用词汇表达:
  直接调用点 c 尚未绑定托管方法与运行时操作，Helper(c) 为 HelperKind.GenericVirtualResolver
  Argument(c, 1) 经 Entity 解析为非槽地址 MetadataEntityKind.Method(requested)，requested 为带方法泛型实参的非静态虚方法
  Argument(c, 0) 经 LoadAccess 定位为声明槽 MethodInfo 读取：
    - 若 requested 声明在接口上，为已绑定 OpKind.InterfaceInvokeData(requested.DeclaringType, requested.Method.Slot) 返回值的 VirtualInvokeDataMethodInfo；
    - 否则为 ObjectKlass(receiver) 上 ClassVtableMethodInfo(ConstantIndex: requested.Method.Slot)
平台条件:  无
```

## f11.generic-virtual-call

```
id:        f11.generic-virtual-call
出处:      模板目录 §2.11；il2cpp-codegen-il2cpp.h:398-423（经 OpKind.ResolveGenericVirtual 返回的 MethodInfo.virtualMethodPointer 与同一次 MethodInfo 实参执行泛型虚调用）；ECMA-335 III.4.2
产物:      调用事实（CallFact），ManagedCallIdentity(method, ManagedDispatchKind.GenericVirtual) 与 ManagedSignatureSpec(method)
用词汇表达:
  间接调用点 c 尚未绑定托管方法与运行时操作
  Target(c) 经 LoadAccess 定位为 RuntimeFieldLocation(MethodInfo, MethodVirtualPointer, Base: resolvedMi)
  resolvedMi 为已绑定 OpKind.ResolveGenericVirtual(method) 的调用 c_res 的第 0 结果
  ManagedOperands(c, method) 的 HiddenMethodInfo 与 resolvedMi 等价，且 Receiver 与 c_res 声明槽读取所属的接收者一致
平台条件:  无
```

## f11.constrained-direct-call

```
id:        f11.constrained-direct-call
出处:      模板目录 §2.12；il2cpp-codegen-il2cpp.h（constrained. 前缀经 Constrained 元数据项分派的直接调用）；ECMA-335 III.2.1
产物:      调用事实（CallFact），ManagedCallIdentity(declared, ManagedDispatchKind.ConstrainedDirect, Constraint: constraint) 与 ManagedSignatureSpec(declared, ManagedSignatureForm.Constrained, constraint)
用词汇表达:
  直接调用点 c 尚未绑定运行时操作
  Call(c).HiddenMethodInfo 经 Entity 解析为 MetadataEntityKind.Constrained(Type: constraint, Method: declared)，其中 declared 为非静态虚方法
平台条件:  无
```

## 留洞与后续边界说明

- **接口偏移表查找扩展**（`f5.interface-dispatch` 共用目录项）：在原有 `EqualZero` 与指针/下标游标形态之外，语义核对层一并支持无符号零比较恒等式（`0 >=_u count`、`count <=_u 0`）、`(idx + idx) * 8` 缩放、低 16 位增量游标 `insert(idx, (idx.16 + 1)@0)` 与无符号耗尽比较 `nextIdx.16 <_u count.16`；前端克隆器对同一被调函数中尾部完全相同的间接尾调用后缀做等价提取（`(P; S) | (Q; S) -> (P | Q); S`）。
- **完全共享泛型动态受约束调用与 invoker 桩**（`il2cpp_codegen_runtime_constrained_call`、`Interface*Invoker*Invoker`）：使用动态 `alloca`、`Il2CppFakeBoxBuffer`、`void* args[]` 栈数组以及未核实的共享泛型表项，依赖 F10（共享泛型 / RGCTX）与 F12（内存块拷贝），按原口径留洞。
