# F5 虚调用、接口调用、委托

## f5.virtual-call

```
id:        f5.virtual-call
出处:      模板目录 §2.9；il2cpp-codegen-il2cpp.h（VirtFuncInvoker / VirtActionInvoker，obj->klass->vtable[slot]）；ECMA-335 III.4.2
产物:      调用事实（CallFact），ManagedCallIdentity(method, ManagedDispatchKind.Virtual, VtableSlot: slot) 与 ManagedSignatureSpec(method)
用词汇表达:
  间接调用点 c 尚未绑定托管方法与运行时操作
  Target(c) 经 LoadAccess 定位为 RuntimeFieldLocation(Class, ClassVtableMethodPointer, ConstantIndex: slot, Base: klassVal)，
  klassVal 经 LoadAccess 定位为 ObjectKlass(receiverVal)
  ResolveVirtualSlot(TypeOf(receiverVal), slot) 解析出虚方法 method
  ManagedOperands(c, method) 的 Receiver 与 receiverVal 等价，且 HiddenMethodInfo 经 LoadAccess 定位为同一 receiverVal 的 ClassVtableMethodInfo(slot)
平台条件:  无
```

## f5.interface-dispatch

```
id:        f5.interface-dispatch
出处:      模板目录 §2.10；il2cpp-codegen-il2cpp.h:384-394（il2cpp_codegen_get_interface_invoke_data，interfaceOffsets 快路径搜索与 InterfaceLookup 慢路径）；ECMA-335 III.4.2
产物:      区域事实（RegionFact），将单入口单出口接口分派搜索区域替换为 OperationRegion(RuntimeOp(OpKind.InterfaceInvokeData, (ifaceType, slot)), [receiver, ifaceVal, slotVal], ResultCount: 1, ExceptionSource: lookupCall)，并将出口 VirtualInvokeData* φ 映射至 ReplacementResultSource(0)
用词汇表达:
  条件分支 b 的单入口区域 Region(b) 为单正常出口、无共享终结块、至多 1 个异常出口且无逃逸定义
  入口分支沿慢路径侧谓词为 EqualZero(countVal)，countVal 经 LoadAccess 定位为 ClassInterfaceOffsetsCount(klassVal)，klassVal 为 ObjectKlass(receiver)
  区域内仅含 1 条 HelperKind.InterfaceLookup 调用 c_lk，其 3 个实参分别为 receiver、非槽地址接口类实体 Class(ifaceType)（IsInterface）与常量槽号 slot < 65535，且均在区域入口前可用
  出口块恰有 1 个 ExitPhi 在慢路径出口边上等于 c_lk 的第 0 结果且在快路径出口边上非未知（由内核独立核实快路径遍历同一 interfaceOffsets 表并定位 &vtable[offset + slot]）
平台条件:  无
```

## f5.interface-call

```
id:        f5.interface-call
出处:      模板目录 §2.10；il2cpp-codegen-il2cpp.h:384-394（InterfaceFuncInvoker / InterfaceActionInvoker，VirtualInvokeData.methodPtr 与 .method）；ECMA-335 III.4.2
产物:      调用事实（CallFact），ManagedCallIdentity(method, ManagedDispatchKind.Interface, VtableSlot: slot, InterfaceType: ifaceType) 与 ManagedSignatureSpec(method)
用词汇表达:
  间接调用点 c 尚未绑定托管方法与运行时操作
  Target(c) 经 LoadAccess 定位为 RuntimeFieldLocation(VirtualInvokeData, VirtualInvokeDataMethodPointer, Base: dataVal)，
  dataVal 来自已绑定 OpKind.InterfaceInvokeData（操作数 (ifaceType, slot)）的调用 c_lk 的第 0 结果
  ResolveInterfaceSlot(ifaceType, slot) 解析出非泛型接口方法 method
  ManagedOperands(c, method) 的 Receiver 与 Argument(c_lk, 0) 等价，且 HiddenMethodInfo 经 LoadAccess 定位为同一 dataVal 的 VirtualInvokeDataMethodInfo
平台条件:  无
```

## f5.delegate-call

```
id:        f5.delegate-call
出处:      模板目录 §2.13；il2cpp-codegen-il2cpp.h（Delegate::Invoke，invoke_impl / method_code / method）；ECMA-335 II.14.6
产物:      调用事实（CallFact），ManagedCallIdentity(invoke, ManagedDispatchKind.Delegate, DelegateReceiver: delegateVal) 与 ManagedSignatureSpec(invoke)
用词汇表达:
  间接调用点 c 尚未绑定托管方法与运行时操作
  Target(c) 经 LoadAccess 定位为 RuntimeFieldLocation(Delegate, DelegateInvokeImpl, Base: delegateVal)
  ResolveDelegateInvoke(TypeOf(delegateVal)) 解析出委托 Invoke 方法 invoke
  ManagedOperands(c, invoke) 的 Receiver 经 LoadAccess 定位为同一 delegateVal 的 DelegateMethodCode，
  HiddenMethodInfo 经 LoadAccess 定位为同一 delegateVal 的 DelegateMethod，且 delegateVal 在调用点前可用
平台条件:  无
```

## f5.method-pointer-call

```
id:        f5.method-pointer-call
出处:      模板目录 §2.9、§2.10；il2cpp-codegen-il2cpp.h（经 MethodInfo.methodPointer 或已解析方法指针的间接托管调用）；ECMA-335 III.3.19
产物:      调用事实（CallFact），ManagedCallIdentity(method, ManagedDispatchKind.MethodPointer) 与 ManagedSignatureSpec(method)
用词汇表达:
  间接调用点 c 尚未绑定托管方法与运行时操作
  Target(c) 解析为 MetadataEntityKind.MethodPointer(method)，或经 LoadAccess 定位为 RuntimeFieldLocation(MethodInfo, MethodPointer, Base: miVal) 且 Entity(miVal) 为 MetadataEntityKind.MethodInfo(method)
  若 ManagedOperands(c, method) 含 HiddenMethodInfo，则其经 Entity 解析为同一 method 的 MethodInfo 实体
平台条件:  无
```
