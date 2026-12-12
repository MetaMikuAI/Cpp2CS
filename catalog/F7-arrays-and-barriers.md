# F7 数组与写屏障

## f7.write-barrier

```
id:        f7.write-barrier
出处:      模板目录 §2.1；图纸 K3；il2cpp-codegen-gc.h（Il2CppCodeGenWriteBarrier、Il2CppCodeGenWriteBarrierForClass、Il2CppCodeGenWriteBarrierForType）
产物:      调用事实（CallFact），绑定为 RuntimeOp(OpKind.WriteBarrier, null)，C 原型按写屏障契约的纯通知活跃实参位声明
用词汇表达:
  直接调用点 c 尚未绑定托管方法且尚未绑定运行时操作
  Helper(c) 为 HelperKind.WriteBarrier，且其写屏障契约 WriteBarrier 为纯 GC 通知（不自带存储值 StoredValueParameter == null）
  按 WriteBarrier.ActiveParameterIndices 构造 C 原型签名（无返回值）
平台条件:  无
```

## f7.new-array

```
id:        f7.new-array
出处:      模板目录 §2.3、§2.23；il2cpp-codegen-il2cpp.h:715-721、il2cpp-codegen-il2cpp.cpp:204-207（SZArrayNew、ArrayNewSpecific、GenArrayNew、il2cpp_array_new_full）；ECMA-335 III.4.20
产物:      调用事实（CallFact），绑定为 RuntimeOp(OpKind.NewArray, arrayType)，C 原型为 (IntegerOrPointer, IntegerOrPointer) -> IntegerOrPointer（3 参 NewArrayFull 且第 3 参为常量 0 时活跃实参为 [0, 1]）
用词汇表达:
  直接调用点 c 尚未绑定托管方法，且尚未绑定运行时操作（或已绑定为未定类操作数的 OpKind.NewArray 且实参 0 现已解析为匹配数组类实体）
  Helper(c) 为 HelperKind.NewArray（向量）或 HelperKind.NewArrayFull（多维数组；3 参变体要求实参 2 为常量 0）
  若 Argument(c, 0) 经 Entity 解析为非槽地址的数组类元数据实体 Class(arrayType)（且 arrayType.IsVector 与 HelperKind 匹配），则携带类操作数 arrayType；
  否则暂以 null 类操作数绑定以收窄签名并允许上游拆分或元数据初始化就绪后单调精化
平台条件:  无
```

## f7.array-element-type-check

```
id:        f7.array-element-type-check
出处:      模板目录 §2.3；图纸 K4 D1；Corpus.Cases.cpp:1083-1085（il2cpp_codegen_isinst + System.ArrayTypeMismatchException）；ECMA-335 III.4.27
产物:      区域事实（RegionFact），将入口条件分支所在单出口双臂区域替换为 OperationRegion(RuntimeOp(OpKind.IsInstArrayElement, null), [value, array], ResultCount: 0, ExceptionSource: throwCall)
用词汇表达:
  条件分支 b 的单入口区域 Region(b) 为双臂、单正常出口、至多 1 个异常出口（允许含共享抛出终结块）
  一臂为直达出口且无效果的空值旁路，沿该臂的分支谓词为 EqualZero(value)，且 value 在区域入口前可用
  另一臂的入口块 b_chk 结束于条件分支 br_chk，其 Guard(br_chk) 抛出 System.ArrayTypeMismatchException，
  抛出侧条件为 EqualZero(res)，res 为同臂内 HelperKind.IsInst（或已绑定 OpKind.IsInst）调用 c_is 的第 0 个结果；
  Argument(c_is, 0) 与 value 等价；
  Argument(c_is, 1) 经 LoadAccess 定位为 RuntimeFieldLocation(Class, ClassElementClass, Base = klassVal)，
  klassVal 经 LoadAccess 定位为 RuntimeFieldLocation(Object/Array, ObjectKlass, Base = array)，且 array 在区域入口前可用；
  br_chk 的存活边直达区域出口或经无效果的纯重载块直达区域出口；
  整个区域仅包含 c_is 与抛出 System.ArrayTypeMismatchException 的终结调用，所有出口 φ 均等价于区域前已有值（经 PreRegionExitMappings），且无未认领逃逸值
平台条件:  无
```
