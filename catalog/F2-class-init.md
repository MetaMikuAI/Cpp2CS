# F2 类初始化检查

## f2.class-init-guard

```
id:        f2.class-init-guard
出处:      模板目录 §2.4；il2cpp-codegen-il2cpp.h:665-671；il2cpp-codegen-il2cpp.cpp:250-253；ECMA-335 II.10.5.3
产物:      区域事实（RegionFact），OperationRegion(RuntimeOp(OpKind.RunClassConstructor, ownerType), [])，保留唯一正常出口 SingleExit
用词汇表达:
  入口分支 b 经 Region(b) 得到单入口区域 r，满足 Exits 恰有 1 项、ExceptionExits 为空、SharedTerminalBlocks 为空
  r 的两臂均非仅抛出，其中快臂无任何可观察效果（Effects(fastArm) 为空）
  入口分支走向冷路径的谓词为 EqualZero 或 BitZero，其左操作数经 LoadAccess 落于 RuntimeFieldLocation(Class, ClassCctorFinishedOrNoCctor, Base = klass)
  Entity(klass) 为类元数据实体 Class(ownerType)
  r 的全部 Effects 均满足：
    - Call：Helper 为 HelperKind.ClassInit（或已绑定为 OpKind.RunClassConstructor），且 Argument 0 与 klass 等价或同为 Class(ownerType)，至少 1 次
    - OrderedAccess(Load)：Location 为同类型 ClassCctorFinishedOrNoCctor 或 ClassCctorStarted（可选）
    - 不含任何其他可观察效果
  全部声明效果处置为 AbsorbedByReplacement；若冷侧因调用破坏重载同一槽位产生出口 φ，对所有非 Unknown 出口边核对 SameValue(edgeVal, fastVal) 且 AvailableBefore(fastVal, Entry)，声明 PreRegionValueSource(fastVal)
平台条件:  无
```

## f2.class-init-call

```
id:        f2.class-init-call
出处:      模板目录 §2.4；il2cpp-codegen-il2cpp.h:665-671；il2cpp-codegen-il2cpp.cpp:250-253；ECMA-335 II.10.5.3
产物:      调用事实（CallFact），绑定为 RuntimeOp(OpKind.RunClassConstructor, ownerType)，C 原型 (IntegerOrPointer) -> Void
用词汇表达:
  直接调用点 c 尚未绑定运行时操作或托管方法
  Helper(c) 为 HelperKind.ClassInit 且带有效 C 原型
  c 不位于 ClassCctorFinishedOrNoCctor == 0 守卫分支的冷臂中（守卫形态交由 f2.class-init-guard 整段替换）
  Argument(c, 0) 经 Entity 解析为类元数据实体 Class(ownerType)
平台条件:  无
```
