# F2 类初始化检查

## f2.class-init-guard

```
id:        f2.class-init-guard
出处:      模板目录 §2.4；il2cpp-codegen-il2cpp.h:665-671；il2cpp-codegen-il2cpp.cpp:250-253；ECMA-335 II.10.5.3
产物:      区域事实（RegionFact），OperationRegion(RuntimeOp(OpKind.RunClassConstructor, ownerType), [])，保留单出口 SingleExit 或两臂重复的分支 RepeatedBranchExit
用词汇表达:
  入口分支 b 经 Region(b) 得到单出口区域，或经 PairedBranchRegion(b) 得到两臂均分支到同一对出口的区域；二者均要求单入口、SharedTerminalBlocks 为空。双出口要求 ExceptionExits 为空
  r 的两臂均非仅抛出，其中快臂无任何可观察效果（Effects(fastArm) 为空）
  入口分支走向冷路径的谓词为 EqualZero 或 BitZero(bit 0)，其左操作数经 LoadAccess 落于 RuntimeFieldLocation(Class, ClassCctorFinishedOrNoCctor, Base = klass)
  Entity(klass) 为类元数据实体 Class(ownerType)
  r 的全部 Effects 均满足：
    - Call：Helper 为 HelperKind.ClassInit（或已绑定为 OpKind.RunClassConstructor），且 Argument 0 与 klass 等价或同为 Class(ownerType)，至少 1 次
    - OrderedAccess(Load)：Location 为同类型 ClassCctorFinishedOrNoCctor 或 ClassCctorStarted（可选）
    - 不含任何其他可观察效果
  全部声明效果处置为 AbsorbedByReplacement；单出口通过 PreRegionExitMappings(r) 取得出口 φ 到区域前等价既有值的对应清单
  单出口若带异常边，只接受快臂直接汇合、独占冷块中恰有一次已绑定的同类 ClassInit 直接调用。ExceptionSource 指向此调用，RetainedExceptionExit 是其唯一异常边的目标。应用器另核对冷块除该调用外只有 φ、空操作或跳转，入口没有更早的调用，异常 φ 来源在区域外，重接时保留原生抛出站点和处理入口
  双出口仅接受冷臂恰有一次已绑定的同类 RunClassConstructor，无其他效果；不声明任何值替换。应用器独立下降两臂，除初始化外只接受对入口前既有值的判零分支；按相等边统一方向后，托管条件、两边目标与逐项赋值须结构相同。保留快臂原分支，不从初始化产生条件值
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
  Argument(c, 0) 经 Entity 解析为类元数据实体 Class(ownerType)
平台条件:  无
```
