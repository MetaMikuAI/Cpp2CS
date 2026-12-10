# F1 元数据守卫与槽读取

## f1.metadata-guard

```
id:        f1.metadata-guard
出处:      模板目录 §1.5、§2.5；il2cpp-codegen-il2cpp.cpp:101-110；设计图纸 §2 口径 K3
产物:      区域事实（RegionFact），EliminateRegion，保留唯一正常出口 SingleExit
用词汇表达:
  入口分支 b 经 Region(b) 得到单入口区域 r，满足 Exits 恰有 1 项、ExceptionExits 为空、SharedTerminalBlocks 为空
  r 的两臂中一臂直接到达出口（快路径），另一臂为非抛出冷路径（!OnlyThrows）
  入口分支走向冷路径的谓词为 EqualZero 或 BitZero(bit 0)，其左操作数经 LoadAccess 落于 GuardFlagLocation(f, IsZeroInitializedWritableByte = true)
  r 的全部 Effects 均满足：
    - Call：Helper 为 HelperKind.InitMetadata，且 Argument 0 为已登记元数据槽地址（Entity.IsSlotAddress = true 或 AddressOf 为 MetadataSlotLocation），至少 1 次
    - MemoryWrite 或 OrderedAccess(Store)：Location 为同一个守卫标志 GuardFlagLocation(f, IsZeroInitializedWritableByte = true)，写入值为非零常量，至少 1 次
    - 不含任何其他可观察效果
  全部声明效果处置为 EliminatedBookkeeping；通过 PreRegionExitMappings(r) 取得出口 φ 到区域前等价既有值的对应清单
平台条件:  无
```

## f1.metadata-inline-init

```
id:        f1.metadata-inline-init
出处:      模板目录 §1.5、§2.5；il2cpp-codegen-il2cpp.cpp:112-115；设计图纸 §2 口径 K3
产物:      调用事实（CallFact），绑定为 RuntimeOp(OpKind.InitializeRuntimeMetadata, null)，C 原型 (IntegerOrPointer) -> IntegerOrPointer
用词汇表达:
  直接调用点 c 尚未绑定运行时操作或托管方法
  Helper(c) 为 HelperKind.InitMetadata 且 ReturnsInitializedMetadata = true
  Argument(c, 0) 经 Entity 解析为已登记元数据槽地址（IsSlotAddress = true）或 AddressOf 为 MetadataSlotLocation
平台条件:  无
```
