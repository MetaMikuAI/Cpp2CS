# F3 判空、越界、抛出

## f3.null-check

```
id:        f3.null-check
出处:      模板目录 §2.2；il2cpp-codegen-il2cpp.h:298-304；ECMA-335 III.4.10 / III.4.12
产物:      区域事实（RegionFact），OperationRegion(RuntimeOp(OpKind.NullCheck, null), [tested], ExceptionSource: guard.ThrowCall)，保留唯一正常出口 SingleExit 与可选异常出口 guard.ExceptionExit
用词汇表达:
  入口分支 b 经 Guard(b) 得到守卫信息 g，满足 ThrowKind == NullReference 且 ExceptionType 非空
  经 Region(b) 得到单入口区域 r，满足 Exits 恰有 1 项且 ExceptionExits 至多 1 项（允许私有抛出块与多分支共享抛出块）
  Branch(b).ConditionForEdge(g.ThrowEdge) 为 EqualZero(tested) 且 AvailableBefore(tested, r.Entry)
  r 的全部 Effects 均满足：
    - Call：Helper 为 HelperKind.NullCheck 或与 g.ExceptionType 匹配的 HelperKind.Throw，或已绑定为 OpKind.NullCheck / 同异常类型的 OpKind.ThrowNew，至少 1 次
    - 不含任何其他可观察效果
  全部声明效果处置为 AbsorbedByReplacement
平台条件:  无
```

## f3.bounds-check

```
id:        f3.bounds-check
出处:      模板目录 §2.2；il2cpp-codegen-il2cpp.h:474-480；ECMA-335 III.4.7 / III.4.27
产物:      区域事实（RegionFact），OperationRegion(RuntimeOp(OpKind.BoundsCheck, null), [index, length], ExceptionSource: guard.ThrowCall)，保留唯一正常出口 SingleExit 与可选异常出口 guard.ExceptionExit
用词汇表达:
  入口分支 b 经 Guard(b) 得到守卫信息 g，满足 ThrowKind == IndexOutOfRange 且 ExceptionType 非空
  经 Region(b) 得到单入口区域 r，满足 Exits 恰有 1 项且 ExceptionExits 至多 1 项（允许私有抛出块与多分支共享抛出块）
  Branch(b).ConditionForEdge(g.ThrowEdge) 为 UnsignedGreaterOrEqual(index, length) 或 UnsignedLessOrEqual(length, index)
  AvailableBefore(index, r.Entry) 且 AvailableBefore(length, r.Entry)
  r 的全部 Effects 均满足：
    - Call：Helper 为与 g.ExceptionType 匹配的 HelperKind.Throw，或已绑定为同异常类型的 OpKind.ThrowNew，至少 1 次
    - 不含任何其他可观察效果
  全部声明效果处置为 AbsorbedByReplacement
平台条件:  无
```

## f3.throw-if

```
id:        f3.throw-if
出处:      模板目录 §2.2、§2.19、§2.29；il2cpp-codegen-il2cpp.h:653-659；il2cpp-codegen-il2cpp.cpp:388-411
产物:      区域事实（RegionFact），OperationRegion(RuntimeOp(OpKind.ThrowIf, g.ExceptionType), [throwCond], ExceptionSource: guard.ThrowCall)，保留唯一正常出口 SingleExit 与可选异常出口 guard.ExceptionExit
用词汇表达:
  入口分支 b 经 Guard(b) 得到守卫信息 g，满足 ThrowKind != ManagedThrow 且 ExceptionType 非空
  经 Region(b) 得到单入口区域 r，满足 Exits 恰有 1 项且 ExceptionExits 至多 1 项
  r 的全部 Effects 均满足：
    - Call：Helper 为与 g.ExceptionType 匹配的 HelperKind.Throw，或已绑定为同异常类型的 OpKind.ThrowNew，至少 1 次
    - 不含任何其他可观察效果
  入口分支沿 g.ThrowEdge 的条件未落入 f3.null-check（NullReference + EqualZero）或 f3.bounds-check（IndexOutOfRange + UnsignedGreaterOrEqual/UnsignedLessOrEqual）
  throwCond = Branch(b).ConditionValueForEdge(g.ThrowEdge) 非空且 AvailableBefore(throwCond, r.Entry)
  全部声明效果处置为 AbsorbedByReplacement
平台条件:  无
```

## f3.throw-helper

```
id:        f3.throw-helper
出处:      模板目录 §2.2、§2.19；il2cpp-codegen-il2cpp.h:50-54；il2cpp-codegen-il2cpp.cpp:368-411
产物:      调用事实（CallFact），按 helper 身份与 C 原型绑定为对应的检查或抛出运行时操作
用词汇表达:
  直接调用点 c 尚未绑定运行时操作或托管方法
  Helper(c) 满足以下之一：
    - HelperKind.NullCheck（带 OpKind.NullCheck 原型）→ OpKind.NullCheck，DoesNotReturn = false
    - HelperKind.Raise → OpKind.Throw（按原型或单参整数原型），DoesNotReturn = true
    - HelperKind.Rethrow（带 OpKind.Rethrow 原型）→ OpKind.Rethrow，DoesNotReturn = true
    - HelperKind.Throw（带 OpKind.ThrowNew 原型且 ExceptionType 非空）→ OpKind.ThrowNew(ExceptionType)，DoesNotReturn = true
    - HelperKind.GetException（带无参 OpKind.NewException 原型且 ExceptionType 非空）→ OpKind.NewException(ExceptionType)，DoesNotReturn = false
平台条件:  无
```
