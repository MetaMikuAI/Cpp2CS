# F4 类型检查与转换（isinst / castclass）

## f4.isinst-call

```
id:        f4.isinst-call
出处:      模板目录 §2.14；il2cpp-codegen-il2cpp.h:230-258、il2cpp-codegen-il2cpp.cpp:265-268（IsInst / IsInstClass / IsInstSealed -> vm::Object::IsInst）；ECMA-335 III.4.6
产物:      调用事实（CallFact），RuntimeOpCallIdentity(RuntimeOp(OpKind.IsInst, targetType)) 与 CPrototypeSignatureSpec([IntegerOrPointer, IntegerOrPointer], IntegerOrPointer)
用词汇表达:
  直接调用点 c 尚未绑定托管方法与运行时操作，Helper(c) 为 HelperKind.IsInst
  Argument(c, 1) 经 Entity 解析为非槽地址 MetadataEntityKind.Class(targetType)（排除数组元素动态类读取，后者留给 f7.array-element-type-check）
平台条件:  无
```

## f4.is-assignable-from-call

```
id:        f4.is-assignable-from-call
出处:      模板目录 §2.14、§2.17；il2cpp-codegen-il2cpp.h（il2cpp_codegen_class_is_assignable_from / il2cpp_class_is_assignable_from）；ECMA-335 III.4.6
产物:      调用事实（CallFact），RuntimeOpCallIdentity(RuntimeOp(OpKind.IsAssignableFrom, null)) 与 CPrototypeSignatureSpec([IntegerOrPointer, IntegerOrPointer], IntegerOrPointer)
用词汇表达:
  直接调用点 c 尚未绑定托管方法与运行时操作，Helper(c) 为 HelperKind.IsAssignableFrom
  Argument(c, 0) 经 Entity 解析为非槽地址 MetadataEntityKind.Class(targetType)
  Argument(c, 1) 经 LoadAccess 定位为 RuntimeFieldLocation(Object/Array/String/Delegate, ObjectKlass)
平台条件:  无
```

## f4.type-hierarchy-check

```
id:        f4.type-hierarchy-check
出处:      模板目录 §2.14；ClassInlines.h:16（HasParentUnsafe）、il2cpp-codegen-il2cpp.h:243-253（IsInstClass）；ECMA-335 III.4.6
产物:      区域事实（RegionFact），OperationRegion(OpKind.TypeCheck, targetType, [klass], ResultCount: 1) 或 OperationRegion(OpKind.IsInst, targetType, [obj, targetClass], ResultCount: 1)，配 BranchExit 或 SingleExit
用词汇表达:
  分支站点 b 的单入口区域 r 无可观察效果、无共享终结块且无异常出口
  b 的失败边谓词为 UnsignedLess(klassDepth, targetDepth)（或等价翻转形式）：
    - klassDepth 为 RuntimeFieldLocation(Class, ClassTypeHierarchyDepth, Base: klass) 的读取，klass 为 ObjectKlass(obj)
    - targetDepth 为 RuntimeFieldLocation(Class, ClassTypeHierarchyDepth, Base: target) 的读取，target 经 Entity 解析为非接口、非 System.Nullable、无型变泛型形参的类 targetType
  通过边进入的内部检查块读取 entry = RuntimeFieldLocation(TypeHierarchy, TypeHierarchyEntry, Base: klass->typeHierarchy, Index: targetDepth - 1)，并与 target 做相等/不等比较：
    - 双出口短接（BranchExit）：检查块按 entry == target 分支到 success 与 fail（允许逃逸 Select(entry == target, obj, 0)），或检查块无条件跳往 join 而共享 fail 块无副作用地将常量 0 汇入 join
    - 单出口菱形（SingleExit）：检查块与失败块共同汇入 join，出口 φ 在匹配侧接收 1 / (entry == target)（替换为 TypeCheck）或 obj / Select(entry == target, obj, 0)（替换为 IsInst），在失败侧接收常量 0
平台条件:  无
```

## f4.type-hierarchy-throw

```
id:        f4.type-hierarchy-throw
出处:      模板目录 §2.14；ClassInlines.h:16（HasParentUnsafe）、il2cpp-codegen-il2cpp.h:259-296（CastclassClass 与 as 后判空抛出的连续守卫）；ECMA-335 III.4.3
产物:      区域事实（RegionFact），OperationRegion(OpKind.CheckType, (targetType, exceptionType), [klass], ResultCount: 0, ExceptionSource: c1)，配 SingleExit
用词汇表达:
  已绑定 OpKind.ThrowIf(exceptionType) 的调用点 c1 条件为 klassDepth < targetDepth（同 f4.type-hierarchy-check 的非接口、非 System.Nullable、无型变类 targetType 与 ObjectKlass(obj)）
  c1 所在块唯一正常后继为单前驱、无其他副作用且异常出口相同的检查块 b_check
  b_check 含唯一调用 c2（同样已绑定 OpKind.ThrowIf(exceptionType)），其条件为 entry != target 或 Select(entry == target, obj, 0) == 0（同 klass 与 targetType）
  声明吸收 c1 与 c2，替换为单条 OpKind.CheckType((targetType, exceptionType), [klass]) 并连至 b_check 的唯一正常出口
平台条件:  无
```

## 留洞与边界说明

- **密封类与继承检查的条件选择与类型见证**：`Select(Eq(obj->klass, SealedClass), obj, 0)` 与 `Select(Ne(TypeCheck<T>(obj->klass), 0), obj, 0)` 由类型模型识别为 `IsInst` 值并直接下降为 `isinst`；仅在原生控制流或守卫（支配性类相等/继承检查/类型检查抛出、多前驱可空合流与逐入边 φ）已证明引用在全部路径上必为 `null` 或可赋值给目标类型时，才由下降层补写 `castclass`（守 K8，不凭空添加运行时检查）。
- **未覆盖形态**：对非密封/非类目标的动态 `il2cpp_class_is_assignable_from(c1, c2)`（如 `RuntimeTypeHandle.CanCastTo`）、以及检查后在后续基本块中再次读取 `typeHierarchy` 的冗余重读形态，按原口径留洞。
