namespace Cpp2CS.Runtime;

/// <summary>运行时操作：惯用法归一后，调用（或一段固定指令序列）所表达的托管语义。</summary>
public enum OpKind : byte
{
    /// <summary>保证类型完成初始化（InitializedTypeInfo / ClassInlines::InitFromCodegen），结果为参数本身。</summary>
    InitClass,
    /// <summary>运行类构造函数（il2cpp_runtime_class_init，cctor 守卫已并入）。</summary>
    RunClassConstructor,
    NewObject, NewArray, Box, Unbox, IsInst, IsAssignableFrom,
    /// <summary>按数组的实际元素类型检查对象；Arguments 为（对象, 数组），返回原对象或 null。</summary>
    IsInstArrayElement,
    /// <summary>内联的类继承检查（IsInstClass 快速路径）：参数为对象的 Il2CppClass*，结果为 1 表示是 Operand 类型或其子类。</summary>
    TypeCheck,
    /// <summary>内联的类继承守卫检查（CastclassClass 等）：参数为对象的 Il2CppClass*，Operand 为 (目标类型, 异常类型)；不匹配时抛出指定异常。</summary>
    CheckType,
    /// <summary>条件成立时抛出 Operand 指名的异常（判空、越界之外的检查）。</summary>
    ThrowIf,
    /// <summary>判空：参数为空时抛出 NullReferenceException。</summary>
    NullCheck,
    /// <summary>越界：Arguments 为（索引, 长度）或无法拆分时的条件。</summary>
    BoundsCheck,
    /// <summary>抛出参数中的托管异常对象（il2cpp_raise_exception）。</summary>
    Throw,
    /// <summary>直接构造并抛出 Operand 指名的异常（无参数 helper）。</summary>
    ThrowNew,
    /// <summary>构造 Operand 指名的异常对象并返回（GetException 类 helper）。</summary>
    NewException,
    Rethrow,
    /// <summary>托管引用写入后的写屏障；对应的 Store 紧邻其前。</summary>
    WriteBarrier,
    MemoryBarrier,
    /// <summary>接口方法查找：Arguments 为（对象, 接口类, 槽位），结果为 VirtualInvokeData*。</summary>
    InterfaceInvokeData,
    /// <summary>经 vtable 槽位的虚调用；Operand 为槽位号。</summary>
    CallVirtual,
    /// <summary>泛型虚方法解析：Arguments 为（vtable[method->slot].method, 泛型方法实例），结果为目标 MethodInfo*；Operand 为方法。</summary>
    ResolveGenericVirtual,
    /// <summary>经泛型虚方法解析结果（MethodInfo.virtualMethodPointer）的调用；Operand 为方法。</summary>
    CallGenericVirtual,
    /// <summary>经接口查找结果的调用；Operand 为（接口类型, 槽位）。</summary>
    CallInterface,
    /// <summary>经 Delegate.invoke_impl 的调用。</summary>
    CallDelegate,
    /// <summary>经 MethodInfo.methodPointer 的调用。</summary>
    CallMethodPointer,
    /// <summary>C++ 异常机制（catch 开始/结束、继续展开、终止）。</summary>
    BeginCatch, EndCatch, ResumeUnwind, Terminate,
    /// <summary>FieldInfo 给出的字段地址（共享泛型代码中偏移只在运行时可知）。</summary>
    FieldAddress,
    /// <summary>按元素类的 element_size 计算的数组元素地址。</summary>
    ArrayElementAddress,
    /// <summary>il2cpp_* 导出 API；Operand 为导出名。</summary>
    Export,
    /// <summary>libc 等外部函数（memcpy、数学函数等）；Operand 为符号名。</summary>
    Import,
    /// <summary>逐点证明的 allocate(8)/wrapper+0/__cxa_throw；唯一参数为托管异常对象。</summary>
    ThrowManaged,
    /// <summary>引用原子比较交换：位置、新值、比较值 → 旧引用。</summary>
    CompareExchangeReference,
    /// <summary>按元数据类型复制/清零共享泛型存储；参数为托管地址，Operand 为类型。</summary>
    CopyGenericValue, ClearGenericValue,
    /// <summary>MethodInfo.invoker_method 的已拆包调用，Operand 为方法；最后一个参数为返回存储。</summary>
    InvokeGeneric,
    /// <summary>经分派查找得到 MethodInfo 的 invoker 调用（接口槽、泛型虚方法）；实参形式同 InvokeGeneric，是对接收者的 callvirt。</summary>
    InvokeVirtualGeneric,
    /// <summary>IL 的 unbox.any：Operand 为类型，参数为对象；结果是值所在位置的地址。</summary>
    UnboxGenericValue,
    /// <summary>IL 的 constrained. callvirt：Operand 为 (约束类型, 方法)；实参形式同 InvokeGeneric，接收者是约束类型的位置。</summary>
    InvokeConstrainedGeneric,
    /// <summary>两个标量栈出参已显式化的外部调用；Operand 为 <see cref="ImportOutPairKind"/>，Defines 按出参顺序保存结果。</summary>
    ImportOutPair,
    /// <summary>经过判空与越界检查的字节数组读取；参数为数组与 32 位下标。</summary>
    ReadByteArray,
    GenericHasValue,
    /// <summary>
    /// IL 的 constrained. callvirt 的直接形式：约束类型在生成代码时已确定，直接调用实现方法，MethodInfo 位传约束解析项。
    /// Operand 同 <see cref="InvokeConstrainedGeneric"/>；实参按方法的机器签名，接收者是约束类型的位置。
    /// </summary>
    CallConstrained,
    /// <summary>Assembly.GetExecutingAssembly()：调用方所在程序集的反射对象。</summary>
    ExecutingAssembly,
    /// <summary>原址解析并发布 IL2CPP 元数据槽。输入是槽地址，是否返回解析值取决于原生入口原型。</summary>
    InitializeRuntimeMetadata,
}

/// <summary>双标量出参导入的平台无关语义种类（具体导入符号名由前端经 W6 判定）。</summary>
public enum ImportOutPairKind : byte
{
    SinCosSingle,
}
