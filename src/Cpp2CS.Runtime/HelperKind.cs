namespace Cpp2CS.Runtime;

/// <summary>托管代码调用的运行时辅助函数种类。</summary>
public enum HelperKind
{
    Unknown,
    /// <summary>按编码令牌初始化元数据槽位（参数为槽位地址）。</summary>
    InitMetadata,
    ObjectNew, NewArray, NewArrayFull, Box, Unbox, ClassInit, Raise, WriteBarrier, IsAssignableFrom,
    /// <summary>构造并抛出指定异常（不返回）。Detail 为异常类型全名。</summary>
    Throw,
    /// <summary>未内联的判空：x0 为空时抛出 NullReferenceException，否则返回。</summary>
    NullCheck,
    /// <summary>构造并返回指定异常对象。Detail 为异常类型全名。</summary>
    GetException,
    /// <summary>il2cpp_object_get_virtual_method 等虚方法/接口查找。</summary>
    VirtualMethodLookup,
    StringNew,
    /// <summary>确保类已完成 Class::Init（布局、vtable），初始化失败则抛出；返回参数本身。不运行静态构造。</summary>
    InitializedTypeInfo,
    /// <summary>接口方法查找慢路径：(对象, 接口类, 槽位) → VirtualInvokeData*。</summary>
    InterfaceLookup,
    /// <summary>is_assignable_from(klass, obj->klass) 成立返回对象，否则 null（isinst）。</summary>
    IsInst,
    /// <summary>dmb ish：内存屏障（Thread.MemoryBarrier / volatile）。</summary>
    MemoryBarrier,
    /// <summary>以 C++ 异常 Il2CppExceptionWrapper 抛出 x0 中的托管异常对象（重新抛出，不更新堆栈）。</summary>
    Rethrow,
    /// <summary>__clang_call_terminate：开始捕获后调用 std::terminate。</summary>
    Terminate,
    /// <summary>libunwind _Unwind_Resume：清理落地块结束后继续展开。</summary>
    UnwindResume,
    /// <summary>确保 MethodInfo 的 rgctx_data 已初始化（共享泛型方法），返回参数本身。</summary>
    InitMethodRgctx,
    /// <summary>数组元素地址：arr + 0x20 + index × klass->element_size。</summary>
    ArrayElementAddress,
    /// <summary>实例字段数据地址：obj + FieldInfo->offset（值类型减对象头）。</summary>
    FieldAddress,
    /// <summary>导入的 C/C++ 运行时函数（memcpy、__cxa_*、libm 等）。Detail 为符号名。</summary>
    Import,
    /// <summary>其他 il2cpp_* 导出（Detail 为导出名），语义按导出 API 理解。</summary>
    Export,
    /// <summary>引用的原子比较交换，返回旧值；参数为位置、新值、比较值。</summary>
    CompareExchangeReference,
    /// <summary>引用的原子交换，返回旧值；参数为位置、新值。</summary>
    ExchangeReference,
    /// <summary>按无符号下标检查长度后读取字节数组元素，返回零扩展的字节。</summary>
    ReadByteArray,
    /// <summary>按类布局检查值缓冲区是否非空，Nullable 使用 hasValue。</summary>
    GenericHasValue,
    /// <summary>il2cpp_codegen_runtime_constrained_call(klass, method, boxBuffer, objBuffer, args, ret)：IL 的 constrained. callvirt。</summary>
    ConstrainedCall,
    /// <summary>UnBoxAny(obj, klass, storage)：IL 的 unbox.any，返回值所在位置（盒内或 storage）的地址。</summary>
    UnboxAny,
    /// <summary>il2cpp_codegen_get_executing_assembly(method)：method→klass→image→assembly 的反射对象，IL 的 Assembly.GetExecutingAssembly()。</summary>
    ExecutingAssembly,
    /// <summary>按 vtable 方法定义、类实参和请求方法的实参取得封闭的泛型虚方法。</summary>
    GenericVirtualResolver,
    /// <summary>原生泛型谓词，唯一参数是 RuntimeHelpers.IsReferenceOrContainsReferences&lt;T&gt; 的 MethodInfo。</summary>
    ReferenceOrContainsReferences,
    /// <summary>il2cpp_codegen_resolve_icall(const char*)：解析内部调用入口，返回函数指针；为空时抛出 MissingMethodException。</summary>
    ResolveIcall,
    /// <summary>il2cpp_codegen_get_thread_static_data(Il2CppClass*)：取得当前线程的线程静态字段块指针。</summary>
    ThreadStaticData,
}
