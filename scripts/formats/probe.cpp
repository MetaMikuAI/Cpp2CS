// 打印一个 Unity 版本的 libil2cpp 头文件里各结构的字段偏移，每行“名字 值”。HEADER 由命令行给出。
// 同一个字段在各版本里改过名，按次序取第一个存在的；一个都没有时不打印。
#include <cstddef>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <type_traits>
#include HEADER

template <class M, class T> size_t at(M T::*member) {
    alignas(16) static unsigned char memory[sizeof(T)];
    auto* whole = reinterpret_cast<T*>(memory);
    return reinterpret_cast<const volatile unsigned char*>(&(whole->*member)) - memory;
}

#define HAS(S, f) requires(S s) { &s.f; }
#define F1(name, S, a) template <class T> void name##_() { if constexpr (HAS(T, a)) printf(#name " %zu\n", at(&T::a)); } static int name##_run = (name##_<S>(), 0);
#define F2(name, S, a, b) template <class T> void name##_() { if constexpr (HAS(T, a)) printf(#name " %zu\n", at(&T::a)); \
    else if constexpr (HAS(T, b)) printf(#name " %zu\n", at(&T::b)); } static int name##_run = (name##_<S>(), 0);
// 位域：BYTE 只给出所在字节，FLAG 另外给出在这个字节里的掩码。
#define BYTE(name, S, a) template <class T> void name##_() { if constexpr (requires(T t) { t.a = 1; }) { \
    alignas(16) unsigned char m[sizeof(T)] = {}; reinterpret_cast<T*>(m)->a = 1; \
    for (size_t i = 0; i < sizeof m; i++) if (m[i]) { printf(#name " %zu\n", i); break; } } } static int name##_run = (name##_<S>(), 0);
#define FLAG(name, S, a) template <class T> void name##_() { if constexpr (requires(T t) { t.a = 1; }) { \
    alignas(16) unsigned char m[sizeof(T)] = {}; reinterpret_cast<T*>(m)->a = 1; \
    for (size_t i = 0; i < sizeof m; i++) if (m[i]) { printf(#name " %zu\n" #name "Mask %d\n", i, m[i]); break; } } } static int name##_run = (name##_<S>(), 0);
#define SIZE(name, S) static int name##_run = (printf(#name " %zu\n", sizeof(S)), 0);

F1(ObjectKlass, Il2CppObject, klass)
F1(ObjectMonitor, Il2CppObject, monitor)
SIZE(ObjectHeaderSize, Il2CppObject)
F1(ArrayBounds, Il2CppArray, bounds)
F1(ArrayMaxLength, Il2CppArray, max_length)
SIZE(ArrayData, Il2CppArray)
SIZE(ArrayBoundSize, Il2CppArrayBounds)
F1(ArrayBoundLength, Il2CppArrayBounds, length)
F1(ArrayBoundLowerBound, Il2CppArrayBounds, lower_bound)
F1(StringLength, Il2CppString, length)
F1(StringChars, Il2CppString, chars)

F1(ClassImage, Il2CppClass, image)
F1(ClassByvalArg, Il2CppClass, byval_arg)
F1(ClassElementClass, Il2CppClass, element_class)
F1(ClassCastClass, Il2CppClass, castClass)
F1(ClassDeclaringType, Il2CppClass, declaringType)
F1(ClassParent, Il2CppClass, parent)
F1(ClassGenericClass, Il2CppClass, generic_class)
F2(ClassTypeMetadataHandle, Il2CppClass, typeMetadataHandle, typeDefinition)
F1(ClassKlass, Il2CppClass, klass)
F1(ClassFields, Il2CppClass, fields)
F1(ClassMethods, Il2CppClass, methods)
F1(ClassNestedTypes, Il2CppClass, nestedTypes)
F1(ClassImplementedInterfaces, Il2CppClass, implementedInterfaces)
F1(ClassInterfaceOffsets, Il2CppClass, interfaceOffsets)
F1(ClassStaticFields, Il2CppClass, static_fields)
F2(ClassRgctxData, Il2CppClass, rgctx_data, init_data)
F1(ClassTypeHierarchy, Il2CppClass, typeHierarchy)
F1(ClassUnityUserData, Il2CppClass, unity_user_data)
F1(ClassInitializationExceptionGCHandle, Il2CppClass, initializationExceptionGCHandle)
F1(ClassCctorStarted, Il2CppClass, cctor_started)
F2(ClassCctorFinishedOrNoCctor, Il2CppClass, cctor_finished_or_no_cctor, cctor_finished)
F1(ClassCctorThread, Il2CppClass, cctor_thread)
F2(ClassGenericContainerHandle, Il2CppClass, genericContainerHandle, genericContainerIndex)
F1(ClassInstanceSize, Il2CppClass, instance_size)
F1(ClassStackSlotSize, Il2CppClass, stack_slot_size)
F1(ClassActualSize, Il2CppClass, actualSize)
F1(ClassElementSize, Il2CppClass, element_size)
F1(ClassNativeSize, Il2CppClass, native_size)
F1(ClassStaticFieldsSize, Il2CppClass, static_fields_size)
F1(ClassThreadStaticFieldsSize, Il2CppClass, thread_static_fields_size)
F1(ClassThreadStaticFieldsOffset, Il2CppClass, thread_static_fields_offset)
F1(ClassFlags, Il2CppClass, flags)
F1(ClassToken, Il2CppClass, token)
F1(ClassMethodCount, Il2CppClass, method_count)
F1(ClassVtableCount, Il2CppClass, vtable_count)
F1(ClassInterfacesCount, Il2CppClass, interfaces_count)
F1(ClassInterfaceOffsetsCount, Il2CppClass, interface_offsets_count)
F1(ClassTypeHierarchyDepth, Il2CppClass, typeHierarchyDepth)
F1(ClassGenericRecursionDepth, Il2CppClass, genericRecursionDepth)
F1(ClassRank, Il2CppClass, rank)
F1(ClassMinimumAlignment, Il2CppClass, minimumAlignment)
F1(ClassPackingSize, Il2CppClass, packingSize)
BYTE(ClassBitflags1, Il2CppClass, initialized_and_no_error)
BYTE(ClassBitflags2, Il2CppClass, is_vtable_initialized)
FLAG(ClassHasCctor, Il2CppClass, has_cctor)
// 没有静态构造函数的类也把“已完成”置位之后，内联的初始化检查只看这一个标志；之前先看 has_cctor。
template <class T> int classInitTestsHasCctor() { if constexpr (HAS(T, cctor_finished_or_no_cctor)) return 0; else return 1; }
static int classInitRun = (printf("ClassInitTestsHasCctor %d\n", classInitTestsHasCctor<Il2CppClass>()), 0);
F1(ClassVtable, Il2CppClass, vtable)

SIZE(VirtualInvokeDataSize, VirtualInvokeData)
F1(VirtualInvokeDataMethod, VirtualInvokeData, method)
SIZE(InterfaceOffsetPairSize, Il2CppRuntimeInterfaceOffsetPair)
F1(InterfaceOffsetPairOffset, Il2CppRuntimeInterfaceOffsetPair, offset)

F1(MethodPointer, MethodInfo, methodPointer)
F1(MethodVirtualPointer, MethodInfo, virtualMethodPointer)
F1(MethodInvoker, MethodInfo, invoker_method)
F1(MethodName, MethodInfo, name)
F2(MethodKlass, MethodInfo, klass, declaring_type)
F1(MethodReturnType, MethodInfo, return_type)
F1(MethodParameters, MethodInfo, parameters)
F1(MethodRgctxData, MethodInfo, rgctx_data)
F1(MethodGenericMethod, MethodInfo, genericMethod)
F1(MethodToken, MethodInfo, token)
F1(MethodFlags, MethodInfo, flags)
F1(MethodIflags, MethodInfo, iflags)
F1(MethodSlot, MethodInfo, slot)
F1(MethodParametersCount, MethodInfo, parameters_count)
BYTE(MethodBitflags, MethodInfo, is_generic)
SIZE(MethodInfoSize, MethodInfo)

F1(ImageAssembly, Il2CppImage, assembly)
F1(FieldName, FieldInfo, name)
F1(FieldType, FieldInfo, type)
F1(FieldParent, FieldInfo, parent)
F1(FieldOffset, FieldInfo, offset)
F1(FieldToken, FieldInfo, token)
SIZE(FieldInfoSize, FieldInfo)

F1(DelegateMethodPtr, Il2CppDelegate, method_ptr)
F1(DelegateInvokeImpl, Il2CppDelegate, invoke_impl)
F1(DelegateTarget, Il2CppDelegate, target)
F1(DelegateMethod, Il2CppDelegate, method)
F2(DelegateMethodCode, Il2CppDelegate, method_code, invoke_impl_this)

F1(CodeReversePInvokeCount, Il2CppCodeRegistration, reversePInvokeWrapperCount)
F1(CodeReversePInvoke, Il2CppCodeRegistration, reversePInvokeWrappers)
F1(CodeGenericMethodCount, Il2CppCodeRegistration, genericMethodPointersCount)
F1(CodeGenericMethods, Il2CppCodeRegistration, genericMethodPointers)
F1(CodeGenericAdjustors, Il2CppCodeRegistration, genericAdjustorThunks)
F1(CodeInvokerCount, Il2CppCodeRegistration, invokerPointersCount)
F1(CodeInvokers, Il2CppCodeRegistration, invokerPointers)
F2(CodeUnresolvedCount, Il2CppCodeRegistration, unresolvedIndirectCallCount, unresolvedVirtualCallCount)
F1(CodeUnresolvedVirtual, Il2CppCodeRegistration, unresolvedVirtualCallPointers)
F1(CodeUnresolvedInstance, Il2CppCodeRegistration, unresolvedInstanceCallPointers)
F1(CodeUnresolvedStatic, Il2CppCodeRegistration, unresolvedStaticCallPointers)
F1(CodeInteropCount, Il2CppCodeRegistration, interopDataCount)
F1(CodeInterop, Il2CppCodeRegistration, interopData)
F1(CodeModuleCount, Il2CppCodeRegistration, codeGenModulesCount)
F1(CodeModules, Il2CppCodeRegistration, codeGenModules)
SIZE(CodeRegistrationSize, Il2CppCodeRegistration)

F1(ModuleName, Il2CppCodeGenModule, moduleName)
F1(ModuleMethodCount, Il2CppCodeGenModule, methodPointerCount)
F1(ModuleMethods, Il2CppCodeGenModule, methodPointers)
F1(ModuleAdjustorCount, Il2CppCodeGenModule, adjustorThunkCount)
F1(ModuleAdjustors, Il2CppCodeGenModule, adjustorThunks)
F1(ModuleInvokerIndices, Il2CppCodeGenModule, invokerIndices)
F1(ModuleReversePInvokeCount, Il2CppCodeGenModule, reversePInvokeWrapperCount)
F1(ModuleReversePInvokeIndices, Il2CppCodeGenModule, reversePInvokeWrapperIndices)
F1(ModuleRgctxRangeCount, Il2CppCodeGenModule, rgctxRangesCount)
F1(ModuleRgctxRanges, Il2CppCodeGenModule, rgctxRanges)
F1(ModuleRgctxCount, Il2CppCodeGenModule, rgctxsCount)
F1(ModuleRgctxs, Il2CppCodeGenModule, rgctxs)
F1(ModuleInitializer, Il2CppCodeGenModule, moduleInitializer)

F1(RegistrationGenericClassCount, Il2CppMetadataRegistration, genericClassesCount)
F1(RegistrationGenericInstCount, Il2CppMetadataRegistration, genericInstsCount)
F1(RegistrationGenericInsts, Il2CppMetadataRegistration, genericInsts)
F1(RegistrationGenericMethodTableCount, Il2CppMetadataRegistration, genericMethodTableCount)
F1(RegistrationGenericMethodTable, Il2CppMetadataRegistration, genericMethodTable)
F1(RegistrationTypeCount, Il2CppMetadataRegistration, typesCount)
F1(RegistrationTypes, Il2CppMetadataRegistration, types)
F1(RegistrationMethodSpecCount, Il2CppMetadataRegistration, methodSpecsCount)
F1(RegistrationMethodSpecs, Il2CppMetadataRegistration, methodSpecs)
F1(RegistrationFieldOffsetCount, Il2CppMetadataRegistration, fieldOffsetsCount)
F1(RegistrationFieldOffsets, Il2CppMetadataRegistration, fieldOffsets)
F1(RegistrationTypeSizeCount, Il2CppMetadataRegistration, typeDefinitionsSizesCount)
F1(RegistrationTypeSizes, Il2CppMetadataRegistration, typeDefinitionsSizes)
F1(RegistrationUsageCount, Il2CppMetadataRegistration, metadataUsagesCount)
F1(RegistrationUsages, Il2CppMetadataRegistration, metadataUsages)
SIZE(MetadataRegistrationSize, Il2CppMetadataRegistration)

SIZE(GenericMethodRowSize, Il2CppGenericMethodFunctionsDefinitions)
template <class T> void adjustorColumn() { if constexpr (requires(T t) { t.indices.adjustorThunkIndex; }) printf("GenericMethodRowAdjustor %zu\n", offsetof(T, indices.adjustorThunkIndex));
    else if constexpr (requires(T t) { t.indices.adjustorThunk; }) printf("GenericMethodRowAdjustor %zu\n", offsetof(T, indices.adjustorThunk)); }
static int adjustorColumnRun = (adjustorColumn<Il2CppGenericMethodFunctionsDefinitions>(), 0);
SIZE(MethodSpecSize, Il2CppMethodSpec)
#ifdef HAS_ADJUSTOR_PAIR
SIZE(AdjustorPairSize, Il2CppTokenAdjustorThunkPair)
#endif
SIZE(ReversePInvokeTupleSize, Il2CppTokenIndexMethodTuple)
F1(ReversePInvokeTupleGenericMethod, Il2CppTokenIndexMethodTuple, __genericMethodIndex)
SIZE(TokenRangeSize, Il2CppTokenRangePair)
SIZE(InteropSize, Il2CppInteropData)
F1(InteropType, Il2CppInteropData, type)
SIZE(RgctxSize, Il2CppRGCTXDefinition)
F1(RgctxData, Il2CppRGCTXDefinition, data)
// 条目的内容是写在定义里，还是另有一处由指针指着。
static int rgctxRun = (printf("RgctxIndirect %d\n", std::is_pointer_v<decltype(Il2CppRGCTXDefinition::data)> ? 1 : 0), 0);
SIZE(TypeSize, Il2CppType)
F1(GenericClassType, Il2CppGenericClass, type)
static int genericClassRun = (printf("GenericClassArguments %zu\n", offsetof(Il2CppGenericClass, context.class_inst)), 0);
F1(ArrayTypeElement, Il2CppArrayType, etype)
F1(ArrayTypeRank, Il2CppArrayType, rank)
F1(GenericInstArguments, Il2CppGenericInst, type_argv)
SIZE(GenericInstSize, Il2CppGenericInst)
// Il2CppType 的标志位：从第 8 字节起的 32 位里各在第几位。
#define TYPEBIT(name, field) template <class T> void name##_() { if constexpr (requires(T t) { t.field = 1; }) { alignas(16) unsigned char m[sizeof(T)] = {}; \
    reinterpret_cast<T*>(m)->field = 1; uint32_t bits; memcpy(&bits, m + 8, 4); printf(#name " %d\n", __builtin_ctz(bits)); } } static int name##_run = (name##_<Il2CppType>(), 0);
TYPEBIT(TypeKindBit, type)
TYPEBIT(TypeModifiersBit, num_mods)
TYPEBIT(TypeByrefBit, byref)
TYPEBIT(TypePinnedBit, pinned)
TYPEBIT(TypeValueTypeBit, valuetype)

int main() {}
