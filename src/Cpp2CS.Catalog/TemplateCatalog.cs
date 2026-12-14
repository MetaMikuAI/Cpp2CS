using Cpp2CS.Catalog.F1;
using Cpp2CS.Catalog.F2;
using Cpp2CS.Catalog.F3;
using Cpp2CS.Catalog.F4;
using Cpp2CS.Catalog.F5;
using Cpp2CS.Catalog.F6;
using Cpp2CS.Catalog.F7;
using Cpp2CS.Catalog.F11;
using Cpp2CS.Catalog.F12;
using Cpp2CS.Kernel.Vocabulary;

namespace Cpp2CS.Catalog;

/// <summary>
/// 已注册的全部目录模板识别器集合（每个识别器对应 catalog/ 下带出处的目录项）。
/// 只依赖词汇接口、托管模型与运行时数据，不含任何 IR、存储编号或平台分支。
/// </summary>
public static class TemplateCatalog
{
    public static IReadOnlyList<IRecognizer> All() =>
    [
        // F1: 元数据守卫与槽读取
        new MetadataGuardRecognizer(),
        new InlineMetadataInitRecognizer(),

        // F2: 类初始化检查
        new ClassInitGuardRecognizer(),
        new ClassInitCallRecognizer(),

        // F3: 判空、越界、抛出
        new NullCheckRecognizer(),
        new BoundsCheckRecognizer(),
        new ThrowIfRecognizer(),
        new ThrowHelperRecognizer(),

        // F4: 类型检查与转换
        new IsInstCallRecognizer(),
        new IsAssignableFromCallRecognizer(),
        new TypeHierarchyCheckRecognizer(),
        new TypeHierarchyThrowRecognizer(),

        // F5: 虚调用、接口调用、委托
        new VirtualCallRecognizer(),
        new InterfaceDispatchRecognizer(),
        new InterfaceCallRecognizer(),
        new DelegateCallRecognizer(),
        new MethodPointerCallRecognizer(),

        // F6: 分配与构造
        new ObjectNewRecognizer(),

        // F7: 数组与写屏障
        new WriteBarrierRecognizer(),
        new NewArrayRecognizer(),
        new ArrayElementTypeCheckRecognizer(),

        // F11: 泛型虚方法与受约束直接调用
        new GenericVirtualResolveRecognizer(),
        new GenericVirtualCallRecognizer(),
        new ConstrainedDirectCallRecognizer(),

        // F12: 完全栅栏
        new MemoryBarrierRecognizer(),
    ];
}
