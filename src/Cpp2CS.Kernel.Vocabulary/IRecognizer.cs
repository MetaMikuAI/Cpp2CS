namespace Cpp2CS.Kernel.Vocabulary;

/// <summary>识别器提交事实的只写接收口；识别器只能经此产出事实，不能直接修改机器图。</summary>
public interface IFactSink
{
    void Emit(Fact fact);
}

/// <summary>
/// 模板识别器与内建识别器的统一契约。
/// 合规要求：
/// 1. 只通过 <see cref="IVocabulary"/> 读取事实，不直接访问机器图或 IR；
/// 2. 前提对求精单调：只依赖“已知为真”的正向事实，不依赖“尚未被识别”的负向状态；
/// 3. Catalog 中的识别器须以 <see cref="Id"/> 对应 catalog/ 中带出处的目录项；
/// 4. 平台条件（若头文件确实存在条件编译）仅以纯数据声明于 <see cref="PlatformCondition"/>，识别器逻辑中不得含平台分支。
/// </summary>
public interface IRecognizer
{
    /// <summary>目录项 id（与 catalog/*.md 中的 id 一致）或内建识别器标识。</summary>
    string Id { get; }

    /// <summary>所属模板族标识（如 "F1".."F12" 或 "Builtin"）。</summary>
    string Family { get; }

    /// <summary>可选的声明式平台条件标签（与目录项“平台条件”对应，null 表示无平台限制，由内核调度器统一过滤）。</summary>
    string? PlatformCondition => null;

    /// <summary>在只读分析视图上识别事实并提交到 <paramref name="sink"/>。</summary>
    void Recognize(IVocabulary vocabulary, IFactSink sink);
}
