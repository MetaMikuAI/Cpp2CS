
namespace Cpp2CS.Managed;

/// <summary>按已核实的元数据缓存访问或稳定诊断编码归类。</summary>
public static class RecoveryCategories
{
    public const string InlineConstructor = "recovery.InlineConstructor";
    public const string InlineMethodAccess = "recovery.InlineMethodAccess";
    public const string InlineFieldAccess = "recovery.InlineFieldAccess";
    public const string UncheckedAccess = "recovery.UncheckedAccess";

    public static string Of(RecoveryHole hole) => hole.MetadataCache.HasValue ? "metadata-cache" : hole.Code switch
    {
        "recovery.CompareExchangeReference" or "recovery.CreateDelegate" or "recovery.DelegateAllocation" => "call",
        "recovery.Allocations" or "recovery.ConstructionOrder" or InlineConstructor => "construction",
        InlineFieldAccess or InlineMethodAccess => "inlining",
        "recovery.CallTargets" or "recovery.CallReturn" or "recovery.MetadataInitialization" or "recovery.MetadataGuard" or "recovery.PInvokeContract" or "recovery.RuntimeOperation"
            or "x64.call-methodinfo" or "x64.call-target" or "x64.class-init" or "x64.class-init-guard"
            or "x64.metadata-guard" or "x64.metadata-helper" or "x64.metadata-initialization" => "call",
        "recovery.Memory" or "recovery.ReadLocation" or "recovery.WriteLocation" or "recovery.MemoryOrder"
            or "x64.metadata-load" or "x64.metadata-slot" => "memory",
        "recovery.Exceptions" or "recovery.ExceptionStack" or "recovery.ExceptionPropagation" => "exception",
        "recovery.StackGuard" or "x64.join-stack" => "frame",
        "recovery.Lift" or "x64.instruction" or "x64.extent" or "x64.extent-proof" or "x64.budget" => "lifting",
        "x64.handler" or "x64.unwind" => "exception",
        "x64.entry" or "x64.declaration" => "declaration",
        "recovery.JumpTables" or "x64.loop" or "x64.loop-state" or "x64.return" or "x64.condition" => "control-flow",
        "recovery.Idioms" or "recovery.PromotedMetadata" or "recovery.GenericContext" => "normalization",
        "recovery.Build" or "recovery.Check" or "recovery.Edge" or "recovery.Invocation" or "recovery.Translate" or "recovery.TranslateCall" => "control-flow",
        "recovery.BuildExceptionBody" or "recovery.ExceptionCopies" or "recovery.ExceptionEdge" or "recovery.RouteExceptionSources" => "exception",
        "recovery.BoxFrame" or "recovery.FrameSlots" or "recovery.ProveFrameInitialization" => "frame",
        "recovery.LowerSharedValues" or "recovery.SharedAddress" or "recovery.SharedValue" => "generic",
        "recovery.ArrayElementCheck" or "recovery.ArrayStructLocation" or "recovery.FrameLocation" or "recovery.Index" or "recovery.Location" or "recovery.StructAddress" or UncheckedAccess => "memory",
        "recovery.Prepare" or "x64.abi" or "x64.call-abi" => "signature",
        "recovery.Compose" or "recovery.DefineFragment" or "recovery.IndirectInvocation" or "recovery.InsertedFragment" or "recovery.Pack" or "recovery.ProveReturnBuffer" or "recovery.RegisterStructArgument" or "recovery.Run" or "recovery.Slice" or "recovery.StructReturn" => "struct",
        "recovery.Binary" or "recovery.CheckFloatingConstructorOrder" or "recovery.Coerce" or "recovery.Comparison" or "recovery.Conversion" or "recovery.FloatingNegation" or "recovery.InferTypes" or "recovery.LocalOf" or "recovery.Recover" or "recovery.Truth" or "recovery.Variable" or "recovery.variable-type" => "type",
        _ => "unclassified",
    };
}
