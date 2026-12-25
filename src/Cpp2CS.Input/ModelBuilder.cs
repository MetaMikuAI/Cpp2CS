#nullable enable
using System;
using System.Buffers.Binary;
using System.Collections.Generic;
using System.IO;
using System.Linq;
using System.Reflection;
using Cpp2CS.Image;
using Cpp2CS.Model;
using Cpp2CS.Runtime;

namespace Cpp2CS.Input
{
    /// <summary>从磁盘上的二进制与 global-metadata.dat 建立 <see cref="ProgramModel"/>。两者的结构由 <see cref="Il2CppFormat"/> 给出，这里不判断版本。</summary>
    public sealed class ModelBuilder
    {
        private readonly MetadataFile metadata;
        private readonly Il2CppFormat format;
        private readonly RuntimeTables runtime;
        private readonly ImageDocument image;
        private readonly TypeDef[] types;
        private readonly ulong[] typePointers;
        private readonly MetadataTable typeRows, methodRows, fieldRows, imageRows, assemblyRows, containerRows, parameterRows;
        private readonly int[] constraints;
        private readonly Dictionary<ulong, TypeRef> converted = [];
        private readonly Dictionary<int, GenericParameterDef> genericParameters = new();

        /// <summary>定位到的 Il2CppCodeRegistration / Il2CppMetadataRegistration 虚拟地址。</summary>
        public ulong CodeRegistration { get; }
        public ulong MetadataRegistration { get; }

        /// <summary>元数据文件头与注册表都相符的格式。它们的元数据和注册表相同，只有运行时结构不同。</summary>
        public IReadOnlyList<Il2CppFormat> Formats { get; }

        internal RuntimeTables Runtime => runtime;

        private ModelBuilder(MetadataFile metadata, ImageDocument image, RegistrationLocation location)
        {
            this.metadata = metadata;
            this.image = image;
            CodeRegistration = location.Code;
            MetadataRegistration = location.Metadata;
            Formats = location.Formats;
            format = Formats[0];
            runtime = new(image, format, location.Code, location.Metadata);
            typePointers = runtime.TypePointers();
            metadata.SetTypeCount(typePointers.Length);
            typeRows = metadata.Table("typeDefinitions", "Type");
            methodRows = metadata.Table("methods", "Method");
            fieldRows = metadata.Table("fields", "Field");
            imageRows = metadata.Table("images", "Image");
            assemblyRows = metadata.Table("assemblies", "Assembly");
            containerRows = metadata.Table("genericContainers", "GenericContainer");
            parameterRows = metadata.Table("genericParameters", "GenericParameter");
            constraints = metadata.Indices("genericParameterConstraints", "GenericConstraint");
            types = new TypeDef[typeRows.Count];
        }

        public static (ProgramModel Model, ModelBuilder Builder) Load(string binaryPath, string metadataPath, string? symbolsPath = null)
        {
            var metadata = MetadataFile.Open(metadataPath);
            var image = ImageDocument.Load(binaryPath, symbolsPath);
            var builder = new ModelBuilder(metadata, image, RegistrationFinder.Find(image, metadata));
            return (builder.Build(), builder);
        }

        private string String(int index) => metadata.String(index);

        private static int DecodePackingSize(int bitfield)
        {
            var encoded = (bitfield >> 6) & 15;
            if (encoded > 8) throw new InvalidDataException($"未知 packing 编码 {encoded}");
            return encoded == 0 ? 0 : 1 << (encoded - 1);
        }

        private ProgramModel Build()
        {
            foreach (var imageRow in imageRows.Rows)
            {
                var assembly = String(imageRow["nameIndex"]);
                foreach (var i in Enumerable.Range(imageRow["typeStart"], imageRow["typeCount"]))
                {
                    var row = typeRows[i];
                    var bits = row["bitfield"];
                    types[i] = new TypeDef
                    {
                        Index = i,
                        Assembly = assembly,
                        Namespace = String(row["namespaceIndex"]),
                        Name = String(row["nameIndex"]),
                        Token = row.U32("token"),
                        Attributes = (TypeAttributes)row["flags"],
                        IsValueType = (bits & 1) != 0,
                        IsEnum = (bits & 2) != 0,
                        PackingSize = DecodePackingSize(bits),
                        ClassSizeIsDefault = ((bits >> 11) & 1) != 0,
                    };
                }
            }
            if (types.Any(t => t is null)) throw new InvalidDataException("存在不属于任何 image 的类型定义");
            for (var i = 0; i < types.Length; i++)
                if (typeRows[i]["declaringTypeIndex"] is >= 0 and var declaring) types[i].DeclaringType = Definition(TypeAt(declaring));

            var fields = new FieldDef[fieldRows.Count];
            var methods = new MethodDef[methodRows.Count];
            var interfaces = metadata.Indices("interfaces", "Interface");
            var nested = metadata.Indices("nestedTypes", "NestedType");
            var parameterDefinitions = metadata.Table("parameters", "Parameter");
            var fieldDefaults = Defaults("fieldDefaultValues", "FieldDefault", "fieldIndex");
            var parameterDefaults = Defaults("parameterDefaultValues", "ParameterDefault", "parameterIndex");
            var fieldOffsets = runtime.MetadataArray("RegistrationFieldOffsets", "RegistrationFieldOffsetCount");
            var code = runtime.ModuleMethods();
            for (var i = 0; i < types.Length; i++)
            {
                var row = typeRows[i];
                var type = types[i];
                if (row["genericContainerIndex"] is >= 0 and var container) type.GenericParameters = GenericParameters(container);
                // 没有单独一列给出枚举的底层类型时，基类一列写的就是底层类型。
                if (type.IsEnum && !typeRows.Has("elementTypeIndex")) type.BaseType = Corlib("System.Enum");
                else if (row["parentIndex"] is >= 0 and var parent) type.BaseType = Convert(TypeAt(parent));
                type.Interfaces = Range(row, "interfacesStart", "interfaces_count").Select(k => Convert(TypeAt(interfaces[k]))).ToArray();
                type.NestedTypes = Range(row, "nestedTypesStart", "nested_type_count").Select(k => types[nested[k]]).ToArray();

                var typeFields = new List<FieldDef>();
                foreach (var f in Range(row, "fieldStart", "field_count"))
                {
                    var fieldRow = fieldRows[f];
                    var fieldType = TypeAt(fieldRow["typeIndex"]);
                    var attributes = (FieldAttributes)fieldType.Attributes;
                    // 默认值项的 dataIndex 为 -1 表示 null（libil2cpp 的 kDefaultValueIndexNull）
                    object? constant = null;
                    if (fieldDefaults.TryGetValue(f, out var written) && written.Data != -1) TryValue(written, out constant);
                    var offset = (attributes & FieldAttributes.Literal) != 0 ? -1 : runtime.FieldOffset(fieldOffsets[i], f - row["fieldStart"]);
                    if (offset > 0 && type.IsValueType && (attributes & FieldAttributes.Static) == 0) offset -= ObjectHeaderSize;
                    var field = new FieldDef
                    {
                        Index = f,
                        Owner = type,
                        Name = String(fieldRow["nameIndex"]),
                        Type = Convert(fieldType, ignoreByRef: true),
                        Attributes = attributes,
                        Offset = offset,
                        Constant = constant,
                        Token = fieldRow.U32("token"),
                    };
                    fields[f] = field;
                    typeFields.Add(field);
                }
                type.Fields = typeFields;

                var typeMethods = new List<MethodDef>();
                foreach (var m in Range(row, "methodStart", "method_count"))
                {
                    var methodRow = methodRows[m];
                    var token = methodRow.U32("token");
                    var method = new MethodDef
                    {
                        Index = m,
                        Owner = type,
                        Name = String(methodRow["nameIndex"]),
                        Token = token,
                        ReturnParameterToken = methodRows.Has("returnParameterToken") ? methodRow.U32("returnParameterToken") : 0,
                        Attributes = (MethodAttributes)methodRow["flags"],
                        ImplAttributes = (MethodImplAttributes)methodRow["iflags"],
                        Slot = methodRow["slot"] == ushort.MaxValue ? -1 : methodRow["slot"],
                        ReturnType = Convert(TypeAt(methodRow["returnType"])),
                        Address = code[type.Assembly][(token & 0x00FFFFFF) - 1],
                    };
                    if (methodRow["genericContainerIndex"] is >= 0 and var methodContainer) method.GenericParameters = GenericParameters(methodContainer);
                    var parameters = new ParameterDef[methodRow["parameterCount"]];
                    for (var p = 0; p < parameters.Length; p++)
                    {
                        var index = methodRow["parameterStart"] + p;
                        var parameterRow = parameterDefinitions[index];
                        var parameterType = TypeAt(parameterRow["typeIndex"]);
                        object? defaultValue = null;
                        var hasDefault = parameterDefaults.TryGetValue(index, out var written) && (written.Data == -1 || TryValue(written, out defaultValue));
                        parameters[p] = new ParameterDef(String(parameterRow["nameIndex"]), Convert(parameterType), (ParameterAttributes)parameterType.Attributes, defaultValue, hasDefault)
                        {
                            Token = parameterRow.U32("token"),
                        };
                    }
                    method.Parameters = parameters;
                    methods[m] = method;
                    typeMethods.Add(method);
                }
                type.Methods = typeMethods;
            }

            var propertyRows = metadata.Table("properties", "Property");
            var eventRows = metadata.Table("events", "Event");
            var properties = new PropertyDef[propertyRows.Count];
            var sizes = runtime.MetadataArray("RegistrationTypeSizes", "RegistrationTypeSizeCount");
            for (var i = 0; i < types.Length; i++)
            {
                var row = typeRows[i];
                var firstMethod = row["methodStart"];
                MethodDef? Accessor(int index) => index >= 0 ? methods[firstMethod + index] : null;
                types[i].Properties = Range(row, "propertyStart", "property_count").Select(k =>
                {
                    var property = propertyRows[k];
                    return properties[k] = new PropertyDef
                    {
                        Name = String(property["nameIndex"]),
                        Attributes = (PropertyAttributes)property["attrs"],
                        Token = property.U32("token"),
                        Getter = Accessor(property["get"]),
                        Setter = Accessor(property["set"]),
                    };
                }).ToArray();
                types[i].Events = Range(row, "eventStart", "event_count").Select(k =>
                {
                    var definition = eventRows[k];
                    var eventType = TypeAt(definition["typeIndex"]);
                    return new EventDef
                    {
                        Name = String(definition["nameIndex"]),
                        Type = Convert(eventType),
                        Attributes = (EventAttributes)eventType.Attributes,
                        Token = definition.U32("token"),
                        Add = Accessor(definition["add"]),
                        Remove = Accessor(definition["remove"]),
                        Raise = Accessor(definition["raise"]),
                    };
                }).ToArray();
                // Il2CppTypeDefinitionSizes.instance_size：值类型也按装箱对象计（含对象头）
                if (i < sizes.Length && sizes[i] != 0)
                {
                    var instanceSize = (int)runtime.U32(sizes[i]);
                    types[i].Size = types[i].IsValueType ? instanceSize - ObjectHeaderSize : instanceSize;
                }
            }

            var runtimeTypes = typePointers.Select(p => Convert(runtime.TypeAt(p))).ToArray();
            var instances = runtime.MetadataArray("RegistrationGenericInsts", "RegistrationGenericInstCount");
            TypeRef[] Instance(int index) => index >= 0 ? Instantiation(instances[index]) : [];
            var methodSpecs = runtime.MethodSpecs().Select(spec => new MethodRef(methods[spec.Method], Instance(spec.TypeArguments), Instance(spec.MethodArguments))).ToArray();
            var fieldRefs = metadata.Table("fieldRefs", "FieldRef").Rows.Select(r =>
            {
                var owner = Convert(TypeAt(r["typeIndex"]));
                var definition = owner is DefinitionRef d ? d.Definition : throw new InvalidDataException($"FieldRef 所有者不是类型定义：{owner}");
                return new FieldRef(fields[typeRows[definition.Index]["fieldStart"] + r["fieldIndex"]], owner);
            }).ToArray();
            var literals = StringLiterals();

            ReadInitialValues(fields, fieldDefaults);

            var assemblies = imageRows.Rows.Select(imageRow =>
            {
                var name = assemblyRows[imageRow["assemblyIndex"]];
                var (major, minor, build, revision) = (name["aname.major"], name["aname.minor"], name["aname.build"], name["aname.revision"]);
                return new AssemblyDef
                {
                    Name = String(imageRow["nameIndex"]),
                    AssemblyName = String(name["aname.nameIndex"]),
                    // 生成的程序集（__Generated）的 build/revision 为 -1
                    Version = build < 0 ? new Version(major, minor) : new Version(major, minor, build, revision),
                    Culture = String(name["aname.cultureIndex"]),
                    PublicKey = PublicKey(name),
                    Types = Range(imageRow, "typeStart", "typeCount").Select(k => types[k]).ToArray(),
                };
            }).ToArray();
            ReadReferences(assemblies);
            ReadCustomAttributes(assemblies, methods, fields, properties);
            foreach (var field in fields)
                field.IsThreadStatic = field.CustomAttributes.Any(a => a.Constructor.Owner.FullName == "System.ThreadStaticAttribute"
                    && a.Constructor.Owner.Assembly == "mscorlib.dll");

            var model = new ProgramModel
            {
                Image = image,
                MetadataVersion = metadata.Version,
                Il2CppVersion = format.GeneratorVersion,
                Assemblies = assemblies,
                Types = types,
                Methods = methods,
                Fields = fields,
                RuntimeTypes = runtimeTypes,
                MethodSpecs = methodSpecs,
                FieldRefs = fieldRefs,
                StringLiterals = literals,
                Code = CodeOwners(methods, methodSpecs),
            };

            var vtable = metadata.Indices("vtableMethods", "VTable");
            var interfaceOffsets = metadata.Table("interfaceOffsets", "InterfaceOffset");
            for (var i = 0; i < types.Length; i++)
            {
                var row = typeRows[i];
                types[i].VTable = Range(row, "vtableStart", "vtable_count").Select(k =>
                {
                    var encoded = (uint)vtable[k];
                    // 编码种类 0 为空槽位（写作 1）
                    if (encoded >> 29 == 0) return null;
                    var usage = model.DecodeToken(encoded >> 29, (encoded & 0x1FFFFFFF) >> 1);
                    return usage?.Value as MethodRef ?? throw new InvalidDataException($"vtable 槽位编码无法解析：0x{encoded:x}");
                }).ToArray();
                types[i].InterfaceOffsets = Range(row, "interfaceOffsetsStart", "interface_offsets_count").Select(k => interfaceOffsets[k])
                    .Select(pair => (Convert(TypeAt(pair["interfaceTypeIndex"])), pair["offset"])).ToArray();
            }
            // 抽象虚方法没有代码入口，元数据虚表可留空；托管 callvirt 仍需其声明与槽位。
            foreach (var type in types)
            {
                var table = type.VTable.ToArray();
                for (var current = new DefinitionRef(type, type.GenericParameters.Select(p => (TypeRef)new GenericParameterRef(p.Name, false, p.Position) { Parameter = p }).ToArray());
                    current is not null; current = current.Definition.BaseType?.Substitute(current.Arguments, []) as DefinitionRef)
                    foreach (var method in current.Definition.Methods.Where(m => m.IsVirtual && m.Slot >= 0 && m.Slot < table.Length))
                        if (table[method.Slot] is null && method.IsAbstract)
                            table[method.Slot] = new MethodRef(method, current.Arguments, []);
                type.VTable = table;
            }
            return model;
        }

        /// <summary>一段由起点和个数给出的行号。没有时起点可以是任意值。</summary>
        private static IEnumerable<int> Range(MetadataRow row, string start, string count) => row[count] is > 0 and var length ? Enumerable.Range(row[start], length) : [];

        private RuntimeType TypeAt(int index) => runtime.TypeAt(typePointers[index]);

        private Dictionary<int, (int Type, int Data)> Defaults(string section, string table, string key) =>
            metadata.Table(section, table).Rows.ToDictionary(r => r[key], r => (r["typeIndex"], r["dataIndex"]));

        private bool TryValue((int Type, int Data) written, out object? value) =>
            new ValueReader(metadata.Data("fieldAndParameterDefaultValueData", written.Data), Compressed).TryScalar(TypeAt(written.Type).Kind, out value);

        /// <summary>值从特性写成数据的版本起改用压缩编码。</summary>
        private bool Compressed => metadata.Has("attributeData");

        /// <summary>字符串常量。没有长度列时长度由下一项的起点得出，表末另有一项只给出终点。</summary>
        private string[] StringLiterals()
        {
            var rows = metadata.Table("stringLiterals", "StringLiteral");
            var written = rows.Has("length");
            return Enumerable.Range(0, written ? rows.Count : Math.Max(rows.Count - 1, 0)).Select(i =>
            {
                var start = rows[i]["dataIndex"];
                return System.Text.Encoding.UTF8.GetString(metadata.Data("stringLiteralData", start)[..(written ? rows[i]["length"] : rows[i + 1]["dataIndex"] - start)]);
            }).ToArray();
        }

        /// <summary>
        /// 公钥在字符串区按 blob 存放：压缩长度 + 原始字节（中间可能有 0，不能按字符串读）。
        /// 用 SHA-1 末 8 字节倒序与元数据里的公钥标记核对。
        /// </summary>
        private byte[] PublicKey(MetadataRow name)
        {
            var reader = new ValueReader(metadata.Data("strings", name["aname.publicKeyIndex"]), compressed: true);
            var key = reader.Bytes((int)reader.CompressedUInt32()).ToArray();
            var token = key.Length == 0 ? new byte[8] : System.Security.Cryptography.SHA1.HashData(key)[^8..].Reverse().ToArray();
            if (!name.Bytes("aname.public_key_token").SequenceEqual(token))
                throw new InvalidDataException($"{String(name["aname.nameIndex"])} 的公钥与公钥标记不符");
            return key;
        }

        private Dictionary<ulong, IReadOnlyList<CodeOwner>> CodeOwners(MethodDef[] methods, MethodRef[] methodSpecs)
        {
            var owners = new Dictionary<ulong, List<CodeOwner>>();
            void Add(ulong address, CodeOwner owner)
            {
                if (address == 0) return;
                if (!owners.TryGetValue(address, out var list)) owners.Add(address, list = []);
                list.Add(owner);
            }
            foreach (var method in methods) Add(method.Address, new CodeOwner(new MethodRef(method, [], []), false));
            var instances = runtime.CodeArray("CodeGenericMethods", "CodeGenericMethodCount");
            foreach (var (spec, method, _) in runtime.GenericMethods()) Add(instances[method], new CodeOwner(methodSpecs[spec], true));
            return owners.ToDictionary(p => p.Key, p => (IReadOnlyList<CodeOwner>)p.Value);
        }

        private int ObjectHeaderSize => image.Architecture is Cpp2CS.Model.Architecture.Arm64 or Cpp2CS.Model.Architecture.X64 ? 16 : throw new NotSupportedException(image.Architecture.ToString());

        private IReadOnlyList<GenericParameterDef> GenericParameters(int containerIndex)
        {
            var container = containerRows[containerIndex];
            return Enumerable.Range(container["genericParameterStart"], container["type_argc"]).Select(GenericParameter).ToArray();
        }

        private GenericParameterDef GenericParameter(int index)
        {
            if (genericParameters.TryGetValue(index, out var cached)) return cached;
            var parameter = parameterRows[index];
            var result = new GenericParameterDef
            {
                Name = String(parameter["nameIndex"]),
                Position = parameter["num"],
                Attributes = (GenericParameterAttributes)parameter["flags"],
            };
            genericParameters[index] = result;
            result.Constraints = Range(parameter, "constraintsStart", "constraintsCount").Select(c => Convert(TypeAt(constraints[c]))).ToArray();
            return result;
        }

        /// <summary>程序集之间的引用：每个程序集在引用表里占一段，表项是程序集编号；没有引用时长度为 0。</summary>
        private void ReadReferences(AssemblyDef[] assemblies)
        {
            var references = metadata.Indices("referencedAssemblies", "AssemblyReference");
            var byAssembly = imageRows.Rows.Select((image, i) => (Index: image["assemblyIndex"], Assembly: assemblies[i])).ToDictionary(p => p.Index, p => p.Assembly);
            for (var i = 0; i < assemblies.Length; i++)
            {
                var definition = assemblyRows[imageRows[i]["assemblyIndex"]];
                assemblies[i].References = Range(definition, "referencedAssemblyStart", "referencedAssemblyCount").Select(r => byAssembly[references[r]]).ToArray();
            }
            // 每个程序集都用得到核心库。沿引用到不了核心库，说明引用表不全：转发用的程序集被裁掉了，或者生成的程序集没有登记引用。当作没有这项信息。
            if (assemblies.FirstOrDefault(a => a.Types.Any(t => t.FullName == "System.Object")) is { } core)
            {
                var incomplete = assemblies.Where(a => !a.CanReach(core)).ToHashSet();
                // 全部重新设一遍：刚才算过的可达集合不再成立。
                foreach (var assembly in assemblies) assembly.References = incomplete.Contains(assembly) ? null : assembly.References;
            }
        }

        /// <summary>
        /// 自定义特性：每个 image 有一段区间表，按令牌给出这个元素的特性在哪里。较新的格式把构造函数和实参都写成数据；
        /// 更早的格式只写特性的类型，实参在生成的构造代码里，这时只还原不会有实参的特性。
        /// </summary>
        private void ReadCustomAttributes(AssemblyDef[] assemblies, MethodDef[] methods, FieldDef[] fields, PropertyDef[] properties)
        {
            var written = metadata.Has("attributeData");
            var ranges = written ? metadata.Table("attributeDataRanges", "AttributeRange") : metadata.Table("attributeTypeRanges", "AttributeTypeRange");
            var attributeTypes = written ? [] : metadata.Indices("attributeTypes", "AttributeType");
            var byToken = new Dictionary<uint, Action<IReadOnlyList<CustomAttributeDef>>>();
            for (var a = 0; a < assemblies.Length; a++)
            {
                var imageRow = imageRows[a];
                byToken.Clear();
                var assembly = assemblies[a];
                byToken[assemblyRows[imageRow["assemblyIndex"]].U32("token")] = list => assembly.CustomAttributes = list;
                foreach (var type in assembly.Types)
                {
                    byToken[type.Token] = list => type.CustomAttributes = list;
                    foreach (var field in type.Fields) byToken[field.Token] = list => field.CustomAttributes = list;
                    foreach (var method in type.Methods)
                    {
                        byToken[method.Token] = list => method.CustomAttributes = list;
                        if (method.ReturnParameterToken != 0) byToken[method.ReturnParameterToken] = list => method.ReturnAttributes = list;
                        foreach (var parameter in method.Parameters) byToken[parameter.Token] = list => parameter.CustomAttributes = list;
                    }
                    foreach (var property in type.Properties) byToken[property.Token] = list => property.CustomAttributes = list;
                    foreach (var definition in type.Events) byToken[definition.Token] = list => definition.CustomAttributes = list;
                }
                foreach (var r in Range(imageRow, "customAttributeStart", "customAttributeCount"))
                {
                    var token = ranges[r].U32("token");
                    var list = written ? ReadAttributes(Data(r), methods, fields, properties)
                        : Range(ranges[r], "start", "count").Select(k => WithoutArguments(Definition(TypeAt(attributeTypes[k])))).OfType<CustomAttributeDef>().ToList();
                    if (!byToken.TryGetValue(token, out var assign))
                        throw new InvalidDataException($"{assembly.Name} 的特性令牌 0x{token:x8} 没有对应的元素");
                    assign(list);
                }
            }

            ReadOnlySpan<byte> Data(int range) => metadata.Data("attributeData", ranges[range]["startOffset"])[..(ranges[range + 1]["startOffset"] - ranges[range]["startOffset"])];
        }

        /// <summary>只有一个构造函数、没有参数、也没有可以具名赋值的公开成员的特性类型。</summary>
        private static CustomAttributeDef? WithoutArguments(TypeDef type) =>
            type.Methods.Where(m => m.Name == ".ctor").ToArray() is [{ Parameters.Count: 0 } constructor]
                && !type.Properties.Any(p => p.Setter is { IsStatic: false }) && !type.Fields.Any(f => !f.IsStatic)
                ? new CustomAttributeDef(constructor, [], [], []) : null;

        /// <summary>一个元素的全部特性：个数、各特性的构造函数编号，然后逐个是实参、字段、属性三个个数和对应的值；字段与属性的值后面是它们在类型里的序号。</summary>
        private List<CustomAttributeDef> ReadAttributes(ReadOnlySpan<byte> data, MethodDef[] methods, FieldDef[] fields, PropertyDef[] properties)
        {
            var reader = new ValueReader(data, compressed: true);
            var constructors = new MethodDef[reader.CompressedUInt32()];
            for (var i = 0; i < constructors.Length; i++) constructors[i] = methods[reader.Int32()];
            var result = new List<CustomAttributeDef>();
            foreach (var constructor in constructors)
            {
                var arguments = new AttributeValue[reader.CompressedUInt32()];
                var namedFields = new (FieldDef, AttributeValue)[reader.CompressedUInt32()];
                var namedProperties = new (PropertyDef, AttributeValue)[reader.CompressedUInt32()];
                for (var i = 0; i < arguments.Length; i++) arguments[i] = ReadAttributeValue(ref reader);
                for (var i = 0; i < namedFields.Length; i++)
                {
                    var value = ReadAttributeValue(ref reader);
                    namedFields[i] = (fields[Member(ref reader, constructor.Owner.Index, "fieldStart")], value);
                }
                for (var i = 0; i < namedProperties.Length; i++)
                {
                    var value = ReadAttributeValue(ref reader);
                    namedProperties[i] = (properties[Member(ref reader, constructor.Owner.Index, "propertyStart")], value);
                }
                result.Add(new CustomAttributeDef(constructor, arguments, namedFields, namedProperties));
            }
            return result;
        }

        /// <summary>具名实参所指的成员：序号非负时属于特性类型自己，为负时后面另写声明它的类型。</summary>
        private int Member(ref ValueReader reader, int owner, string first)
        {
            var index = reader.CompressedInt32();
            return index >= 0 ? typeRows[owner][first] + index : typeRows[(int)reader.CompressedUInt32()][first] - (index + 1);
        }

        private AttributeValue ReadAttributeValue(ref ValueReader reader)
        {
            var (kind, enumeration) = ReadKind(ref reader);
            return ReadAttributeValue(ref reader, kind, enumeration);
        }

        /// <summary>值的种类。枚举另写枚举类型，值按底层类型存放。</summary>
        private (ElementKind Kind, TypeRef? Enumeration) ReadKind(ref ValueReader reader)
        {
            var kind = (ElementKind)reader.Byte();
            if (kind != ElementKind.Enum) return (kind, null);
            var type = Convert(TypeAt(reader.CompressedInt32()));
            var definition = ((DefinitionRef)type).Definition;
            return (TypeAt(typeRows[definition.Index][typeRows.Has("elementTypeIndex") ? "elementTypeIndex" : "parentIndex"]).Kind, type);
        }

        private AttributeValue ReadAttributeValue(ref ValueReader reader, ElementKind kind, TypeRef? enumeration)
        {
            if (kind == ElementKind.TypeIndex)
            {
                var index = reader.CompressedInt32();
                return new AttributeValue(Corlib("System.Type"), index == -1 ? null : Convert(TypeAt(index)));
            }
            if (kind == ElementKind.SzArray)
            {
                AttributeValue[]? elements = null;
                if (reader.CompressedInt32() is not -1 and var length)
                {
                    elements = new AttributeValue[length];
                    var element = ReadKind(ref reader);
                    var mixed = reader.Byte() == 1;
                    for (var i = 0; i < length; i++)
                    {
                        if (mixed) element = ReadKind(ref reader);
                        elements[i] = ReadAttributeValue(ref reader, element.Kind, element.Enumeration);
                    }
                }
                var elementType = elements is [var first, ..] && elements.All(e => e.Type == first.Type) ? first.Type : Corlib("System.Object");
                return new AttributeValue(new ArrayRef(elementType, 1), elements);
            }
            return reader.TryScalar(kind, out var value) ? new AttributeValue(enumeration ?? Corlib(Builtins[kind]), value) : throw new NotSupportedException($"特性值类型 {kind}");
        }

        /// <summary>
        /// HasFieldRVA 字段的数据与默认值同存于 fieldAndParameterDefaultValueData，按字段类型（值类型）的大小截取。
        /// </summary>
        private void ReadInitialValues(FieldDef[] fields, Dictionary<int, (int Type, int Data)> defaults)
        {
            foreach (var field in fields)
            {
                if ((field.Attributes & FieldAttributes.HasFieldRVA) == 0) continue;
                if (!defaults.TryGetValue(field.Index, out var written) || written.Data == -1)
                    throw new InvalidDataException($"HasFieldRVA 字段 {field} 没有数据");
                if (field.Type is not DefinitionRef { Definition: { IsValueType: true, Size: > 0 } type })
                    throw new InvalidDataException($"HasFieldRVA 字段 {field} 的类型 {field.Type} 大小未知");
                field.InitialValue = metadata.Data("fieldAndParameterDefaultValueData", written.Data)[..type.Size].ToArray();
            }
        }

        private readonly Dictionary<string, TypeDef> corlib = new();

        private TypeRef Corlib(string fullName)
        {
            if (corlib.Count == 0)
                foreach (var type in types.Where(t => t.Assembly == "mscorlib.dll" && t.DeclaringType is null)) corlib[type.FullName] = type;
            return new DefinitionRef(corlib[fullName], []);
        }

        private TypeDef Definition(RuntimeType type) =>
            Convert(type) is DefinitionRef d ? d.Definition : throw new InvalidDataException($"不是类型定义：{type.Kind}");

        private TypeRef[] Instantiation(ulong instance) => runtime.InstanceArguments(instance).Select(p => Convert(runtime.TypeAt(p))).ToArray();

        private TypeRef Convert(RuntimeType type, bool ignoreByRef = false)
        {
            if (!ignoreByRef && type.IsByRef) return new ByRefRef(Convert(type, ignoreByRef: true));
            if (converted.TryGetValue(type.Pointer, out var cached)) return cached;
            TypeRef result = type.Kind switch
            {
                ElementKind.FnPtr => new PrimitiveRef("nint"),
                ElementKind.Ptr => new PointerRef(Convert(runtime.TypeAt(type.Data))),
                ElementKind.SzArray => new ArrayRef(Convert(runtime.TypeAt(type.Data)), 1),
                ElementKind.Array => ConvertArray(type),
                ElementKind.GenericInst => ConvertGenericInstance(type),
                ElementKind.Var or ElementKind.MVar => ConvertGenericParameter(type),
                _ => new DefinitionRef(DefinitionOf(type), []),
            };
            converted[type.Pointer] = result;
            return result;
        }

        private static readonly Dictionary<ElementKind, string> Builtins = new()
        {
            [ElementKind.Void] = "System.Void",
            [ElementKind.Boolean] = "System.Boolean",
            [ElementKind.Char] = "System.Char",
            [ElementKind.I1] = "System.SByte",
            [ElementKind.U1] = "System.Byte",
            [ElementKind.I2] = "System.Int16",
            [ElementKind.U2] = "System.UInt16",
            [ElementKind.I4] = "System.Int32",
            [ElementKind.U4] = "System.UInt32",
            [ElementKind.I8] = "System.Int64",
            [ElementKind.U8] = "System.UInt64",
            [ElementKind.R4] = "System.Single",
            [ElementKind.R8] = "System.Double",
            [ElementKind.String] = "System.String",
            [ElementKind.Object] = "System.Object",
            [ElementKind.I] = "System.IntPtr",
            [ElementKind.U] = "System.UIntPtr",
            [ElementKind.TypedByRef] = "System.TypedReference",
        };

        /// <summary>CLASS/VALUETYPE 与内建类型的 data 都是类型定义索引；内建类型额外核对名称。</summary>
        private TypeDef DefinitionOf(RuntimeType type)
        {
            var expected = Builtins.GetValueOrDefault(type.Kind);
            if (expected is null && type.Kind is not (ElementKind.Class or ElementKind.ValueType))
                throw new NotSupportedException($"Il2CppType {type.Kind}");
            if (type.Data >= (ulong)types.Length) throw new InvalidDataException($"{type.Kind} 的类型定义索引越界：{type.Data}");
            var definition = types[type.Data];
            if (expected is not null && definition.FullName != expected)
                throw new InvalidDataException($"{type.Kind} 指向 {definition.FullName}，期望 {expected}");
            return definition;
        }

        private TypeRef ConvertArray(RuntimeType type)
        {
            var (element, rank) = runtime.ArrayType(type.Data);
            return new ArrayRef(Convert(runtime.TypeAt(element)), rank) { IsVector = false };
        }

        private TypeRef ConvertGenericInstance(RuntimeType type)
        {
            var (definition, arguments) = runtime.GenericClass(type.Data);
            return new DefinitionRef(Definition(runtime.TypeAt(definition)), Instantiation(arguments));
        }

        private TypeRef ConvertGenericParameter(RuntimeType type)
        {
            var parameter = parameterRows[(int)type.Data];
            var container = containerRows[parameter["ownerIndex"]];
            return new GenericParameterRef(String(parameter["nameIndex"]), container["is_method"] != 0, parameter["num"])
            { Parameter = GenericParameter(container["genericParameterStart"] + parameter["num"]) };
        }
    }
}
