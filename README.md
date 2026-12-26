# Cpp2CS

Cpp2CS 是面向 Unity IL2CPP 的反编译器：从 IL2CPP 二进制与匹配的元数据中恢复托管方法，输出可检查的 CIL 程序集、C# 源码，以及逐方法的恢复诊断与分级结果。

## 支持范围

支持 Android ARM64 ELF、Android x86_64 ELF 和 Windows x64 PE。能读 Unity 2020.2 到 6000.4 的标准元数据（文件头版本 27、29、31、39）和注册表；运行时结构布局由各版本的头文件生成，读入时按二进制里的实际读取选出符合的一组，不依赖版本号。主要在 2022.3 和 2021.3 上开发和验证，其他版本只在 Android ARM64 上试过，恢复率低一些，见 [交接](docs/交接.md)。

元数据版本不在表里，或没有一组布局与二进制相符时，在读入阶段拒绝，并指出不符的字段。2020.1 及更早、6000.5 及以后没有适配；加密或改过格式的元数据、加固过的二进制不支持。

平台差异（指令提升、调用约定、托管签名 ABI、代码扫描、helper 目录、运行时布局、异常合同、跳转表与栈保护）由平台合同层隔离；内核不含平台专用分支。其他平台和版本没有适配。

实现结构见 [架构](docs/架构.md)，现状、缺口和下一步见 [交接](docs/交接.md)，验收办法见 [验收](docs/验收.md)，有效与被否定的做法见 [经验](docs/经验.md)。

## 构建

需要 .NET 10 SDK。CIL 写出使用 Mono.Cecil，C# 输出使用 ILSpy。

```bash
dotnet build Cpp2CS.slnx -c Release
```

## 命令行

构建后可通过 `dotnet run --project src/Cpp2CS.Cli -c Release -- <命令> ...` 或直接运行构建出的 `cpp2cs` 程序集。恢复范围必须显式指定，且只能指定一种：

```bash
dotnet run --project src/Cpp2CS.Cli -c Release -- recover <binary> <metadata> <output> --namespaces Example
dotnet run --project src/Cpp2CS.Cli -c Release -- recover <binary> <metadata> <output> --methods <methods.tsv>
dotnet run --project src/Cpp2CS.Cli -c Release -- recover <binary> <metadata> <output> --assemblies A.dll,B.dll --jobs 8
dotnet run --project src/Cpp2CS.Cli -c Release -- recover <binary> <metadata> <output> --all --source-layout project
```

`recover` 常用选项：

| 选项 | 作用 |
|---|---|
| `--all` | 选择全部托管方法定义 |
| `--assemblies A.dll,B.dll` | 按程序集选择目标 |
| `--namespaces A,B` | 按命名空间选择目标 |
| `--methods <文件>` | 按方法清单选择目标；每行是十六进制入口地址与完整方法名，以制表符分隔，必须与输入映像匹配 |
| `--types <文件>` | 按顶层类型全名清单选择目标（每行第一列）；选择这些类型及其嵌套类型的全部方法 |
| `--symbols <文件>` | 显式加载旁侧符号表，作为 helper 身份来源 |
| `--known-mismatch <文件>` | 已知与原生不一致的方法清单（每行首列为十六进制地址）；这些方法按洞发布，原因记为“对照不一致” |
| `--without <规则,…>` | 断开 L2 的这些规则再恢复，只用于量规则的作用；不影响事实快照，写进 `run.json`。名字写错时列出全部规则名 |
| `--jobs N` | 方法恢复的最大并行度，默认 1；共享基础事实，工作线程各自使用独立恢复器，结果按清单顺序汇总；程序集写出仍按顺序执行 |
| `--keep-going` | 单个方法崩溃，或超过 600 秒的防卡死时限，只把它记成洞，不中断整轮；用来得到结构完整的工程 |
| `--heap-limit N` | 托管堆超过 N GB 时，放弃已经运行两分钟以上的方法，其余方法完成之后再逐个重跑一次；默认不限，只能和 `--keep-going` 一起用。放弃哪些方法取决于机器和并行度，前后对比时不要开 |
| `--no-source` | 跳过 C# 文件生成 |
| `--source-layout project` | 按 `src/<程序集>/<命名空间>/<类型>.cs` 导出，并为每个程序集生成 `.csproj`；泛型同名类型合并到同一文件。包含所选范围内的全部类型声明，未恢复成员保留占位体。默认 `flat` 为平铺输出；生成的项目文件不代表源码已通过编译 |

其他常用命令：

- `grade <产物目录> <对照结果.tsv>`：把独立对照器的结论并入 `grades.tsv`，更新 `verified` / `mismatch` / `unverified` 等级。
- `platforms <输出目录> --run <平台名>=<产物目录> ... [--original <平台名>=<原版程序集目录> ...]`：同一份源码在几个平台上的恢复结果并列，写出三种口径的占比、平台之间的差，别的平台写得出而它写不出的方法，结论不一致或内容不同的方法；给了原版程序集时再与原版 IL 比较调用、字段、常量和异常区。
- `helper-diff <binary> <metadata> --symbols <符号文件>`：在同一组托管调用的非托管目标上对照符号提供者与指纹提供者的识别结果，列出漏认与错认。
- `facts <binary> <metadata> <输出目录>`：建立基础事实，写出 `summary.json` 与各类 `*.tsv`。
- `refs <binary> <metadata> <十六进制地址>`：查询所在函数的所有者、引用与引用目标身份。
- `layout <binary> <metadata> <类型全名>`：打印类型（含泛型实例）的运行时布局。
- `ssa <binary> <metadata> <十六进制入口>... [--idioms]`：打印函数的寄存器 SSA；加 `--idioms` 打印 L2 归一之后的形式与残余。
- `idioms <binary> <metadata> <输出目录> [--owner 前缀] [--limit N]`：对托管函数做 L2 模板普查，写出 `idioms.txt` 与 `idiom-residuals.tsv`。

另有 `source-project <程序集.dll> <输出目录>` 单独导出已有程序集、`inspect` 逐层打印单个方法的恢复过程、`holes <恢复输出目录>` 汇总未恢复原因；无参数运行 CLI 可查看完整用法。

## 输出产物

| 路径 | 内容 |
|---|---|
| `assemblies/` | 元数据骨架与恢复的 CIL 方法体，供 ILVerify、底层检查与独立对照器使用 |
| `src/` | C# 源码（由 `--no-source` 关闭，或由 `--source-layout project` 按工程目录导出） |
| `grades.tsv` | 逐方法的等级与原因（地址、程序集、令牌、方法名、原生字节数、级别、原因） |
| `emitted.tsv` | 完整写出清单（程序集、命名空间、类型、地址、方法、令牌、角色） |
| `publication.jsonl` | 每个已发布方法体的地址、程序集、令牌与 CIL 指纹 |
| `recovery.jsonl` | 逐方法恢复结果、洞的原因、分级与写出诊断 |
| `call-resolution.jsonl` | 调用目标解析记录；存在多个候选时记录候选与选择结果 |
| `folded-entries.tsv` | 机器码相同而合并到同一地址的方法实例（地址、程序集、定义的签名、类型实参）；没有合并时为空 |
| `access.tsv` | 没折回的访问：方法引用不到、又没证明出是内联了哪个方法的成员（地址、方法、级别、原生字节数、成员、失败的说法、是否仅此一个毛病、原因）；说法的代号见 `holes.txt` |
| `holes.txt` | 未恢复原因与写出统计汇总 |

同目录还会写出 `run.json`（运行请求、输入哈希、实现哈希、阶段耗时与产物清单）、`analysis.jsonl`、`rules.jsonl`、`waist.tsv`（腰上不变量的违例计数）、`source-diagnostics.jsonl`、`unselected-methods.tsv` 等辅助诊断文件。部分方法可以输出可读片段，并以 `Cpp2CS.Unrecovered` 和原生地址标记缺口；完整原因见 `recovery.jsonl`，不嵌入程序集字符串堆。这些方法不计入完整写出清单。

### 分级口径

每个方法恰好属于一级。没有洞的方法先看是否列入 `--known-mismatch`，再看 ILVerify，合法的才按对照结论分级；既不合法又与原生不一致的记 `illegal`：

| 级别 | 条件 | 方法体处理 |
|---|---|---|
| `hole` | 恢复时留洞、崩溃、超过预算或写出失败 | 占位体，带 `Cpp2CS.Unrecovered` 标记与原生地址 |
| `mismatch` | 合法但对照器判 mismatch，或列入 `--known-mismatch` | 按洞处理，占位体，原因记为“对照不一致” |
| `illegal` | 没有洞，但未通过 ILVerify | 保留方法体，加 `Cpp2CS.Illegal` 自定义特性标记，供人阅读 |
| `verified` | 合法，且独立对照器判 verified | 照常写出 |
| `unverified` | 合法，但对照器判 partial、不可检查或没有运行，或者含候选不唯一的折叠调用 | 照常写出 |

另有 `declaration` 一类：没有托管方法体、恢复成声明的方法（委托成员、平台调用、内部调用）。这一级单列，不计入合法写出的分子。

`verified` 的含义是**执行对照实际跑到的路径与原生码一致**，不是形式化证明，也不代表全部路径或全部语义都被验证。代码里只标记 `hole`、`mismatch`、`illegal`；`unverified` 不在产物方法体里标出。恢复代码不读取对照器的结论，也不按方法名或地址特判；把已知 mismatch 按清单当洞处理是发布阶段的动作。

## 独立对照器

`tests/Cpp2CS.Judge` 是独立的执行对照器，只读二进制、元数据与产物目录（`assemblies/`、`emitted.tsv`、`publication.jsonl`），不在进程内重新恢复方法。它解释产物中的 CIL，同时模拟执行原始原生码，比较两侧的调用事件、写入与返回值，输出逐方法的结论与覆盖率：

```bash
dotnet run --project tests/Cpp2CS.Judge -c Release -- judge <binary> <metadata> <产物目录> [方法清单] [--symbols 文件] [--cases N] [--extra-cases N] [--case-steps 步数] [--method-steps 步数] [--hang-limit 秒] [--jobs N] [--output 结果.tsv] [--verbose]
```

结论取值为 `verified`、`partial`、`mismatch`、`not-checkable`、`not-written`、`checker-failed`。对照器不引用 `Kernel`、`Output`、`Pipeline`、`Cli` 工程，异常表、异常展开与调用约定分类使用独立实现；与恢复侧共用的 `Image`、`Model`、`Facts`/`Host`、前端解码等部分属于共同盲区，见 [架构](docs/架构.md)。

## 已知边界

- 源码折叠和类型名称还原不等于整个工程可以编译或在 Unity 中运行。
- 局部变量名、源码级控制结构、被裁剪的成员和被常量折叠的分支在产物中已经不存在；恢复目标是语义等价、结构接近源码。
- 执行对照只覆盖抽样输入；完全共享泛型的方法不能对照；写出数不等于语义正确。
- `verified` 不是形式化证明；已知差异以 `mismatch` 显式记录。
