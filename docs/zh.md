# Lean Crypto Tactics · 密码学实现证明策略

[LeanFactory](https://github.com/shencebebetterme/LeanFactory/blob/main/README.zh-CN.md)

这套 Lean 4 证明策略用于核对定宽算术、有限查表和寄存器程序的实现。它可以生成内核可复验的证明，也能把指定位置的失败写成回归测试。

[复验命令与证明](https://github.com/shencebebetterme/LeanFactory/blob/main/PROJECTS.md#lean-crypto-tactics)

## 用真实 Clang 输出验证通道选择

[C 样例](../examples/shuffle/halves.c)编译出一条 LLVM `shufflevector`。正确版本交换前后八个字节，另一版本重复读取通道 1，在输出下标 8 首次偏离规格。[定理](../CryptoAutomation/Shuffle.lean)证明 XOR 表检查与任意输入的前后半区交换等价。

```sh
lake build
out=$(mktemp -d)
python3 scripts/shuffle.py examples/shuffle/halves.ll --write "$out/Halves.lean"
python3 scripts/shuffle.py examples/shuffle/halves.ll --verify "$out/Halves.lean"
python3 scripts/shuffle.py examples/shuffle/duplicate.ll  # exit 1
python3 tests/shuffle.py --compiler
```

前三次检查使用归档 IR。退出 0 表示通过，1 表示内核已复核通道反例，2 表示不支持、文件错误、证书不匹配或工具失败。验证器重新生成包含输入 SHA-256 的证书，逐字节比较，只把新生成的源码交给 Lean。即使只改空白也要重新生成。

最后一条可选测试使用 x86-64 Linux 上 Lean 4.35.0 自带的 Clang 和宿主 C 编译器，重建两份 IR、执行编译产物，逐一对照 8,192 个输出字节。证明范围是解码后的掩码，信任受限文本提取与模块其余元数据，仅支持示例中的函数形式。编译器与机器码未作形式验证。

## 往返还原也会漏掉行序错误

[RGBA 样例](../examples/pixels/pixels.c)把四个 4×4 单通道平面打包成四行交错像素。
每个方向都有八条双输入 LLVM 重排指令和四次写回。若打包和解包**同时交换中间两行**，
原图能完整还原，其他遵循约定的读取器却会读错像素。

| Clang 实测 | 打包错字节数 | 独立参考行解包错字节数 | 往返错字节数 |
| --- | ---: | ---: | ---: |
| [自顶向下](../examples/pixels/top.json) | 0 | 0 | 0 |
| [自底向上](../examples/pixels/bottom.json) | 0 | 0 | 0 |
| [约定自顶向下，却交换中间两行](../examples/pixels/swapped.json) | 32 | 32 | 0 |

下标从 0 开始。故障版本在寄存器 1 的通道 0 读出像素 (2, 0) 的红色分量，应读像素 (1, 0)。
[Lean 解释器](../CryptoAutomation/Pixels.lean)按行、列和颜色分量追踪来源，
`run_map` 定理将坐标检查推广到任意像素值，包括重复值。`Correct.routes` 给出两个方向
每个位置的读取关系，`Correct.inverse` 证明任意四个 16 元素寄存器在两种往返顺序下均可还原。
三份记录（包括故障记录）均由 `PixelReplay.measured` 证明 CPU 实测输出与解释执行结果一致。

```sh
lake build
out=$(mktemp -d)
for name in top bottom swapped; do
    expected=0
    if [ "$name" = swapped ]; then expected=1; fi
    for mode in --write --verify; do
        rc=0
        python3 -S scripts/pixels.py "examples/pixels/$name.json" "$mode" "$out/$name.lean" || rc=$?
        test "$rc" = "$expected" || exit 1
    done
done
```

[离线检查器](../scripts/pixels.py)输出 JSON。退出 0 表示布局通过，1 表示内核已证明存在偏差，
同时核验错误计数和该项比较中首次出错的位置。对交换行的记录，`PixelReplay.stillRestores`
还证明**任何图像**经过这组打包与解包都能还原。退出 2 表示格式不支持、证书不匹配、文件或工具错误。
签发只创建新文件。复验时重新生成含输入 SHA-256 的源码，逐字节比较后只将重新生成的源码交给
`lean --trust=0`。

每份 `rgba-tile-v1` JSON 包含行序约定 `bottom_up`、LLVM 文本行 `llvm` 和四块数据。
每块有四个小写十六进制字符串，各表示 16 字节。`input` 是四个平面，`packed` 是打包输出，
`decoded` 是单独按标量索引生成参考行后解包的输出，`restored` 是直接解包 `packed` 的输出。
这条有界 L5 路径限 64 KiB 以内的指定模块格式，每个函数至多 16 条重排指令，每个输出指针
恰好对齐写入一次。假设目的地址合法且互不重叠，信任格式解码和运行时采集。
证明范围是提取后的程序，未验证编译器、调用约定和机器码。

可在 x86-64 Linux 上用 Lean 4.35.0 自带的 Clang 23.1.0、支持 C11 的宿主 `cc`
（实测 GCC 11.5.0）和 Python 3.10 以上的标准库重新采集。

```sh
out=$(mktemp -d)
python3 -S scripts/capture_pixels.py "$out/fresh"
for name in top bottom swapped; do
    cmp "examples/pixels/$name.json" "$out/fresh/$name.json" || exit 1
done
```

[采集脚本](../scripts/capture_pixels.py)将同一份 IR 编译为目标文件，与[独立调用方](../examples/pixels/driver.c)
链接。每版按标量索引对照 259 个图块，三版共核对 149,184 个输出字节。
注入的交换故障使打包和独立解包各错 8,224 字节。其中两组输入的中间两行相同，所有实测字节均相符。
[离线测试](../tests/pixels.py)还逐一检查了正序程序所有 7,936 种单个掩码项改写的 Python 诊断，
并用 `leanchecker` 和 Nanoda 重放三份新生成的证书。

## 通道索引越界

寄存器有 16 个通道，下标从 0 开始。交换前后两半可以用 `i ^^^ 8`。误写成 `i + 8` 后，前 8 个下标的结果仍然正确，下标 8 却会指向 16。[首页示例](../README.md)同时验证原命题和改动后的失败位置。CI 会实际编译这段 Lean 代码。

## 从局部算术到寄存器程序

这个库从两个 Lean 验证项目中抽出共用证明。可以直接在仓库根目录运行
`scripts/check.sh`，其中的 [examples](../examples) 是一个独立 Lake
项目，使用本地路径依赖，适合当接入模板。

| 问题 | 工具 | 示例 |
|---|---|---|
| 一个字段经过移位、按位或、窄化和掩码后能否精确取回 | `word_pack` | [13 位打包](../examples/CaseStudies/Codec.lean) |
| 无符号减法、窄化和零扩展的边界 | `word_exact` | [回绕反例](../tests/Unsigned.lean) |
| 有符号乘积或移位结果的范围 | `word_interval`、`word_bounds` | [区间测试](../tests/Bounds.lean) |
| 位向量运算什么时候等于数学整数运算 | `word_simp`、`word_exact` | [Barrett 商](../examples/CaseStudies/Transform.lean) |
| 下标表出错时如何定位第一个失败值 | `crypto_table` | [各类有限下标](../tests/Tables.lean) |
| 只对有效输入证明逐元素逆变换 | `map_step`、`Sequence.fold_rel` | [带符号偏移](../examples/CaseStudies/Codec.lean) |
| 在有别名的原地写入中复用中间式 | `Symbolic.output_eq` | [寄存器重排](../examples/CaseStudies/Registers.lean) |
| 检查每次读取的范围与来源 | `Layout.scan` | [覆盖写入与非法读取](../tests/Access.lean) |
| 多次读取同一个中间结果时减少重算 | `Replay.execute` | [16 通道对照实验](benchmark.md) |
| 改动源码后是否恰好触发了预期的证明失败 | `#crypto_reject` | [错误类型与状态恢复](../tests/Negative.lean) |
| 私有辅助定理是否间接用了额外公理 | `#crypto_audit`、`#crypto_roots` | [反向测试](../tests/forbidden.sh) |

`word_interval` 会为表达式树的每一步选择一个已证明的引理。例如两段
跨零的区间相乘时，要比较四个端点乘积才能确定最小值和最大值。
`word_exact` 只有在范围允许时才会去掉机器字取模。遇到真实回绕，
先用 `word_simp` 查看剩余目标，再补模运算恒等式。

自然数减法在零处截断。8 位无符号字计算 0 − 1 时结果是 255。
`word_simp` 会保留这个下溢分支，直到可以证明两个输入的大小关系。
另一个边界是零扩展。只有目标宽度严格增加，才能保证新符号位是零。

`crypto_table` 用内核计算检查有限表。失败时才单独寻找首个错误值。
若目标包含尚未确定的参数，先对参数分类。无限输入空间里的代数性质
仍由符号证明负责。

在源码变更测试里，先编译原始定义及其证明，再把 `#crypto_reject` 放到
待检查的单条定理前。它能要求特定的未证目标、无法用 `rfl` 消去的差异，
或有限表的具体失败行。编译超时、未定义的名称、意外成功都会导致测试失败。
检查后会恢复 Lean 命令状态。一个证明失败本身无法说明命题为假。

完整检查包括 Lean 模块重放和 Nanoda 独立内核复核。公理审计只允许
`propext`、`Quot.sound` 和 `Classical.choice`。详细适用范围和限制见
[设计说明](design.md)。

## 猜错中间式会发生什么

[符号执行器](../CryptoAutomation/Symbolic.lean)允许调用方猜一个名字，例如“第 3 层第 7 个系数”。只有候选名字展开后与当前表达式匹配，才能折叠成这个名字。允许交换参数的运算还要提供交换律证明。猜错会保留原表达式。[测试](../tests/Symbolic.lean)里有一个总是猜同一名字的函数。

[访问检查](../CryptoAutomation/Access.lean)在把新结果标为可用之前检查全部操作数，能发现结果随后被覆盖的非法读取。只要初始输入相同，`scratch_irrelevant` 就保证改动临时区初值不会影响已写入的输出。实际机器的地址与槽位如何对应仍由调用者说明。

[缓存证明](../CryptoAutomation/Replay.lean)覆盖任意缓存宽度，也包括宽度 0。一个重复相邻加法的合成样例在深度 12 时有 65,520 个完全展开的加法节点，逐层存储只需计算 192 个通道结果。深度 1 时直接执行更快。[原始数据和复现条件](benchmark.md)只衡量 Lean 解释器的运行时间。

## 如何确认独立复核没有漏掉目标

锁定版本的导出器遇到缺失定理时，可能输出一份有效但不完整的文件并返回成功。[复核脚本](../scripts/replay.py)检查导出进程状态、诊断信息和导出内容中的定理记录，分别确认原有的 42 个和像素程序的 11 个指定定理存在后，才把两份导出文件交给 Nanoda。[回归测试](../tests/replay_test.py)覆盖缺失目标、同名定义、部分导出和返回码为零的异常。
