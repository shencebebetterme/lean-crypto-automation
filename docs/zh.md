# Lean Crypto Tactics · 密码学实现证明策略

用 Lean 4 证明策略核验定宽算术、寄存器操作和 SIMD 通道布局是否符合规范。

[English](../README.md) · [按任务选工具](#从局部算术到寄存器程序) · [设计说明](design.md) · [LeanFactory](https://github.com/shencebebetterme/LeanFactory/blob/main/README.zh-CN.md)

> **一块 RGBA 图像往返后，64 个字节全部还原。打包时却有 32 个字节放错了行。**

[故障版本](../examples/pixels/pixels.c)在打包和解包时各交换了一次 4×4 图块的中间两行，恰好互相抵消。
评审 SIMD 改写时，可以用 Lean 寄存器解释器分别核对两个方向，确认打包后的行序符合其他程序的读取约定。

## 往返还原也会漏掉行序错误

装好 Lean 4.35.0、Lake 和 Python 3.10 或更新版本后，在仓库根目录运行
[离线检查器](../scripts/pixels.py)。复验仓内的 Clang 记录无需 C 编译器或第三方 Python 包。

```sh
lake build CryptoAutomation.Pixels
python3 -S scripts/pixels.py examples/pixels/top.json

# 反例，预期退出码 1
python3 -S scripts/pixels.py examples/pixels/swapped.json
```

打包把四个颜色平面交错排列成四行像素。独立解包测试使用单独生成的参考行，
往返测试则直接解包这次打包的输出。下表列出三次比较各自的错字节数。

| Clang 记录 | 打包 `packed_errors` | 独立解包 `decoded_errors` | 往返 `restored_errors` | 退出码 |
| --- | ---: | ---: | ---: | ---: |
| [自顶向下](../examples/pixels/top.json) | 0 | 0 | 0 | 0 |
| [约定自顶向下，却交换中间两行](../examples/pixels/swapped.json) | 32 | 32 | 0 | 1 |
| [自底向上](../examples/pixels/bottom.json) | 0 | 0 | 0 | 0 |

首个 `pack_origin_mismatch` 出现在**寄存器 1 的通道 0**。
按从零起算的 `[行, 列, 颜色分量]`，应读 `[1, 0, 0]`，实读 `[2, 0, 0]`，
取到了下一行的红色分量。应同时检查打包和解包函数如何选择行。

### 坐标检查能证明什么

每个函数都有八条双输入 LLVM 重排指令和四次写回。[Lean 解释器](../CryptoAutomation/Pixels.lean)
跟踪全部 64 个位置的来源。`run_map` 定理把坐标检查推广到任意像素值，包括重复值。
布局通过时，`Correct.routes` 给出两个方向每个位置的读取关系，`Correct.inverse` 证明
任意四个 16 元素寄存器在两种往返顺序下均可还原。

三份证书中的 `PixelReplay.measured` 都证明 CPU 实测输出与提取出的程序一致。
对于交换中间两行的记录，`PixelReplay.violates` 证明布局违反约定，而 `PixelReplay.stillRestores`
证明**任意图块**经过这组打包与解包都能还原。

### 保存并复验证书

```sh
lake build CryptoAutomation.Pixels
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

检查器输出 JSON。退出码 0 表示布局通过，1 表示内核已证明偏差、错误计数和该项比较中首次出错的位置。
退出码 2 表示格式不支持、证书不匹配、文件或工具错误。`--write` 只创建新文件。
`--verify` 重新生成含输入 SHA-256 的源码，逐字节比对后只把重建的源码交给 `lean --trust=0`。

每份 `rgba-tile-v1` JSON 包含行序约定 `bottom_up`、LLVM 文本行 `llvm` 和四块数据。
每块有四个小写十六进制字符串，各表示 16 字节。`input` 是四个平面，`packed` 是打包输出，
`decoded` 是单独按标量索引生成参考行后解包的输出，`restored` 是直接解包 `packed` 的输出。
检查器只接受 64 KiB 以内的指定模块格式，每个函数至多 16 条重排指令，每个输出指针
恰好对齐写入一次。假设目的地址合法且互不重叠，信任格式解码和运行时采集。
证明范围是提取后的程序，未验证编译器、调用约定和机器码。

### 重新采集 CPU 输出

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

## 通道索引越界

寄存器有 16 个通道，下标从 0 开始。交换前后两半可以用 `i ^^^ 8`。误写成 `i + 8` 后，前 8 个下标的结果仍然正确，下标 8 却会指向 16。[首页示例](../README.md)同时验证原命题和改动后的失败位置。CI 会实际编译这段 Lean 代码。

## 从局部算术到寄存器程序

这套 Lean 4 证明策略用于核对定宽算术、有限查表和寄存器程序的实现，库本身只依赖 Lean 4.35.0。
[四个示例](../examples/CaseStudies)可供参考。共用工具来自
[ML-DSA 编解码](https://github.com/shencebebetterme/lean-ml-dsa-codec)和
[ML-KEM 变换](https://github.com/shencebebetterme/lean-ml-kem-ntt)的实现验证。
可以直接在仓库根目录运行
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

[复验命令与证明](https://github.com/shencebebetterme/LeanFactory/blob/main/PROJECTS.md#lean-crypto-tactics) · [重放性能记录](benchmark.md)

锁定版本的导出器遇到缺失定理时，可能输出一份有效但不完整的文件并返回成功。[复核脚本](../scripts/replay.py)检查导出进程状态、诊断信息和导出内容中的定理记录，分别确认原有的 42 个和像素程序的 11 个指定定理存在后，才把两份导出文件交给 Nanoda。[回归测试](../tests/replay_test.py)覆盖缺失目标、同名定义、部分导出和返回码为零的异常。
