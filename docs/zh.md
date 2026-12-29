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

锁定版本的导出器遇到缺失定理时，可能输出一份有效但不完整的文件并返回成功。[复核脚本](../scripts/replay.py)检查导出进程状态、诊断信息和导出内容中的定理记录，确认全部 42 个指定定理存在后才把同一份文件交给 Nanoda。[回归测试](../tests/replay_test.py)覆盖缺失目标、同名定义、部分导出和返回码为零的异常。
