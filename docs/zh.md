# 中文导读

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
