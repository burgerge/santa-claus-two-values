# 受限两值 Santa Claus 问题：配置 LP 精确间隙 2 与五取三

[English](README.md) · 简体中文

张晨阳

**主结果。** 在受限两值模型里，每件不可分物品对接受它的人有相同价值，物品价值为 $`1`$ 或 $`\varepsilon`$。对任意 $`0<\varepsilon\le1`$，配置 LP 在 $`T`$ 可行就能给每个人分到至少 $`T/2`$ 的价值。Feige 的伴随组构造达到间隙 2。 [完整证明](paper/two-value-configuration-lp-gap-2.md) · [Feige 原文](https://www.wisdom.weizmann.ac.il/~feige/mypapers/santaclaus.pdf#page=5)

## 成果与验证状态

| 成果 | 核验方式 |
| --- | --- |
| 全两值模型的最坏配置 LP 整数间隙恰为 $`2`$ | [Lean 精确间隙定理](SantaTwoValueGap.lean)，含普适上界与达到等号的实例 |
| 小件值 $`1/5`$ 且目标 $`1`$ 可行时，每人可拿一件大件或三件小件。限制在 LP 最优为 $`1`$ 的实例，最坏间隙恰为 $`5/3`$ | [Lean 五取三定理](SantaQuotaConfiguration.lean)，固定参数的 5/3 紧例见纸笔稿 |
| 满足指定价值区间的多值实例可保证 $`T/2`$ | 纸笔推论 |
| 小件值 $`1/3`$ 且目标 $`1`$ 可行时，可保证 $`2/3`$ | [Lean 上界定理](WeightedPairingTheorem.lean)，间隙 $`3/2`$ 的紧例见论文 |
| $`\varepsilon/T=1/6`$ 时可保证 $`T/2`$ | [Lean 上界定理](SixthMain.lean)，间隙 $`2`$ 的紧例见论文 |

## 证明思路

把分数配置变成带权名单，每位玩家对应一种颜色。用同一物品顺序求嵌套的贪心匹配基，再利用 Hall 缺额割对每件物品建立投影不等式。逐件求和得出同调消失条件，从而选出覆盖所有颜色的实际分配。小目标归约为从 $`2r-1`$ 件名单各取 $`r`$ 件，大目标用一个 Hall 匹配同时取整总物品件数和大件件数，保证加法损失至多 1。三分之一特例用加权配对，六分之一特例用四件覆盖和余图同调。 [全参数证明](paper/two-value-configuration-lp-gap-2.md) · [特殊参数论文](paper/santa-claus-two-values.pdf) · [验证记录](VERIFICATION.md)

复现命令见[英文主页](README.md#reproduce-the-checks)。Lean 的 `--projection-gap` 入口重放逐物品投影、五取三及全参数精确间隙 2。原入口仍可分别重放此前的三分之一和六分之一特例。
