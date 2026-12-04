# Santa Claus 配置 LP 的 Lean 4 证明：精确间隙 2、五件参数 5/3 与多值区间半值保证

[English](README.md) · 简体中文

张晨阳

在受限 Santa Claus 模型中，每件不可分物品对接受它的玩家具有相同价值，玩家的领取资格可以任意不同。配置 LP 给合资格的物品包分配分数权重，每位玩家的总权重至少为一，每件物品的总容量至多为一。整数分配要求分给不同玩家的原物品包互不相交。

## 主要结果

| 范围 | 结论 | Lean 入口 |
| --- | --- | --- |
| 物品只有 $`1`$ 与 $`\varepsilon`$ 两种正价值，$`0<\varepsilon\le1`$ | 配置 LP 最坏整数间隙恰为 **2** | [`two_value_exact_gap`](SantaTwoValueGap.lean) |
| 小件价值 $`1/5`$ 且配置 LP 最优值 $`T^*=1`$ | 五取三，最坏整数间隙恰为 **5/3** | [`five_exact_gap`](SantaFiveSharp.lean) |
| 满足下述区间条件的任意多档价值实例 | 从任意可行目标 $`T`$ 保证全员获得至少 **T/2** | [`half_of_small_interval`](SantaMultivalueInterval.lean) |

### 全两值模型的精确间隙 2

在 $`T\le2`$ 时取 $`r=\lceil T/(2\varepsilon)\rceil`$。纯小件配置至少有 $`2r-1`$ 件。每件大物品用同样数量的专属符号表示，两份互不相交的 $`r`$ 件配额无法同时使用同一组符号，因此可以还原为互不重复的原物品。对 $`T\ge2`$，用一个 Hall 匹配同时取整总物品件数和大件件数，价值损失至多为一。四人紧例的分数最优值为 $`1`$，整数最优值为 $`1/2`$。 [精确间隙定理](SantaTwoValueGap.lean) · [加法取整](SantaTwoValueAdditive.lean)

### 五取三与五件参数的精确间隙 5/3

小件价值为 $`1/5`$ 时，配置 LP 在目标一可行，就能让每位玩家得到一件合资格大件或三件合资格小件。任意有限人数和任意大件匹配缺额均适用。 [五取三定理](SantaQuotaConfiguration.lean)

紧例用 Feige 的伴随组构造。中心组和五个伴随组各有五名玩家、四件共享大件，共 **30 人、74 件物品**。每位玩家在四份单大件配置和一份五小件配置上各取 $`1/5`$ 权重。容量核验给出分数目标一，任何更高的目标都会要求每人使用大件，而大件总容量只有 24。若整数分配要求每人严格超过 $`3/5`$，中心组与对应伴随组中各有一人需要至少四件小件，两份名单的并集却只有六件。由此得到分数最优值 $`1`$、整数最优值 $`3/5`$。 [紧例与精确间隙](SantaFiveSharp.lean) · [Feige 原文](https://www.wisdom.weizmann.ac.il/~feige/mypapers/santaclaus.pdf#page=4)

### 多值区间的半值保证

设目标 $`T>0`$ 可行，固定整数 $`r\ge2`$。所有价值低于 $`T/2`$ 的物品都须落入以下区间。

```math
\left[\frac{T}{2r},\,\frac{T}{2r-2}\right).
```

达到 $`T/2`$ 的单件物品可直接满足一人。纯小件配置因右端点严格而至少有 $`2r-1`$ 件，取其中任意 $`r`$ 件因左端点包含而达到 $`T/2`$。例如 $`T=1,\ r=2`$ 时，$`1/4`$、$`1/3`$、$`5/12`$ 可同时作为小件，恰值 $`1/2`$ 的物品按大件处理。Lean 定理的输入是原多值配置 LP，输出使用原物品价值和资格。 [区间定理](SantaMultivalueInterval.lean) · [端点测试](SantaExtensionsChecks.lean)

## 共用证明思路

把分数配置变成带权名单，每位玩家对应一种颜色。用同一个物品顺序求嵌套贪心基，再利用 Hall 缺额割对每件物品建立投影不等式。逐件求和得到同调消失条件，从而找到含所有颜色的可匹配名单，并还原为原物品的实际分配。 [逐物品投影](RealItemProjection.lean) · [全色配额](QuotaHallColor.lean) · [完整纸笔证明](paper/two-value-configuration-lp-gap-2.md)

## 此前已形式化的两个特例

此前的三分之一和六分之一特例分别使用加权配对、四件覆盖及余图同调。 [三分之一 Lean 定理](WeightedPairingTheorem.lean) · [六分之一 Lean 定理](SixthMain.lean) · [特例论文](paper/santa-claus-two-values.pdf)

## 内核审计与复现

`--five-multivalue` 重放五件精确间隙和多值区间定理。`--projection-gap` 重放逐物品投影、五取三和全两值精确间隙。 [复现命令](README.md#reproduce-the-kernel-checks) · [验证记录](VERIFICATION.md)
