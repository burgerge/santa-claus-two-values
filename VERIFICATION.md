# 复核记录

本仓库固定 Lean v4.34.1 和 Mathlib 提交 `d13f23b723b8a846827a245b89c10fc7d3f11612`。对于每个入口，先检查跨模块示例，再从空内核环境重放主定理和辅助引理，核对重放后的声明类型。

| 内核审计入口 | 目标声明数量 | 传递依赖常量数量 |
| --- | ---: | ---: |
| `--two-value` | 30 | 24,080 |
| `--sixth` | 35 | 28,323 |
| `--projection-gap` | 17 | 28,458 |
| `--five-multivalue` | 7 | 28,341 |

实际公理依赖均为 `propext`、`Classical.choice`、`Quot.sound`。复跑命令见 README。三分之一的配置编码以三为目标，整数阈值为二。六分之一定理使用原实数价值、原物品资格和相互不交的整数领取。两个等号实例的证明见论文。

## 五件精确间隙和多值区间的 Lean 复核

五件定理在原两值配置 LP 中验证五分之三的整数保证，并证明同一份 30 人、74 件物品实例的分数最优值为 1、整数最优值为 3/5。分数可行性检查配置权重和逐件容量。分数上界使用 24 件大件的容量，整数上界使用中心名单与对应伴随名单的并集。 [紧例与精确间隙](SantaFiveSharp.lean)

多值定理从原实值配置 LP 出发，核对低值区间的严格右端点、包含的左端点以及恰好达到半目标的单件。Lean 集成例包含四档物品价值。 [多值定理](SantaMultivalueInterval.lean) · [集成测试](SantaExtensionsChecks.lean) · [新增内核日志](audit/lean-five-multivalue-kernel.log)

## 全参数间隙二的数学复核

| 检查点 | 核对内容 |
| --- | --- |
| 原配置 LP | 每人权重归一后仍满足原物品容量。截短和符号替换保留物品身份与资格，且同组符号最多兑现一位玩家。 |
| 贪心基与 Hall 缺额 | 同一物品顺序保证贪心基嵌套。正最大缺额割的邻域在任意最大匹配中被用尽，覆盖每个能恢复可行性的删点方向。 |
| 逐物品投影 | 比对真面输入、缺失上面输出与外乘系数。逐件投影范数界及 Gram 恒等式均用精确有理数独立复算。 |
| 彩色选择与参数 | 对每个非空玩家子集取诱导复形，单色使用增强边界。覆盖小目标的取整和大目标的加法取整，两个分支在 $T=2$ 相接。 |
| 紧例 | 复核 Feige 伴随组的原 LP 可行性、最优分数目标与整数障碍。全参数取偶数配置，五取三使用五件配置。 |
| 文献 | 核对 Feige、Chan–Tang–Wu、Haxell–Szabó 和 Boehmer–Huang 的定理与模型。公开检索范围内未见同一全参数上界。 |

全参数入口重放[逐物品投影不等式](RealItemProjection.lean)、[全色配额抽取](QuotaHallColor.lean)、[原配置 LP 的五取三](SantaQuotaConfiguration.lean)和[精确间隙定理](SantaTwoValueGap.lean)。四人紧例的配置 LP 最优值为 1，整数最优值为 1/2。测试入口覆盖嵌套贪心基、五取三、目标 2 的端点及大目标分支。 [内核重放日志](audit/lean-projection-kernel.log) · [Lean 集成测试](SantaTwoValueGapChecks.lean)

纸笔稿给出相同的投影结构，以及五取三的 5/3 紧例和多值区间推论的数学说明。下列 Python 测试用精确有理数复算小规模证书。 [论文](paper/two-value-configuration-lp-gap-2.md)

```sh
python -m unittest discover -s audit -p "test_santa_*.py" -v
```
