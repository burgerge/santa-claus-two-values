# Two-Value Santa Claus Problem — Exact Configuration LP Integrality Gaps

**两值 Santa Claus 问题的精确整数间隙 · 最大最小公平分配 · Lean 4**

张晨阳。本文研究限制型最大最小公平分配（restricted max–min fair allocation）的配置线性规划（configuration LP）。每件不可分物品的价值为 \(1\) 或 \(\varepsilon\)，各人的领取资格可任意不同。

## 全参数定理 · Exact Configuration LP Integrality Gap of 2

**对所有 $0<\varepsilon\le1$，受限两值 Santa Claus 问题的配置 LP 最坏整数间隙恰为 $2$。** 证明从原配置 LP 的可行目标 $T$ 出发，给出所有玩家同时获得至少 $T/2$ 的整数分配。

在 $\varepsilon=1/5,\ T^*=1$ 时，得到精确间隙 $5/3$。从目标 $1$ 的 LP 可行性出发，每位玩家可领取一件合资格大件或三件合资格小件。论文还给出一个允许任意多档价值的区间推论。紧例沿用 Feige 的伴随组。 [完整数学证明](paper/two-value-configuration-lp-gap-2.md) · [精确复算](VERIFICATION.md#全参数间隙二的数学复核)

全参数、五取三和多值区间结果的公开材料为纸笔证明与有理数回归测试。下面的 Lean 4 内核审计覆盖已形式化的两个特殊参数。

## 已形式化的特殊参数

| 参数 | 保证每人的整数所得 | 最大整数间隙 |
| --- | --- | --- |
| $\varepsilon=1/3,\ T^*=1$ | $2/3$ | $3/2$ |
| $\varepsilon/T^*=1/6$ | $T^*/2$ | $2$ |

第一条回答 Haxell 和 Szabó 提出的反例存在性问题。第二条用四件覆盖与末态冲突图的同调估计证明临界参数的上界。两个紧例的构造归属和证明详见论文。[Haxell–Szabó](https://link.springer.com/article/10.1007/s00493-025-00141-7) · [Boehmer–Huang](https://arxiv.org/abs/2611.15392v1) · [Feige](https://www.wisdom.weizmann.ac.il/~feige/mypapers/santaclaus.pdf)

## 论文

[论文 PDF](paper/santa-claus-two-values.pdf) · [LaTeX 源码](paper/santa-claus-two-values.tex)

## Lean 4 复核

- [`TwoValueSanta.santaClaus_twoThirds`](WeightedPairingTheorem.lean) 从原配置 LP 可行性推出价值至少为 $2/3$ 的整数分配。编码将物品价值和阈值同乘三。
- [`SixthSanta.santaClaus_half`](SixthMain.lean) 从原配置 LP 可行性及 $T=6\varepsilon$ 推出价值至少为 $T/2$ 的整数分配，包含 $T>2$ 的分支。

两条上界均通过内核重放。等号实例在论文中验证。使用 Elan 管理 Lean，在此仓库根目录运行以下命令。`lean-toolchain` 与 `lake-manifest.json` 固定了工具链和依赖版本。

```sh
lake exe cache get
lake build
lake env lean --trust=0 -DwarningAsError=true --run KernelAudit.lean --two-value
lake env lean --trust=0 -DwarningAsError=true --run KernelAudit.lean --sixth
```

[复核记录](VERIFICATION.md)列出两个入口重放的声明和依赖规模。审计得到的公理为 `propext`、`Classical.choice` 和 `Quot.sound`。
