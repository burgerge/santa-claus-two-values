# Two-Value Santa Claus — Exact Configuration LP Gap 2 and Five-to-Three Rounding

English · [简体中文](README.zh-CN.md)

张晨阳

**Worst-case configuration LP integrality gap $`2`$ for the full restricted two-value model.** Each indivisible item has a common positive value of $`1`$ or $`\varepsilon`$ for the players who accept it. For every $`0<\varepsilon\le1`$, feasibility at target $`T`$ guarantees a disjoint allocation worth at least $`T/2`$ to every player. The written proof uses Feige's companion groups for sharpness. The Lean proof includes a tight four-player instance. [Full proof](paper/two-value-configuration-lp-gap-2.md) · [Feige](https://www.wisdom.weizmann.ac.il/~feige/mypapers/santaclaus.pdf#page=5)

**中文概览。** 全两值模型的最坏配置 LP 整数间隙恰为 2。五取三情形的精确间隙为 5/3。[中文介绍](README.zh-CN.md)

## Results and verification

| Result | Verification |
| --- | --- |
| Exact worst-case gap $`2`$ over the full two-value model | [Lean exact gap](SantaTwoValueGap.lean), including both the uniform bound and a tight instance |
| With small-item value $`1/5`$ and a feasible target of $`1`$, every player can receive a large item or three small items. The gap is $`5/3`$ on instances with LP optimum $`1`$. | [Lean five-to-three theorem](SantaQuotaConfiguration.lean). The matching lower bound for the fixed five-item parameter is given in the written proof. |
| A $`T/2`$ guarantee for a class of instances with arbitrarily many item values in the specified interval | Written corollary |
| With small-item value $`1/3`$, feasibility at $`1`$ guarantees an integral value of $`2/3`$ | Lean upper bound [`TwoValueSanta.santaClaus_twoThirds`](WeightedPairingTheorem.lean). The tight gap $`3/2`$ follows from the example in the paper. |
| With $`\varepsilon/T=1/6`$, feasibility at $`T`$ guarantees an integral value of $`T/2`$ | Lean upper bound [`SixthSanta.santaClaus_half`](SixthMain.lean). The tight gap $`2`$ follows from the example in the paper. |

## Proof ideas

The full-parameter proof turns fractional configurations into weighted lists, with a color for each player. A Hall complex records which lists can receive disjoint quotas. Greedy matching bases, taken in one common item order, are nested. A Hall deficit cut then supports a projection estimate for each item. Summing these estimates gives the homology vanishing needed to select one list per color. For $`T\le2`$ this yields disjoint quotas of $`r`$ items from lists of size $`2r-1`$, with a symbol group representing each indivisible large item. For $`T\ge2`$ the Lean proof rounds total and large-item counts by one Hall matching. [Item-wise projection](RealItemProjection.lean) · [Full proof](paper/two-value-configuration-lp-gap-2.md)

The earlier special-parameter proofs use weighted pairings at $`1/3`$, and a four-item covering argument with a residual homology bound at $`1/6`$. The sharp examples and their provenance are given in the paper. [Special-parameter paper](paper/santa-claus-two-values.pdf) · [LaTeX source](paper/santa-claus-two-values.tex) · [Haxell–Szabó](https://link.springer.com/article/10.1007/s00493-025-00141-7) · [Boehmer–Huang](https://arxiv.org/abs/2611.15392v1)

## Reproduce the checks

Run the following from the repository root with the pinned Lean and Mathlib versions. The `--projection-gap` entry replays the item-wise projection, five-to-three theorem, and exact gap. The other entries replay the two special-parameter upper bounds. All use the standard Lean axioms `propext`, `Classical.choice` and `Quot.sound`. [Verification record](VERIFICATION.md)

~~~sh
lake exe cache get
lake build
lake env lean --trust=0 -DwarningAsError=true --run KernelAudit.lean --projection-gap
lake env lean --trust=0 -DwarningAsError=true --run KernelAudit.lean --two-value
lake env lean --trust=0 -DwarningAsError=true --run KernelAudit.lean --sixth
python -m unittest discover -s audit -p "test_santa_*.py" -v
~~~
