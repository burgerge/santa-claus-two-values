# Santa Claus Configuration LP in Lean 4 — Two-Value Gap 2, Five-Item Gap 5/3, and Multivalue Interval Rounding

English · [简体中文](README.zh-CN.md)

张晨阳

This project studies the restricted Santa Claus problem, also called restricted max–min fair allocation. Each indivisible item has a common value for every player who accepts it. Different players can accept different items. The configuration LP assigns fractional weight to acceptable bundles, with total weight at least one per player and capacity one per item. An integer allocation assigns disjoint bundles of original items. The integrality gap compares the configuration LP optimum with the best integer minimum value.

## Main results

| Scope | Result | Lean entry point |
| --- | --- | --- |
| All restricted two-value instances with values $`1`$ and $`\varepsilon`$, for $`0<\varepsilon\le1`$ | Exact worst-case configuration LP gap **2** | [`two_value_exact_gap`](SantaTwoValueGap.lean) |
| Five-item parameter $`\varepsilon=1/5`$ with LP optimum $`T^*=1`$ | Exact worst-case configuration LP gap **5/3** | [`five_exact_gap`](SantaFiveSharp.lean) |
| Arbitrary number of positive values under the interval condition below | At least **half of every feasible target** for every player | [`half_of_small_interval`](SantaMultivalueInterval.lean) |

### All two-value instances — gap 2

For a feasible target $`T>0`$, the result produces an allocation worth at least $`T/2`$ to each player. When $`T\le2`$, let $`r=\lceil T/(2\varepsilon)\rceil`$. Pure-small configurations contain at least $`2r-1`$ items. Represent each large item by a group of $`2r-1`$ dedicated symbols. Two disjoint quotas of size $`r`$ cannot both fit in that group, so choosing a quota from the group redeems one original large item. When $`T\ge2`$, a single Hall matching rounds down both the fractional large-item count and the total item count, losing at most one unit of value. A four-player instance with item values $`1`$ and $`1/2`$ has fractional optimum $`1`$ and integer optimum $`1/2`$. [Upper bound and tight instance](SantaTwoValueGap.lean) · [Additive rounding](SantaTwoValueAdditive.lean)

### Five-item parameter — five-to-three and gap 5/3

When small items are worth $`1/5`$ and the configuration LP is feasible at $`1`$, every player can receive one acceptable large item or three acceptable small items. The result applies to any finite number of players and any deficiency in the matching of large items. [Five-to-three theorem](SantaQuotaConfiguration.lean)

The tight example formalizes Feige's companion-group construction for five items. A central group and five companion groups have five players and four shared large items each. There are **30 players and 74 items**. Every player places weight $`1/5`$ on each of four acceptable large-item singletons and on one five-item small bundle. Each item occurs in at most five of these configurations. A target above $`1`$ would require a large item in every positive-weight bundle. The bundles would need at least 30 units of capacity from only 24 large items. For an allocation strictly above $`3/5`$, some player in the central group and some player in the corresponding companion group would each need at least four small items. Their two lists together contain only six. These certificates give fractional optimum $`1`$ and integer optimum $`3/5`$. [Tight instance and exact gap](SantaFiveSharp.lean) · [Feige's construction](https://www.wisdom.weizmann.ac.il/~feige/mypapers/santaclaus.pdf#page=4)

### Multiple values — half-target guarantee under an interval condition

Let $`T>0`$ be feasible and fix an integer $`r\ge2`$. Every item with value below $`T/2`$ must lie in this interval.

```math
\left[\frac{T}{2r},\,\frac{T}{2r-2}\right).
```

Items worth at least $`T/2`$ act as large items. A qualifying bundle containing only smaller items needs at least $`2r-1`$ items by the strict upper endpoint. Taking any $`r`$ of them suffices by the inclusive lower endpoint. The proof uses the same quotas and returns to the original item values and eligibility. For example, at $`T=1`$ and $`r=2`$ the values $`1/4`$, $`1/3`$ and $`5/12`$ can coexist as small items. An item valued exactly $`1/2`$ meets the target guarantee on its own. [Multivalue theorem](SantaMultivalueInterval.lean) · [Boundary example](SantaExtensionsChecks.lean)

## Shared proof mechanism

The low-target results normalize fractional bundle weights and assign each list a color corresponding to its player. The Hall complex records which collections of lists admit disjoint quotas. A common item order gives nested greedy matching bases. A Hall deficit cut controls each coordinate of the item-wise projection. Summing these estimates forces the homology vanishing needed to find a face containing every color. The matching of symbols in that face then gives disjoint original bundles. [Item-wise projection](RealItemProjection.lean) · [Colorful quotas](QuotaHallColor.lean) · [Written proof](paper/two-value-configuration-lp-gap-2.md)

## Earlier special parameters

The earlier special-parameter proofs give value $`2/3`$ at $`\varepsilon=1/3,\ T=1`$ and value $`T/2`$ at $`\varepsilon/T=1/6`$. They use weighted pairings and a four-item covering argument with a residual homology bound, respectively. [One-third theorem](WeightedPairingTheorem.lean) · [One-sixth theorem](SixthMain.lean) · [Special-parameter paper](paper/santa-claus-two-values.pdf)

## Reproduce the kernel checks

Run these commands from the repository root with the pinned Lean and Mathlib versions. The kernel audit checks the transitive dependencies and declaration types against a fresh kernel environment. The proof dependencies use `propext`, `Classical.choice` and `Quot.sound`. [Audit record](VERIFICATION.md)

~~~sh
lake exe cache get
lake build
lake env lean --trust=0 -DwarningAsError=true --run KernelAudit.lean --five-multivalue
lake env lean --trust=0 -DwarningAsError=true --run KernelAudit.lean --projection-gap
lake env lean --trust=0 -DwarningAsError=true --run KernelAudit.lean --two-value
lake env lean --trust=0 -DwarningAsError=true --run KernelAudit.lean --sixth
python -m unittest discover -s audit -p "test_santa_*.py" -v
~~~
