import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Card
import Lean.Elab.Tactic.Omega

namespace TwoValueLinks

/-!
本文件核查选项收缩的 Hall 指标、删物收费、两层链接的逐项容纳与极点分支中的整数界。
主文中使用的同调加星、极点提取及最终彩色填充见纸笔证明。
-/

/-- 固定二元项的链接。外部并集有 u 件不在固定项内，另有 h 件在其内。 -/
theorem hall_pair (u h k : ℕ) :
    (2*k ≤ u+h ∧ 2*(k+1) ≤ u+2) ↔ 2*k ≤ u := by omega

/-- 固定三元项后，其他人至多合用其中一件；此式对每个 Hall 子集成立。 -/
theorem hall_triple (u h k : ℕ) :
    (2*k ≤ u+h ∧ 2*(k+1) ≤ u+3) ↔ 2*k ≤ u + min 1 h := by omega

/-- 每个计分项删去若干物品时，其评分的整数系数至多减少删掉的件数。 -/
theorem delete_charge (u h : ℕ) : (u+h-1) - (u-1) ≤ h := by omega

/-- 任意小数评分用同一分母表示时，减去两倍的链接深度只损失相同层数。 -/
theorem depth_budget (num saved denom depth goal : ℕ)
    (score : 2*denom*(goal+depth) < num) (cost : num ≤ saved+2*denom*depth) :
    2*denom*goal < saved := by
  rw [Nat.mul_add] at score
  omega

/-- 三正则计数的两侧同时取等。 -/
theorem regular_counts (n m edges : ℕ) (sparse : n ≤ m)
    (goods : 3*m ≤ edges) (types : edges ≤ 3*n) :
    n = m ∧ edges = 3*n := by omega

/-- n 个三元项各重三分之一，截短一次后，向上取整的目标保持不变。 -/
theorem regular_trim (n : ℕ) (pos : 0 < n) :
    ((2*n-1)+5)/6 = (n+2)/3 := by omega

section
variable {G : Type*} [DecidableEq G]

/-- 第一次把整组三件合为 p；新的公共符号用 p 作别名。 -/
def collapse (p c d g : G) := if g = c ∨ g = d then p else g

/-- 四件扣除后把原 p 送到真选项 T 内保留的 a。 -/
def reroute (p a g : G) := if g = p then a else g

/-- 在已扣除 a 的底集上，改名保持实物互异。 -/
theorem reroute_injective (p a x y : G) (hx : x ≠ a) (hy : y ≠ a)
    (eq : reroute p a x = reroute p a y) : x = y := by
  by_cases h : x = p <;> by_cases h' : y = p <;> simp_all [reroute]

/-- 锚点的剩余计分物都在两次实际收缩后的锚点内。第二次的根取原名。 -/
theorem anchor_survives (T : Finset G) (p a c d z g : G)
    (ha : a ∈ T) (hg : g ∈ T) (ap : a ≠ p) (ac : a ≠ c) (ad : a ≠ d)
    (az : a ≠ z) (gc : g ≠ c) (gd : g ≠ d) (gz : g ≠ z) :
    reroute p a g ∈ (T.image (collapse p c d)) \ {p,z} := by
  by_cases h : g = p
  · rw [show reroute p a g = a by simp [reroute, h]]
    apply Finset.mem_sdiff.mpr
    exact ⟨Finset.mem_image.mpr ⟨a, ha, by simp [collapse, ac, ad]⟩, by simp [ap, az]⟩
  · rw [show reroute p a g = g by simp [reroute, h]]
    exact Finset.mem_sdiff.mpr
      ⟨Finset.mem_image.mpr ⟨g, hg, by simp [collapse, gc, gd]⟩, by simp [h, gz]⟩

/-- 即使外部项仍用删过 a 和公共符号的最小副本，它也含全部应保留的计分物。 -/
theorem outside_survives (R : Finset G) (p a c d z g : G)
    (gp : g ≠ p) (hg : g ∈ R) (ga : g ≠ a) (gc : g ≠ c)
    (gd : g ≠ d) (gz : g ≠ z) :
    reroute p a g ∈ (((R.erase a).image (collapse p c d)).erase p) \ {p,z} := by
  rw [show reroute p a g = g by simp [reroute, gp]]
  apply Finset.mem_sdiff.mpr
  exact ⟨Finset.mem_erase.mpr ⟨gp, Finset.mem_image.mpr
    ⟨g, Finset.mem_erase.mpr ⟨ga, hg⟩, by simp [collapse, gc, gd]⟩⟩, by simp [gp, gz]⟩

end
end TwoValueLinks

#print axioms TwoValueLinks.hall_pair
#print axioms TwoValueLinks.hall_triple
#print axioms TwoValueLinks.delete_charge
#print axioms TwoValueLinks.depth_budget
#print axioms TwoValueLinks.regular_counts
#print axioms TwoValueLinks.regular_trim
#print axioms TwoValueLinks.reroute_injective
#print axioms TwoValueLinks.anchor_survives
#print axioms TwoValueLinks.outside_survives
