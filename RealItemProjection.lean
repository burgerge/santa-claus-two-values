
import RealFaceAdjoint
import Mathlib.Data.Finsupp.Basic
import Mathlib.Tactic.Linarith

set_option autoImplicit false

namespace RealFaceChains

variable {V G : Type*} [Fintype V] [LinearOrder V]
variable [Fintype G] [DecidableEq G]

/-- 标准面坐标中的平方能量。 -/
noncomputable def faceEnergy (c : Chain V) : ℝ := ∑ s : Finset V, c s ^ 2

omit [LinearOrder V] in
theorem faceEnergy_eq_dot (c : Chain V) : faceEnergy c = dot c c := by
  simp only [faceEnergy, dot_sum, pow_two]

/-- 只保留载体包含指定物品的面坐标。 -/
noncomputable def itemEnergy (P : Finset V → Finset G) (g : G) (c : Chain V) : ℝ :=
  ∑ s : Finset V, if g ∈ P s then c s ^ 2 else 0

/-- 指定物品在名单权重下的总负载。 -/
noncomputable def itemMass (items : V → Finset G) (a : V → ℝ) (g : G) : ℝ :=
  ∑ v, if g ∈ items v then a v ^ 2 else 0

private noncomputable def mask (P : Finset V → Finset G) (g : G) (c : Chain V) :
    Chain V :=
  c.filter (fun s => g ∉ P s)

omit [Fintype V] [LinearOrder V] [Fintype G] in
private theorem mask_apply (P : Finset V → Finset G) (g : G) (c : Chain V)
    (s : Finset V) : mask P g c s = if g ∈ P s then 0 else c s := by
  classical
  by_cases hg : g ∈ P s <;> simp [mask, hg]

omit [LinearOrder V] [Fintype G] in
private theorem energy_mask (P : Finset V → Finset G) (g : G) (c : Chain V) :
    faceEnergy (mask P g c) = faceEnergy c - itemEnergy P g c := by
  rw [eq_sub_iff_add_eq]
  unfold faceEnergy itemEnergy
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro s _
  rw [mask_apply]
  split <;> simp_all

omit [LinearOrder V] [Fintype G] in
private theorem mass_mask (items : V → Finset G) (a : V → ℝ) (g : G) :
    (∑ v, (if g ∈ items v then 0 else a v) ^ 2) = (∑ v, a v ^ 2) - itemMass items a g := by
  rw [eq_sub_iff_add_eq]
  unfold itemMass
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro v _
  split <;> simp_all

omit [Fintype G] in
/-- 每个非零输出坐标只由合法删点贡献时，可将对应物品的掩膜同时移到输入和权重上。 -/
theorem item_projection (items : V → Finset G) (P : Finset V → Finset G)
    (a : V → ℝ) (c : Chain V) (g : G)
    (compatible : ∀ (s : Finset V) (v : V), coboundary a c s ≠ 0 → g ∉ P s →
      v ∈ s → a v ≠ 0 → c (s.erase v) ≠ 0 → g ∉ P (s.erase v) ∧ g ∉ items v) :
    faceEnergy (coboundary a c) - itemEnergy P g (coboundary a c) ≤
      ((∑ v, a v ^ 2) - itemMass items a g) * (faceEnergy c - itemEnergy P g c) := by
  classical
  let b : V → ℝ := fun v => if g ∈ items v then 0 else a v
  have coefficient (s : Finset V) (hs : coboundary a c s ≠ 0) (hg : g ∉ P s) :
      coboundary a c s = coboundary b (mask P g c) s := by
    rw [coboundary_coefficient, coboundary_coefficient]
    apply Finset.sum_congr rfl
    intro v hv
    rw [mask_apply]
    by_cases ha : a v = 0
    · simp [b, ha]
    by_cases hc : c (s.erase v) = 0
    · simp [hc]
    obtain ⟨hErase, hItem⟩ := compatible s v hs hg hv ha hc
    simp [b, hErase, hItem]
  have projected :
      faceEnergy (mask P g (coboundary a c)) ≤
        faceEnergy (coboundary b (mask P g c)) := by
    unfold faceEnergy
    apply Finset.sum_le_sum
    intro s _
    rw [mask_apply]
    split
    · simp only [zero_pow (by decide : 2 ≠ 0)]
      positivity
    · rename_i hs
      by_cases hz : coboundary a c s = 0
      · simpa only [hz, zero_pow (by decide : 2 ≠ 0)] using
          sq_nonneg (coboundary b (mask P g c) s)
      · rw [coefficient s hz hs]
  have energy := full_energy b (mask P g c)
  simp only [← faceEnergy_eq_dot] at energy
  have nonneg : 0 ≤ faceEnergy (boundary b (mask P g c)) :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [energy_mask] at projected
  have bound := projected.trans (show faceEnergy (coboundary b (mask P g c)) ≤
    (∑ v, b v ^ 2) * faceEnergy (mask P g c) by linarith)
  rwa [energy_mask, show (∑ v, b v ^ 2) = _ from mass_mask items a g] at bound


omit [LinearOrder V] in
theorem sum_itemEnergy (P : Finset V → Finset G) (c : Chain V) :
    (∑ g, itemEnergy P g c) = ∑ s : Finset V, ((P s).card : ℝ) * c s ^ 2 := by
  classical
  simp only [itemEnergy]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  rw [← Finset.sum_filter]
  simp

omit [LinearOrder V] in
theorem sum_itemMass (items : V → Finset G) (a : V → ℝ) :
    (∑ g, itemMass items a g) = ∑ v, ((items v).card : ℝ) * a v ^ 2 := by
  classical
  simp only [itemMass]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v _
  rw [← Finset.sum_filter]
  simp

omit [LinearOrder V] [Fintype G] in
private theorem itemEnergy_nonneg (P : Finset V → Finset G) (g : G) (c : Chain V) :
    0 ≤ itemEnergy P g c := by
  unfold itemEnergy
  apply Finset.sum_nonneg
  intro s _
  split <;> positivity

omit [LinearOrder V] [Fintype G] [DecidableEq G] in
theorem faceEnergy_pos {c : Chain V} (hc : c ≠ 0) : 0 < faceEnergy c := by
  have hs : ∃ s, c s ≠ 0 := by
    by_contra! hz
    apply hc
    ext s
    exact hz s
  obtain ⟨s, hs⟩ := hs
  unfold faceEnergy
  exact lt_of_lt_of_le (sq_pos_of_ne_zero hs)
    (Finset.single_le_sum (fun t _ => sq_nonneg (c t)) (Finset.mem_univ s))

/-- 逐物品不等式求和后，得到谐波链存在所需的容量上界。 -/
theorem projection_mass_bound (items : V → Finset G) (P : Finset V → Finset G)
    (a : V → ℝ) (c : Chain V) (d e : ℕ)
    (capacity : ∀ g, itemMass items a g ≤ 1)
    (source : ∀ s, c s ≠ 0 → (P s).card = d)
    (target : ∀ s, coboundary a c s ≠ 0 → (P s).card ≤ e)
    (compatible : ∀ (g : G) (s : Finset V) (v : V),
      coboundary a c s ≠ 0 → g ∉ P s → v ∈ s → a v ≠ 0 →
      c (s.erase v) ≠ 0 → g ∉ P (s.erase v) ∧ g ∉ items v)
    (cycle : boundary a c = 0) (nonzero : c ≠ 0) :
    (∑ g, itemMass items a g) ≤ d + ((e : ℝ) - d) * (∑ v, a v ^ 2) := by
  classical
  let y := coboundary a c
  let W := ∑ v, a v ^ 2
  let X := faceEnergy c
  let pm := fun g => itemEnergy P g c
  let qm := fun g => itemEnergy P g y
  let μ := itemMass items a
  have yValue : faceEnergy y = W * X := by
    have energy := full_energy a c
    rw [cycle, map_zero, zero_add, ← faceEnergy_eq_dot, ← faceEnergy_eq_dot] at energy
    exact energy
  have pSum : (∑ g, pm g) = (d : ℝ) * X := by
    change (∑ g, itemEnergy P g c) = _
    rw [sum_itemEnergy, show X = ∑ s, c s ^ 2 from rfl, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro s _
    by_cases h : c s = 0
    · simp [h]
    · rw [source s h]
  have qSum : (∑ g, qm g) ≤ (e : ℝ) * (W * X) := by
    change (∑ g, itemEnergy P g y) ≤ _
    rw [sum_itemEnergy, ← yValue, faceEnergy, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro s _
    by_cases h : y s = 0
    · simp [h]
    · exact mul_le_mul_of_nonneg_right (by exact_mod_cast target s h) (sq_nonneg _)
  have term (g : G) : μ g * X - pm g ≤ qm g - W * pm g := by
    have h := item_projection items P a c g (compatible g)
    change faceEnergy y - qm g ≤ (W - μ g) * (X - pm g) at h
    rw [yValue] at h
    have z : μ g * pm g ≤ pm g :=
      mul_le_of_le_one_left (itemEnergy_nonneg P g c) (capacity g)
    linarith only [h, z]
  have totals := Finset.sum_le_sum (s := (Finset.univ : Finset G)) fun g _ => term g
  simp only [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum] at totals
  rw [pSum] at totals
  have result : (∑ g, μ g) * X ≤ ((d : ℝ) + ((e : ℝ) - d) * W) * X := by
    linarith only [totals, qSum]
  exact le_of_mul_le_mul_right result (faceEnergy_pos nonzero)

#print axioms item_projection
#print axioms projection_mass_bound

end RealFaceChains
