import PairingScores
import PackingOptimum

namespace TwoValueSanta

open scoped BigOperators

variable {I L : Type*} [Fintype I] [DecidableEq I] [Fintype L]

/-- 同型计分项合并到同一个物品集合。真实标签可继续分别保留。 -/
noncomputable def combined (sets : L → Finset I) (w : L → ℝ) (s : Finset I) : ℝ :=
  ∑ v, if sets v = s then w v else 0

omit [Fintype I] in
theorem combined_nonneg (sets : L → Finset I) (w : L → ℝ) (h : ∀ i, 0 ≤ w i) (s : Finset I) :
    0 ≤ combined sets w s := by
  unfold combined
  apply Finset.sum_nonneg
  intro i _
  split_ifs
  · exact h i
  · exact le_rfl

omit [Fintype I] in
theorem combined_forbidden (sets : L → Finset I) (w : L → ℝ) (s : Finset I)
    (absent : ∀ i, sets i ≠ s) :
    combined sets w s = 0 := by simp [combined, absent]

private theorem combine_linear (sets : L → Finset I) (w : L → ℝ) (f : Finset I → ℝ) :
    (∑ s, combined sets w s * f s) = ∑ i, w i * f (sets i) := by
  unfold combined
  simp_rw [Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  simp [eq_comm]

theorem combined_score (sets : L → Finset I) (w : L → ℝ) :
    score (fun s : Finset I => s) (combined sets w) = score sets w := by
  simpa only [score, mul_comm] using
    combine_linear sets w (fun s => ((s.card - 1 : ℕ) : ℝ))

theorem combined_load (sets : L → Finset I) (w : L → ℝ) (g : I) :
    load (fun s : Finset I => s) (combined sets w) g = load sets w g := by
  simpa only [load, mul_ite, mul_one, mul_zero] using
    combine_linear sets w (fun s => if g ∈ s then 1 else 0)

section Optimal

variable {T : Type*} [Fintype T]

/-- 物品约束的矩阵是实际候选类型在逐件物品上的关联矩阵。 -/
def incidence (sets : T → Finset I) (g : I) (s : T) : ℝ :=
  if g ∈ sets s then 1 else 0

omit [Fintype I] in
private theorem incidence_consumption (sets : T → Finset I) (x : T → ℝ) (g : I) :
    SantaPacking.consumption (incidence sets) x g = load sets x g := by
  unfold SantaPacking.consumption incidence load
  simp_rw [mul_ite, mul_one, mul_zero]

omit [Fintype I] [DecidableEq I] in
private theorem incidence_objective (sets : T → Finset I) (w : T → ℝ) :
    SantaPacking.objective (fun s => ((sets s).card - 1 : ℕ)) w = score sets w := by
  unfold SantaPacking.objective score
  simp_rw [mul_comm]

/-- 在有限的候选类型上取最优极点。正权类型数至多为紧物品约束数。 -/
theorem optimize_types (sets : T → Finset I) (nonempty : ∀ s, (sets s).Nonempty)
    (seed : T → ℝ) (nonneg : ∀ s, 0 ≤ seed s) (cap : ∀ g, load sets seed g ≤ 1) :
    ∃ w : T → ℝ, (∀ s, 0 ≤ w s) ∧ (∀ g, load sets w g ≤ 1) ∧
      (∀ x, (∀ s, 0 ≤ x s) → (∀ g, load sets x g ≤ 1) → score sets x ≤ score sets w) ∧
      Fintype.card {s // 0 < w s} ≤ Fintype.card {g // load sets w g = 1} := by
  classical
  let matrix := incidence sets
  let feasible (x : T → ℝ) : Prop := SantaPacking.packing matrix (fun _ => 1) x
  have characterize (x : T → ℝ) : feasible x ↔ (∀ s, 0 ≤ x s) ∧ ∀ g, load sets x g ≤ 1 := by
    simp only [feasible, SantaPacking.packing, matrix, incidence_consumption]
  have upper (x : T → ℝ) (hx : feasible x) (s : T) : x s ≤ 1 := by
    obtain ⟨g, hg⟩ := nonempty s
    obtain ⟨hxpos, hcap⟩ := (characterize x).mp hx
    apply le_trans _ (hcap g)
    unfold load
    have term : (if g ∈ sets s then x s else 0) ≤
        ∑ j, if g ∈ sets j then x j else 0 := by
      apply Finset.single_le_sum (f := fun j => if g ∈ sets j then x j else 0) _ (Finset.mem_univ s)
      intro j _
      split_ifs
      · exact hxpos j
      · exact le_rfl
    simpa [hg] using term
  obtain ⟨w, valid, maximal, midpoint⟩ :=
    SantaPacking.existsOptimalExtreme matrix (fun _ => 1)
      (fun s => ((sets s).card - 1 : ℕ)) seed ((characterize seed).mpr ⟨nonneg, cap⟩) upper
  have props := (characterize w).mp valid
  refine ⟨w, props.1, props.2, ?_, ?_⟩
  · intro x pos capacity
    simpa only [incidence_objective] using maximal x ((characterize x).mpr ⟨pos, capacity⟩)
  · have support := SantaPacking.extremeSupportBound matrix (fun _ => 1) w valid midpoint
    simpa only [matrix, incidence_consumption] using support

end Optimal

end TwoValueSanta

#print axioms TwoValueSanta.combined_score
#print axioms TwoValueSanta.combined_load
#print axioms TwoValueSanta.optimize_types
