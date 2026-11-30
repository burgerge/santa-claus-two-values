import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace SantaPacking

open scoped BigOperators

variable {J L : Type*} [Fintype L]

/-- 有限多个松弛量可以共用一个正扰动半径。零松弛量只容许零方向。 -/
private theorem smallOnFinset {X : Type*} (s : Finset X) (slack drift : X → ℝ)
    (nonnegative : ∀ i, 0 ≤ slack i) (fixed : ∀ i, slack i = 0 → drift i = 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ i ∈ s, ε * |drift i| ≤ slack i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, zero_lt_one, by simp⟩
  | @insert i s outside old =>
    obtain ⟨ε, hε, previous⟩ := old
    by_cases zero : slack i = 0
    · refine ⟨ε, hε, ?_⟩
      intro j h
      rcases Finset.mem_insert.mp h with rfl | hj
      · simp [fixed _ zero, zero]
      · exact previous j hj
    · have pos : 0 < slack i := lt_of_le_of_ne (nonnegative i) (Ne.symm zero)
      have den : 0 < |drift i| + 1 := by linarith [abs_nonneg (drift i)]
      let pick := slack i / (|drift i| + 1)
      have hp : 0 < pick := div_pos pos den
      refine ⟨min ε pick, lt_min hε hp, ?_⟩
      intro j h
      rcases Finset.mem_insert.mp h with rfl | hj
      · apply le_trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (abs_nonneg _))
        have eq : pick * (|drift j| + 1) = slack j := (div_mul_cancel₀ _ (ne_of_gt den))
        linarith [mul_add pick |drift j| 1]
      · exact le_trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (abs_nonneg _))
          (previous j hj)

def consumption (matrix : J → L → ℝ) (x : L → ℝ) (j : J) : ℝ :=
  ∑ i, x i * matrix j i

def packing (matrix : J → L → ℝ) (bound : J → ℝ) (x : L → ℝ) : Prop :=
  (∀ i, 0 ≤ x i) ∧ ∀ j, consumption matrix x j ≤ bound j

/-- 极点没有非零扰动同时保住零权项和所有紧约束。 -/
theorem extremeDirection [Fintype J] (matrix : J → L → ℝ) (bound : J → ℝ) (x : L → ℝ)
    (feas : packing matrix bound x)
    (midpoint : ∀ y z, packing matrix bound y → packing matrix bound z →
      (∀ i, y i + z i = 2 * x i) → y = x)
    (v : L → ℝ) (zeros : ∀ i, x i = 0 → v i = 0)
    (tight : ∀ j, consumption matrix x j = bound j → consumption matrix v j = 0) :
    v = 0 := by
  classical
  let slack : L ⊕ J → ℝ := Sum.elim x (fun j => bound j - consumption matrix x j)
  let drift : L ⊕ J → ℝ := Sum.elim v (consumption matrix v)
  have nonnegative : ∀ i, 0 ≤ slack i := by
    intro i
    cases i with
    | inl i => exact feas.1 i
    | inr j => exact sub_nonneg.mpr (feas.2 j)
  have fixed : ∀ i, slack i = 0 → drift i = 0 := by
    intro i h
    cases i with
    | inl i => exact zeros i h
    | inr j =>
      change bound j - consumption matrix x j = 0 at h
      exact tight j (sub_eq_zero.mp h).symm
  obtain ⟨ε, positive, radius⟩ := smallOnFinset Finset.univ slack drift nonnegative fixed
  let y (i : L) := x i + ε * v i
  let z (i : L) := x i - ε * v i
  have size (a : ℝ) : -(ε * |a|) ≤ ε * a ∧ ε * a ≤ ε * |a| := by
    have lower := mul_le_mul_of_nonneg_left (neg_abs_le a) (le_of_lt positive)
    have upper := mul_le_mul_of_nonneg_left (le_abs_self a) (le_of_lt positive)
    simpa only [mul_neg] using And.intro lower upper
  have yLoad (j : J) : consumption matrix y j =
      consumption matrix x j + ε * consumption matrix v j := by
    simp only [consumption, y, add_mul, Finset.sum_add_distrib, mul_assoc, Finset.mul_sum]
  have zLoad (j : J) : consumption matrix z j =
      consumption matrix x j - ε * consumption matrix v j := by
    simp only [consumption, z, sub_mul, Finset.sum_sub_distrib, mul_assoc, Finset.mul_sum]
  have weightBound (i : L) : ε * |v i| ≤ x i := radius (Sum.inl i) (Finset.mem_univ _)
  have rowBound (j : J) :
      ε * |consumption matrix v j| ≤ bound j - consumption matrix x j :=
    radius (Sum.inr j) (Finset.mem_univ _)
  have fy : packing matrix bound y := by
    refine ⟨fun i => ?_, fun j => ?_⟩
    · unfold y
      linarith [weightBound i, (size (v i)).1]
    · rw [yLoad]
      linarith [rowBound j, (size (consumption matrix v j)).2]
  have fz : packing matrix bound z := by
    refine ⟨fun i => ?_, fun j => ?_⟩
    · unfold z
      linarith [weightBound i, (size (v i)).2]
    · rw [zLoad]
      linarith [rowBound j, (size (consumption matrix v j)).1]
  have same := midpoint y z fy fz (by intro i; simp only [y, z]; ring)
  funext i
  have holds : x i + ε * v i = x i := congrFun same i
  have product : ε * v i = 0 := by linarith
  exact (mul_eq_zero.mp product).resolve_left (ne_of_gt positive)

/-- 任一极点的正权列数至多是紧约束数。 -/
theorem extremeSupportBound [Fintype J] (matrix : J → L → ℝ) (bound : J → ℝ) (x : L → ℝ)
    (feas : packing matrix bound x)
    (midpoint : ∀ y z, packing matrix bound y → packing matrix bound z →
      (∀ i, y i + z i = 2 * x i) → y = x) :
    Fintype.card {i // 0 < x i} ≤ Fintype.card {j // consumption matrix x j = bound j} := by
  classical
  let col (i : {i // 0 < x i}) (j : {j // consumption matrix x j = bound j}) := matrix j i
  have independent : LinearIndependent ℝ col := by
    apply Fintype.linearIndependent_iff.mpr
    intro coeff relation
    let v (i : L) : ℝ := if hi : 0 < x i then coeff ⟨i, hi⟩ else 0
    have zeros (i : L) (eq : x i = 0) : v i = 0 := by simp [v, eq]
    have tight (j : J) (eq : consumption matrix x j = bound j) : consumption matrix v j = 0 := by
      have value := congrFun relation (⟨j,eq⟩ : {j // consumption matrix x j = bound j})
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, col, Pi.zero_apply] at value
      unfold consumption
      let positive := Finset.univ.filter fun i : L => 0 < x i
      have positiveMem (i : L) : i ∈ positive ↔ 0 < x i := by simp [positive]
      calc
        ∑ i : L, v i * matrix j i = ∑ i ∈ positive, v i * matrix j i := by
          symm
          apply Finset.sum_subset (Finset.subset_univ _)
          intro i _ outside
          have no : ¬ 0 < x i := fun hi => outside ((positiveMem i).mpr hi)
          simp [v, no]
        _ = ∑ i : {i // 0 < x i}, v i * matrix j i :=
          Finset.sum_subtype positive positiveMem _
        _ = 0 := by
          have v_eq (i : {i // 0 < x i}) : v i.val = coeff i := by simp [v, i.property]
          simp_rw [v_eq]
          convert value using 2
    have all := extremeDirection matrix bound x feas midpoint v zeros tight
    intro i
    have zero := congrFun all i.val
    simpa [v, i.property] using zero
  simpa only [Module.finrank_fintype_fun_eq_card] using
    LinearIndependent.fintype_card_le_finrank independent

end SantaPacking

#print axioms SantaPacking.extremeDirection
#print axioms SantaPacking.extremeSupportBound
