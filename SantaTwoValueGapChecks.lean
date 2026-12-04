
import SantaTwoValueGap

set_option autoImplicit false

namespace SantaTwoValueChecks

open SixthSanta

/-- 一个小例子核对嵌套的贪心基和物品顺序。 -/
example :
    QuotaHall.basis (fun _ : Fin 2 => ({0, 1} : Finset (Fin 3))) {0} Finset.univ = {0} ∧
    QuotaHall.basis (fun _ : Fin 2 => ({0, 1} : Finset (Fin 3))) {0, 1} Finset.univ = {0, 1} := by
  decide

private noncomputable def allWeight {n : ℕ} (_ : Unit) (B : Finset (Fin n)) : ℝ :=
  if B = Finset.univ then 1 else 0

private theorem allFeasible (n : ℕ) (ε T : ℝ) (ht : T ≤ ε * n) :
    Feasible (fun _ : Unit => (Finset.univ : Finset (Fin n))) ∅ ε T allWeight := by
  classical
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p B
    unfold allWeight
    split <;> norm_num
  · intro p B hp
    have hB : B = Finset.univ := by
      by_contra hB
      simp [allWeight, hB] at hp
    subst B
    exact ⟨Finset.Subset.rfl, by simpa [value] using ht⟩
  · intro p
    simp [allWeight]
  · intro g
    rw [Fintype.sum_unique]
    have single :
        (∑ B : Finset (Fin n), if g ∈ B then allWeight () B else 0) = 1 := by
      rw [Finset.sum_eq_single (Finset.univ : Finset (Fin n))]
      · simp [allWeight]
      · intro B _ diff
        simp [allWeight, diff]
      · simp
    rw [single]

example : ExactQuota (fun _ : Unit => (Finset.univ : Finset (Fin 5))) ∅ 3 :=
  five_take_three (allFeasible 5 (1 / 5) 1 (by norm_num))

example : HasAllocation (fun _ : Unit => (Finset.univ : Finset (Fin 8))) ∅ (1 / 4) 1 := by
  have h := two_value_half (ε := (1 / 4 : ℝ)) (T := 2) (by norm_num) (by norm_num)
    (by norm_num) (allFeasible 8 (1 / 4) 2 (by norm_num))
  norm_num at h
  exact h

example : HasAllocation (fun _ : Unit => (Finset.univ : Finset (Fin 12))) ∅ (1 / 4) (3 / 2) :=
  two_value_half (by norm_num) (by norm_num) (by norm_num) (allFeasible 12 (1 / 4) 3 (by norm_num))

example : ¬ HasAllocation TightTwoValue.accepts TightTwoValue.big (1 / 2) (3 / 5) :=
  TightTwoValue.no_more_than_half (by norm_num)

end SantaTwoValueChecks
