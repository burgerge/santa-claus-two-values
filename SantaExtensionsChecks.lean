
import SantaFiveSharp
import SantaMultivalueInterval

set_option autoImplicit false

namespace SantaExtensionChecks

open SixthSanta

/-- 核对伴随组的规模，以及两个最优值的严格上界。 -/
example : Fintype.card TightFive.Player = 30 ∧ Fintype.card TightFive.Item = 74 := by decide

example : ¬ HasAllocation TightFive.accepts TightFive.big (1 / 5) (4 / 5) :=
  TightFive.no_more_than_three_fifths (by norm_num)

example : ¬ ∃ w, Feasible TightFive.accepts TightFive.big (1 / 5) (6 / 5) w :=
  TightFive.no_fractional_above_one (by norm_num)

private noncomputable def values (g : Fin 4) : ℝ :=
  if g = 0 then 1 / 4 else if g = 1 then 1 / 3 else if g = 2 then 5 / 12 else 1 / 2

private noncomputable def singleWeight (C : Finset (Fin 4)) (_ : Unit) (B : Finset (Fin 4)) : ℝ :=
  if B = C then 1 else 0

private theorem single (C : Finset (Fin 4)) (enough : (1 : ℝ) ≤ ∑ g ∈ C, values g) :
    RestrictedSanta.Feasible (fun _ : Unit => Finset.univ) values 1 (singleWeight C) := by
  classical
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p B
    unfold singleWeight
    split <;> norm_num
  · intro p B positive
    have eq : B = C := by
      by_contra! different
      simp [singleWeight, different] at positive
    exact ⟨Finset.subset_univ _, eq.symm ▸ enough⟩
  · intro p
    simp [singleWeight]
  · intro g
    rw [Fintype.sum_unique, Finset.sum_eq_single C]
    · by_cases hg : g ∈ C <;> simp [singleWeight, hg]
    · intro B _ different
      simp [singleWeight, different]
    · simp

/-- 三种不同的小物品正好达到配置目标，第四件恰好等于大件阈值。 -/
example : RestrictedSanta.HasAllocation (fun _ : Unit => Finset.univ) values (1 / 2) := by
  apply RestrictedSanta.half_of_small_interval 2 (by decide) (T := 1) (by norm_num)
  · intro g smaller
    fin_cases g <;> norm_num [values] at *
  · apply single {0, 1, 2}
    norm_num [values, Finset.sum_insert, show (0 : Fin 4) ∉ ({1, 2} : Finset (Fin 4)) by decide,
      show (1 : Fin 4) ≠ 2 by decide]

end SantaExtensionChecks
