import PackingExtreme
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Tactic.FunProp

namespace SantaPacking

open scoped BigOperators

variable {J L : Type*} [Fintype L]

def objective (coeff x : L → ℝ) : ℝ := ∑ i, x i * coeff i

theorem continuous_objective (coeff : L → ℝ) : Continuous (objective coeff) := by
  unfold objective
  fun_prop

/-- 有界的有限包装多面体可取一个最优极点。 -/
theorem existsOptimalExtreme (matrix : J → L → ℝ) (bound : J → ℝ) (coeff seed : L → ℝ)
    (feas : packing matrix bound seed) (upper : ∀ x, packing matrix bound x → ∀ i, x i ≤ 1) :
    ∃ x, packing matrix bound x ∧
      (∀ z, packing matrix bound z → objective coeff z ≤ objective coeff x) ∧
      ∀ y z, packing matrix bound y → packing matrix bound z →
        (∀ i, y i + z i = 2 * x i) → y = x := by
  let A : Set (L → ℝ) := {x | packing matrix bound x}
  have closedA : IsClosed A := by
    change IsClosed ({x | ∀ i, 0 ≤ x i} ∩ {x | ∀ j, consumption matrix x j ≤ bound j})
    apply IsClosed.inter
    · simp only [Set.ofPred_forall]
      exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
    · simp only [Set.ofPred_forall]
      exact isClosed_iInter fun j => isClosed_le (continuous_objective (matrix j)) continuous_const
  have compactA : IsCompact A :=
    (isCompact_Icc (a := (0 : L → ℝ)) (b := (1 : L → ℝ))).of_isClosed_subset closedA
      (fun x hx => ⟨hx.1, upper x hx⟩)
  let obj := objective coeff
  have cont : Continuous obj := continuous_objective coeff
  obtain ⟨m, hm, maximum⟩ := compactA.exists_isMaxOn ⟨seed, feas⟩ cont.continuousOn
  let B : Set (L → ℝ) := A ∩ {x | obj x = obj m}
  have compactB : IsCompact B := compactA.inter_right (isClosed_eq cont continuous_const)
  obtain ⟨x, extreme⟩ := compactB.extremePoints_nonempty ⟨m, hm, rfl⟩
  obtain ⟨⟨inA, sameMax⟩, extreme⟩ := mem_extremePoints_iff_left.mp extreme
  change obj x = obj m at sameMax
  refine ⟨x, inA, ?_, ?_⟩
  · intro z hz
    change obj z ≤ obj x
    rw [sameMax]
    exact maximum hz
  · intro y z hy hz average
    have sum : obj y + obj z = 2 * obj x := by
      unfold obj objective
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      linarith [congrArg (fun t : ℝ => t * coeff i) (average i)]
    have optY : obj y ≤ obj m := maximum (show y ∈ A from hy)
    have optZ : obj z ≤ obj m := maximum (show z ∈ A from hz)
    have inBY : y ∈ B := ⟨hy, show obj y = obj m by linarith⟩
    have inBZ : z ∈ B := ⟨hz, show obj z = obj m by linarith⟩
    apply extreme y inBY z inBZ
    refine ⟨(1 : ℝ) / 2, (1 : ℝ) / 2, by norm_num, by norm_num, by norm_num, ?_⟩
    funext i
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    linarith [average i]

end SantaPacking

#print axioms SantaPacking.existsOptimalExtreme
