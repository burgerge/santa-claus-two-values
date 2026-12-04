
import SantaQuotaConfiguration
import SantaTwoValueAdditive
import Mathlib.Tactic.FinCases

set_option autoImplicit false

namespace SixthSanta

universe u v

/-- 在原两值配置 LP 中，任意正的可行目标都能保留一半。 -/
theorem two_value_half {P G : Type*} [Fintype P] [Fintype G] [DecidableEq G]
    {liked : P → Finset G} {big : Finset G} {ε T : ℝ} {w : P → Finset G → ℝ}
    (ePos : 0 < ε) (eLe : ε ≤ 1) (target : 0 < T)
    (h : Feasible liked big ε T w) : HasAllocation liked big ε (T / 2) := by
  by_cases low : T ≤ 2
  · exact half_at_most_two ePos target low h
  · obtain ⟨give, legal, distinct⟩ := additive_rounding ePos.le eLe h target.le
    exact ⟨give, fun p => ⟨(legal p).1, (show T / 2 ≤ T - 1 by linarith).trans (legal p).2⟩,
      distinct⟩

namespace TightTwoValue

def big : Finset (Fin 6) := {0, 1}

def large (p : Fin 4) : Fin 6 := if p.val < 2 then 0 else 1

def small (p : Fin 4) : Finset (Fin 6) :=
  if p = 0 then {2, 3} else if p = 1 then {4, 5} else if p = 2 then {2, 4} else {3, 5}

def accepts (p : Fin 4) : Finset (Fin 6) := insert (large p) (small p)

noncomputable def weight (p : Fin 4) (B : Finset (Fin 6)) : ℝ :=
  (if B = {large p} then 1 / 2 else 0) + (if B = small p then 1 / 2 else 0)

private theorem large_mem : ∀ p, large p ∈ big := by decide

private theorem small_card : ∀ p, (small p).card = 2 := by decide

private theorem small_apart : ∀ p, Disjoint (small p) big := by decide

private theorem accepted_large : ∀ p, accepts p ∩ big = {large p} := by decide

private theorem clash : ∀ p q : Fin 4, p.val < 2 → 2 ≤ q.val →
    (small p ∩ small q).Nonempty := by decide

private theorem sum_weight (p : Fin 4) (f : Finset (Fin 6) → ℝ) :
    (∑ B, weight p B * f B) = (1 / 2 : ℝ) * f {large p} + (1 / 2 : ℝ) * f (small p) := by
  classical
  simp only [weight, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib]
  rw [Finset.sum_eq_single ({large p} : Finset (Fin 6)), Finset.sum_eq_single (small p)]
  all_goals simp_all

theorem feasible_one : Feasible accepts big (1 / 2) 1 weight := by
  classical
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p B
    unfold weight
    positivity
  · intro p B hw
    by_cases hb : B = {large p}
    · subst B
      have empty : ({large p} : Finset (Fin 6)) \ big = ∅ :=
        Finset.sdiff_eq_empty_iff_subset.mpr (Finset.singleton_subset_iff.mpr (large_mem p))
      refine ⟨Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _), ?_⟩
      simp [value, Finset.singleton_inter_of_mem (large_mem p), empty]
    · have hs : B = small p := by
        by_contra hs
        simp [weight, hb, hs] at hw
      subst B
      refine ⟨Finset.subset_insert _ _, ?_⟩
      simp [value, Finset.disjoint_iff_inter_eq_empty.mp (small_apart p),
        Finset.sdiff_eq_self_iff_disjoint.mpr (small_apart p), small_card]
  · intro p
    simpa only [mul_one] using (sum_weight p (fun _ => 1)).ge.trans' (by norm_num)
  · intro g
    have row (p : Fin 4) : (∑ B, if g ∈ B then weight p B else 0) =
        (if g = large p then (1 / 2 : ℝ) else 0) +
        (if g ∈ small p then (1 / 2 : ℝ) else 0) := by
      simp_rw [show ∀ B, (if g ∈ B then weight p B else 0) =
        weight p B * (if g ∈ B then 1 else 0) by
          intro B
          split <;> simp_all]
      rw [sum_weight]
      simp [mul_ite]
    simp_rw [row]
    fin_cases g <;> norm_num [Fin.sum_univ_succ, large, small]

theorem no_more_than_half {T : ℝ} (gt : (1 / 2 : ℝ) < T) :
    ¬ HasAllocation accepts big (1 / 2) T := by
  classical
  intro h
  obtain ⟨give, hg, distinct⟩ := h
  have oneMiss (p q : Fin 4) (hne : p ≠ q) (same : large p = large q) :
      large p ∉ give p ∨ large q ∉ give q := by
    by_contra! both
    exact Finset.disjoint_left.mp (distinct p q hne) both.1 (same.symm ▸ both.2)
  have A : ∃ p : Fin 4, p.val < 2 ∧ large p ∉ give p := by
    rcases oneMiss 0 1 (by decide) (by decide) with hp | hq
    · exact ⟨0, by decide, hp⟩
    · exact ⟨1, by decide, hq⟩
  have B : ∃ p : Fin 4, 2 ≤ p.val ∧ large p ∉ give p := by
    rcases oneMiss 2 3 (by decide) (by decide) with hp | hq
    · exact ⟨2, by decide, hp⟩
    · exact ⟨3, by decide, hq⟩
  have allSmall (p : Fin 4) (missing : large p ∉ give p) : give p = small p := by
    have sub : give p ⊆ small p := by
      intro g hIn
      rcases Finset.mem_insert.mp ((hg p).1 hIn) with same | small
      · exact (missing (same ▸ hIn)).elim
      · exact small
    have apart := Finset.disjoint_of_subset_left sub (small_apart p)
    have val := (hg p).2
    unfold value at val
    rw [Finset.disjoint_iff_inter_eq_empty.mp apart,
      Finset.sdiff_eq_self_iff_disjoint.mpr apart, Finset.card_empty, Nat.cast_zero, zero_add] at val
    have atLeast : (1 : ℝ) < (give p).card := by linarith only [val, gt]
    have count : 1 < (give p).card := by exact_mod_cast atLeast
    apply Finset.eq_of_subset_of_card_le sub
    rw [small_card]
    omega
  obtain ⟨p, hp, pSmall⟩ := A
  obtain ⟨q, hq, qSmall⟩ := B
  obtain ⟨g, hg⟩ := clash p q hp hq
  obtain ⟨gp, gq⟩ := Finset.mem_inter.mp hg
  have different : p ≠ q := fun eq => by subst q; omega
  exact Finset.disjoint_left.mp (distinct p q different)
    ((allSmall p pSmall).symm ▸ gp) ((allSmall q qSmall).symm ▸ gq)

theorem attains_half : HasAllocation accepts big (1 / 2) (1 / 2) :=
  two_value_half (by norm_num) (by norm_num) (by norm_num) feasible_one

theorem no_fractional_above_one {T : ℝ} (ht : 1 < T) :
    ¬ ∃ w, Feasible accepts big (1 / 2) T w := by
  rintro ⟨w, hw⟩
  exact no_more_than_half (show (1 / 2 : ℝ) < T / 2 by linarith)
    (two_value_half (by norm_num) (by norm_num) (by linarith) hw)

end TightTwoValue

/-- 因子二由任意可行目标的上界及一份严格紧例共同给出。 -/
theorem two_value_exact_gap :
    (∀ {P : Type u} {G : Type v} [Fintype P] [Fintype G] [DecidableEq G]
      {liked : P → Finset G} {big : Finset G} {ε T : ℝ}
      {w : P → Finset G → ℝ}, 0 < ε → ε ≤ 1 → 0 < T →
        Feasible liked big ε T w → HasAllocation liked big ε (T / 2)) ∧
    (∃ (liked : Fin 4 → Finset (Fin 6)) (big : Finset (Fin 6))
      (w : Fin 4 → Finset (Fin 6) → ℝ),
      Feasible liked big (1 / 2) 1 w ∧
        ∀ T : ℝ, (1 / 2 : ℝ) < T → ¬ HasAllocation liked big (1 / 2) T) :=
  ⟨fun {_ _} _ _ _ {_ _ _ _ _} => two_value_half,
    ⟨TightTwoValue.accepts, TightTwoValue.big, TightTwoValue.weight,
      TightTwoValue.feasible_one, fun _ => TightTwoValue.no_more_than_half⟩⟩

#print axioms two_value_half
#print axioms two_value_exact_gap

end SixthSanta
