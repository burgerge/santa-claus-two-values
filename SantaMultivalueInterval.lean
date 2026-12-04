
import SantaQuotaConfiguration

set_option autoImplicit false

namespace RestrictedSanta

variable {P G : Type*} [Fintype P] [Fintype G] [DecidableEq G]

/-- 物品具有共同的实数价值，领取资格仍按玩家区分。 -/
structure Feasible (liked : P → Finset G) (v : G → ℝ) (T : ℝ)
    (w : P → Finset G → ℝ) : Prop where
  nonneg : ∀ p B, 0 ≤ w p B
  allowed : ∀ p B, 0 < w p B → B ⊆ liked p ∧ T ≤ ∑ g ∈ B, v g
  demand : ∀ p, 1 ≤ ∑ B : Finset G, w p B
  supply : ∀ g, (∑ p, ∑ B : Finset G, if g ∈ B then w p B else 0) ≤ 1

def HasAllocation (liked : P → Finset G) (v : G → ℝ) (T : ℝ) : Prop :=
  ∃ give : P → Finset G,
    (∀ p, give p ⊆ liked p ∧ T ≤ ∑ g ∈ give p, v g) ∧
    ∀ p q, p ≠ q → Disjoint (give p) (give q)

/-- 低于半目标的物品位于指定区间时，任意可行目标都能保留一半。 -/
theorem half_of_small_interval {liked : P → Finset G} {v : G → ℝ} {T : ℝ}
    {w : P → Finset G → ℝ} (r : ℕ) (hr : 2 ≤ r) (hT : 0 < T)
    (interval : ∀ g, v g < T / 2 →
      T / (2 * (r : ℝ)) ≤ v g ∧ v g < T / (2 * (r : ℝ) - 2))
    (h : Feasible liked v T w) : HasAllocation liked v (T / 2) := by
  classical
  let big := (Finset.univ : Finset G).filter fun g => T / 2 ≤ v g
  let k := 2 * r - 1
  let e := 1 / (k : ℝ)
  have isBig (g : G) : g ∈ big ↔ T / 2 ≤ v g := by simp [big]
  have r₂ : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have denominator : 0 < 2 * (r : ℝ) - 2 := by linarith
  have upperPositive := div_pos hT denominator
  have kPos : 0 < (k : ℝ) := by
    exact_mod_cast (show 0 < k by dsimp [k]; omega)
  have enough (p : P) (B : Finset G) (positive : 0 < w p B)
      (apart : Disjoint B big) : k ≤ B.card := by
    have feasible := (h.allowed p B positive).2
    have nonempty : B.Nonempty := by
      by_contra! empty
      rw [empty, Finset.sum_empty] at feasible
      exact (not_le_of_gt hT) feasible
    have strict : (∑ g ∈ B, v g) < ∑ _g ∈ B, T / (2 * (r : ℝ) - 2) := by
      apply Finset.sum_lt_sum_of_nonempty nonempty
      intro g hg
      exact (interval g (lt_of_not_ge fun large =>
        Finset.disjoint_left.mp apart hg ((isBig g).mpr large))).2
    simp only [Finset.sum_const, nsmul_eq_mul] at strict
    by_contra! fewer
    have count : (B.card : ℝ) + 2 ≤ 2 * (r : ℝ) := by
      exact_mod_cast (show B.card + 2 ≤ 2 * r by dsimp [k] at fewer; omega)
    have upper := mul_le_mul_of_nonneg_right
      (show (B.card : ℝ) ≤ 2 * (r : ℝ) - 2 by linarith) upperPositive.le
    have eq : (2 * (r : ℝ) - 2) * (T / (2 * (r : ℝ) - 2)) = T := by
      rw [mul_comm, div_mul_cancel₀ _ denominator.ne']
    rw [eq] at upper
    linarith
  have proxy : SixthSanta.Feasible liked big e 1 w := by
    refine ⟨h.nonneg, ?_, h.demand, h.supply⟩
    intro p B positive
    refine ⟨(h.allowed p B positive).1, ?_⟩
    unfold SixthSanta.value
    by_cases apart : Disjoint B big
    · rw [Finset.disjoint_iff_inter_eq_empty.mp apart,
        Finset.sdiff_eq_self_iff_disjoint.mpr apart]
      simp only [Finset.card_empty, Nat.cast_zero, zero_add]
      have card : (k : ℝ) ≤ B.card := by exact_mod_cast enough p B positive apart
      calc
        1 = e * k := by dsimp [e]; field_simp [kPos.ne']
        _ ≤ e * B.card := mul_le_mul_of_nonneg_left card (div_nonneg zero_le_one kPos.le)
    · have nonempty : (B ∩ big).Nonempty := by
        by_contra! empty
        exact apart (Finset.disjoint_iff_inter_eq_empty.mpr empty)
      have first : (1 : ℝ) ≤ (B ∩ big).card := by
        exact_mod_cast Finset.card_pos.mpr nonempty
      exact first.trans (le_add_of_nonneg_right
        (mul_nonneg (div_nonneg zero_le_one kPos.le) (by positivity)))
  obtain ⟨give, rows, disjoint⟩ := SixthSanta.quota_from_configurations
    proxy r (by omega) enough
  refine ⟨give, ?_, disjoint⟩
  intro p
  rcases rows p with ⟨g, hg, eq⟩ | ⟨sub, count⟩
  · rw [eq, Finset.sum_singleton]
    exact ⟨Finset.singleton_subset_iff.mpr (Finset.mem_inter.mp hg).1,
      (isBig g).mp (Finset.mem_inter.mp hg).2⟩
  · refine ⟨sub.trans Finset.sdiff_subset, ?_⟩
    have bound : (∑ _g ∈ give p, T / (2 * (r : ℝ))) ≤ ∑ g ∈ give p, v g :=
      Finset.sum_le_sum fun g hg =>
        (interval g (lt_of_not_ge fun large =>
          (Finset.mem_sdiff.mp (sub hg)).2 ((isBig g).mpr large))).1
    simp only [Finset.sum_const, nsmul_eq_mul, count] at bound
    have eq : (r : ℝ) * (T / (2 * (r : ℝ))) = T / 2 := by
      have rpos : (0 : ℝ) < r := by linarith
      field_simp [rpos.ne']
    rwa [eq] at bound

#print axioms half_of_small_interval

end RestrictedSanta
