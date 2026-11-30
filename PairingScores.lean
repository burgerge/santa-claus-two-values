import SantaClausConfiguration
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

namespace TwoValueSanta

open scoped BigOperators

variable {I L : Type*} [DecidableEq I] [Fintype L]

/-- 截短到一件或零件时，计分系数为零。 -/
noncomputable def score (rows : L → Finset I) (w : L → ℝ) : ℝ :=
  ∑ i, ((rows i).card - 1 : ℕ) * w i

noncomputable def load (rows : L → Finset I) (w : L → ℝ) (g : I) : ℝ :=
  ∑ i, if g ∈ rows i then w i else 0

omit [DecidableEq I] [Fintype L] in
private theorem trimCoefficient [DecidableEq I] (row removed : Finset I) :
    (row.card - 1 : ℕ) ≤ ((row \ removed).card - 1 : ℕ) + (removed ∩ row).card := by
  have parts := Finset.card_sdiff_add_card_inter row removed
  rw [Finset.inter_comm] at parts
  omega

omit [Fintype L] in
private theorem cardAsLoad (row removed : Finset I) (weight : ℝ) :
    ((removed ∩ row).card : ℝ) * weight = ∑ g ∈ removed, if g ∈ row then weight else 0 := by
  rw [← Finset.sum_filter]
  simp only [Finset.sum_const, nsmul_eq_mul]
  congr 2

/-- 同时删去若干实物，损失至多为这些实物原负载之和。 -/
theorem scoreDeleteLoad (rows : L → Finset I) (w : L → ℝ) (nonnegative : ∀ i, 0 ≤ w i)
    (removed : Finset I) :
    score rows w ≤ score (fun i => rows i \ removed) w + ∑ g ∈ removed, load rows w g := by
  unfold score load
  rw [Finset.sum_comm (s := removed), ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  rw [← cardAsLoad]
  have castBound : (((rows i).card - 1 : ℕ) : ℝ) ≤
      (((rows i \ removed).card - 1 : ℕ) : ℝ) + ((removed ∩ rows i).card : ℝ) := by
    exact_mod_cast trimCoefficient (rows i) removed
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right castBound (nonnegative i)

/-- 单位容量时，评分的损失至多为删掉的实物数。 -/
theorem scoreDelete (rows : L → Finset I) (w : L → ℝ) (nonnegative : ∀ i, 0 ≤ w i)
    (capacity : ∀ g, load rows w g ≤ 1) (removed : Finset I) :
    score rows w ≤ score (fun i => rows i \ removed) w + (removed.card : ℝ) := by
  apply le_trans (scoreDeleteLoad rows w nonnegative removed)
  apply add_le_add_right
  calc
    ∑ g ∈ removed, load rows w g ≤ ∑ _ ∈ removed, (1 : ℝ) :=
      Finset.sum_le_sum fun g _ => capacity g
    _ = (removed.card : ℝ) := by simp

/-- 在幸存底集上单射改名，保持每项大小、总评分与逐件容量。 -/
theorem scoreOfInjectiveRename {J : Type*} [DecidableEq J]
    (rows : L → Finset I) (w : L → ℝ) (ground : Set I) (f : I → J)
    (included : ∀ i, (rows i : Set I) ⊆ ground) (injective : Set.InjOn f ground)
    (capacity : ∀ g, load rows w g ≤ 1) :
    score (fun i => (rows i).image f) w = score rows w ∧
      ∀ g, load (fun i => (rows i).image f) w g ≤ 1 := by
  constructor
  · unfold score
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.card_image_of_injOn (injective.mono (included i))]
  · intro g
    by_cases hasPreimage : ∃ x ∈ ground, f x = g
    · obtain ⟨x, hx, rfl⟩ := hasPreimage
      have eq (i : L) : f x ∈ (rows i).image f ↔ x ∈ rows i := by
        constructor
        · intro hp
          obtain ⟨y, hy, h⟩ := Finset.mem_image.mp hp
          exact (injective (included i hy) hx h) ▸ hy
        · exact Finset.mem_image_of_mem _
      simpa only [load, eq] using capacity x
    · have unavailable (i : L) : g ∉ (rows i).image f := by
        intro h
        obtain ⟨x, hx, eq⟩ := Finset.mem_image.mp h
        exact hasPreimage ⟨x, included i hx, eq⟩
      simp [load, unavailable]

/-- 对计分表先扣除实物，再作单射改名。 -/
theorem projectedCharge {J : Type*} [DecidableEq J]
    (rows : L → Finset I) (w : L → ℝ) (nonneg : ∀ i, 0 ≤ w i)
    (cap : ∀ g, load rows w g ≤ 1) (removed : Finset I) (f : I → J)
    (injective : Set.InjOn f {g | g ∉ removed}) :
    (∀ g, load (fun i => ((rows i \ removed).image f)) w g ≤ 1) ∧
      score rows w ≤ score (fun i => ((rows i \ removed).image f)) w + (removed.card : ℝ) := by
  let kept (i : L) := rows i \ removed
  have cKept (g : I) : load kept w g ≤ 1 := by
    apply le_trans _ (cap g)
    unfold load
    apply Finset.sum_le_sum
    intro i _
    by_cases inside : g ∈ kept i
    · have h := (Finset.mem_sdiff.mp inside).1
      simp [inside, h]
    · rw [ite_eq_right inside]
      split_ifs
      · exact nonneg _
      · exact le_rfl
  have loc (i : L) : (kept i : Set I) ⊆ {g | g ∉ removed} :=
    fun _ h => (Finset.mem_sdiff.mp h).2
  obtain ⟨same, capNew⟩ := scoreOfInjectiveRename kept w _ f loc injective cKept
  refine ⟨capNew, ?_⟩
  rw [same]
  exact scoreDelete rows w nonneg cap removed

/-- 少于两件的计分项可以从链接中完全清除，评分不会改变。 -/
theorem clearShortCharge (rows : L → Finset I) (w : L → ℝ) (nonneg : ∀ i, 0 ≤ w i)
    (target : L → Finset I) (fits : ∀ i, 2 ≤ (rows i).card → rows i ⊆ target i) :
    ∃ keep : L → Finset I, (∀ i, keep i ⊆ target i) ∧
      (∀ g, load keep w g ≤ load rows w g) ∧ score keep w = score rows w := by
  let keep (i : L) := if 2 ≤ (rows i).card then rows i else ∅
  refine ⟨keep, ?_, ?_, ?_⟩
  · intro i
    by_cases full : 2 ≤ (rows i).card
    · simpa [keep, full] using fits i full
    · simp [keep, full]
  · intro g
    unfold load
    apply Finset.sum_le_sum
    intro i _
    by_cases full : 2 ≤ (rows i).card
    · simp [keep, full]
    · simp only [keep, ite_eq_right full, Finset.notMem_empty, ite_false]
      split_ifs
      · exact nonneg i
      · exact le_rfl
  · unfold score
    apply Finset.sum_congr rfl
    intro i _
    by_cases full : 2 ≤ (rows i).card
    · simp [keep, full]
    · have noCharge : (rows i).card - 1 = 0 := by omega
      simp [keep, full, noCharge]

/-- 投影的准确接口。只要求仍有对子可取的计分项在链接内有真实归宿。 -/
theorem projectedChargeOfPairs {J : Type*} [DecidableEq J]
    (rows : L → Finset I) (w : L → ℝ) (nonneg : ∀ i, 0 ≤ w i)
    (cap : ∀ g, load rows w g ≤ 1) (removed : Finset I) (f : I → J)
    (injective : Set.InjOn f {g | g ∉ removed}) (target : L → Finset J)
    (fits : ∀ i, 2 ≤ ((rows i \ removed).image f).card →
      ((rows i \ removed).image f) ⊆ target i) :
    ∃ projected : L → Finset J, (∀ i, projected i ⊆ target i) ∧
      (∀ g, load projected w g ≤ 1) ∧
      score rows w ≤ score projected w + (removed.card : ℝ) := by
  let moved (i : L) := (rows i \ removed).image f
  obtain ⟨capMoved, scoreMoved⟩ := projectedCharge rows w nonneg cap removed f injective
  obtain ⟨keep, available, hcap, hscore⟩ := clearShortCharge moved w nonneg target fits
  exact ⟨keep, available, fun g => (hcap g).trans (capMoved g), hscore.symm ▸ scoreMoved⟩

section Certificate

variable {P G : Type*} [Fintype P] [Fintype G] [DecidableEq G]

/-- 只给指定颜色的配置计分，仍然保持原先的逐件容量。 -/
noncomputable def restrictedWeight (w : P → Finset G → ℝ) (colors : Finset P)
    [DecidableEq P] (pair : P × Finset G) : ℝ :=
  if pair.1 ∈ colors then w pair.1 pair.2 else 0

/-- 每个选中颜色对评分恰好贡献二分，无需把不同的同型配置合并。 -/
theorem certificateScore [DecidableEq P] {liked : P → Finset G} {big : Finset G} {w}
    (cert : TripleCertificate liked big w) (colors : Finset P) :
    score (fun i : P × Finset G => cert.triple i.1 i.2) (restrictedWeight w colors) =
      2 * (colors.card : ℝ) := by
  unfold score
  rw [Fintype.sum_prod_type]
  calc
    _ = ∑ p : P, if p ∈ colors then (2 : ℝ) else 0 := by
      apply Finset.sum_congr rfl
      intro p _
      by_cases inside : p ∈ colors
      · simp only [restrictedWeight, ite_eq_left inside]
        calc
          _ = ∑ B : Finset G, 2 * w p B := by
            apply Finset.sum_congr rfl
            intro B _
            by_cases positive : 0 < w p B
            · rw [cert.size p B positive]
              norm_num
            · rw [le_antisymm (le_of_not_gt positive) (cert.nonneg p B)]
              simp
          _ = 2 := by rw [← Finset.mul_sum, cert.demand, mul_one]
      · simp [restrictedWeight, inside]
    _ = 2 * (colors.card : ℝ) := by
      rw [← Finset.sum_filter]
      rw [Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_comm]

end Certificate

end TwoValueSanta

#print axioms TwoValueSanta.scoreDelete
#print axioms TwoValueSanta.certificateScore
#print axioms TwoValueSanta.scoreOfInjectiveRename
#print axioms TwoValueSanta.projectedCharge
#print axioms TwoValueSanta.projectedChargeOfPairs
