import PairingScores

namespace TwoValueSanta

open scoped BigOperators

variable {I L : Type*} [DecidableEq I] [Fintype I] [Fintype L]

noncomputable def degree (rows : L → Finset I) (g : I) : ℕ :=
  (Finset.univ.filter fun i => g ∈ rows i).card

private theorem row_card_via_sum (s : Finset I) :
    s.card = ∑ g : I, if g ∈ s then (1 : ℕ) else 0 := by
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  simp

omit [Fintype I] in
private theorem degree_via_sum (rows : L → Finset I) (g : I) :
    degree rows g = ∑ i : L, if g ∈ rows i then (1 : ℕ) else 0 := by
  rw [← Finset.sum_filter]
  simp [degree]

/-- 从选项和实物两侧数关联，所有有限维数假设均保留。 -/
theorem sum_degrees (rows : L → Finset I) :
    (∑ g, degree rows g) = ∑ i, (rows i).card := by
  simp_rw [degree_via_sum, row_card_via_sum]
  exact Finset.sum_comm

private theorem constant_eq_of_tight_total {X : Type*} [Fintype X] (u : X → ℕ) (k : ℕ)
    (bound : ∀ x, u x ≤ k) (total : (∑ x, u x) = k * Fintype.card X) :
    ∀ x, u x = k := by
  intro x
  by_contra unequal
  have strictHere : u x < k := lt_of_le_of_ne (bound x) unequal
  have strict : (∑ z : X, u z) < ∑ _ : X, k :=
    Finset.sum_lt_sum (fun z _ => bound z) ⟨x, Finset.mem_univ _, strictHere⟩
  rw [total] at strict
  simp [mul_comm] at strict

/-- 如果每件使用物品的度至少三，两个方向的总关联界迫使两侧均为三正则。 -/
theorem regular_of_all_high (rows : L → Finset I)
    (sparse : Fintype.card L ≤ Fintype.card I)
    (short : ∀ i, (rows i).card ≤ 3) (high : ∀ g, 3 ≤ degree rows g) :
    Fintype.card L = Fintype.card I ∧
      (∀ i, (rows i).card = 3) ∧ (∀ g, degree rows g = 3) := by
  have lower : 3 * Fintype.card I ≤ ∑ g, degree rows g := by
    simpa [mul_comm] using (Finset.sum_le_sum (s := (Finset.univ : Finset I)) (fun g _ => high g))
  have upper : (∑ i, (rows i).card) ≤ 3 * Fintype.card L := by
    simpa [mul_comm] using (Finset.sum_le_sum (s := (Finset.univ : Finset L)) (fun i _ => short i))
  have relation := sum_degrees rows
  have size : Fintype.card L = Fintype.card I := by omega
  have rowsTotal : (∑ i, (rows i).card) = 3 * Fintype.card L := by omega
  have colsTotal : (∑ g, degree rows g) = 3 * Fintype.card I := by omega
  refine ⟨size, constant_eq_of_tight_total (fun i => (rows i).card) 3 short rowsTotal, ?_⟩
  intro g
  by_contra unequal
  have strictHere : 3 < degree rows g := lt_of_le_of_ne (high g) (Ne.symm unequal)
  have strict : (∑ _ : I, (3 : ℕ)) < ∑ x : I, degree rows x :=
    Finset.sum_lt_sum (fun x _ => high x) ⟨g, Finset.mem_univ _, strictHere⟩
  rw [colsTotal] at strict
  simp [mul_comm] at strict

omit [Fintype I] in
/-- 统一赋权三分之一后，三正则物品恰好满载。 -/
theorem regular_load (rows : L → Finset I) (regular : ∀ g, degree rows g = 3) (g : I) :
    load rows (fun _ => (1 : ℝ) / 3) g = 1 := by
  unfold load
  rw [← Finset.sum_filter]
  have count := regular g
  unfold degree at count
  simp [Finset.sum_const, nsmul_eq_mul, count]

private theorem loadTotal (rows : L → Finset I) (w : L → ℝ) :
    (∑ g, load rows w g) = ∑ i, ((rows i).card : ℝ) * w i := by
  unfold load
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  simp [nsmul_eq_mul]

/-- 在三正则支撑上，统一三分之一达到所有这些列可取得的最优评分。 -/
theorem regular_optimal (rows : L → Finset I) (equal : Fintype.card L = Fintype.card I)
    (three : ∀ i, (rows i).card = 3) (w : L → ℝ) (cap : ∀ g, load rows w g ≤ 1) :
    score rows w ≤ score rows (fun _ => (1 : ℝ) / 3) := by
  have loads : (∑ g, load rows w g) ≤ (Fintype.card I : ℝ) := by
    have h := Finset.sum_le_sum (s := (Finset.univ : Finset I)) (fun i _ => cap i)
    simpa using h
  rw [loadTotal] at loads
  have mass : 3 * ∑ i, w i ≤ Fintype.card I := by
    simpa only [Finset.mul_sum, three, Nat.cast_ofNat] using loads
  have sc (x : L → ℝ) : score rows x = 2 * ∑ i, x i := by
    unfold score
    rw [Finset.mul_sum]
    simp [three]
  have uniform : (∑ _ : L, (1 : ℝ) / 3) = (Fintype.card L : ℝ) / 3 := by
    simp [nsmul_eq_mul, div_eq_mul_inv]
  rw [sc, sc, uniform, equal]
  linarith

omit [Fintype I] in
/-- 削掉一条三元项关联后，一处正则评分降低三分之一，其余项的评分保留。 -/
theorem regular_trim_score [DecidableEq L] (rows : L → Finset I)
    (regular : ∀ i, (rows i).card = 3) (i : L) (g : I) (hg : g ∈ rows i) :
    score (fun k => if k = i then (rows k).erase g else rows k)
        (fun _ => (1 : ℝ) / 3) = score rows (fun _ => (1 : ℝ) / 3) - 1 / 3 := by
  unfold score
  rw [← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ i),
    ← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ i)]
  have same : (∑ k ∈ Finset.univ.erase i,
      (((if k = i then (rows k).erase g else rows k).card - 1 : ℕ) : ℝ) * (1 / 3)) =
      ∑ k ∈ Finset.univ.erase i, (((rows k).card - 1 : ℕ) : ℝ) * (1 / 3) := by
    apply Finset.sum_congr rfl
    intro k hk
    simp [(Finset.mem_erase.mp hk).1]
  rw [same]
  simp [Finset.card_erase_of_mem hg, regular]
  ring

end TwoValueSanta

#print axioms TwoValueSanta.regular_of_all_high
#print axioms TwoValueSanta.regular_load
#print axioms TwoValueSanta.regular_trim_score
#print axioms TwoValueSanta.regular_optimal
