import SixthConfiguration

namespace SixthSanta

variable {P G : Type*} [Fintype P] [Fintype G] [DecidableEq G]

/-- 指定人群可领取的大物品。 -/
noncomputable def availableBig (liked : P → Finset G) (big : Finset G) (U : Finset P) :
    Finset G := by
  classical
  exact big.filter fun g => ∃ p ∈ U, g ∈ liked p

/-- 停止后恰好留下三件小物品的配置总质量。 -/
noncomputable def remainingMass {liked : P → Finset G} {big : Finset G} {w}
    (m : Menus liked big w) (U : Finset P) (W : Finset G) : ℝ :=
  ∑ p ∈ U, ∑ B : Finset G, if (m.items p B \ W).card = 3 then w p B else 0

/-- 把人群中的配置价格按物品重新求和，以每件物品容量一作上界。 -/
theorem pricedColumns {w : P → Finset G → ℝ}
    (items : P → Finset G → Finset G)
    (nonnegative : ∀ p B, 0 ≤ w p B)
    (supply : ∀ g, (∑ p, ∑ B : Finset G, if g ∈ items p B then w p B else 0) ≤ 1)
    (U : Finset P) (price : G → ℝ)
    (nonneg : ∀ g, 0 ≤ price g) :
    (∑ p ∈ U, ∑ B : Finset G, w p B * (∑ g ∈ items p B, price g)) ≤ ∑ g, price g := by
  classical
  have distribute (p : P) (B : Finset G) :
      w p B * (∑ g ∈ items p B, price g) =
        ∑ g, (if g ∈ items p B then w p B else 0) * price g := by
    rw [Finset.mul_sum]
    simp_rw [ite_mul, zero_mul]
    rw [← Finset.sum_filter]
    simp
  simp_rw [distribute]
  have swapInner (p : P) :
      (∑ B : Finset G, ∑ g, (if g ∈ items p B then w p B else 0) * price g) =
      ∑ g, ∑ B : Finset G, (if g ∈ items p B then w p B else 0) * price g :=
    Finset.sum_comm
  simp_rw [swapInner]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul]
  apply Finset.sum_le_sum
  intro g _
  conv_rhs => rw [← one_mul (price g)]
  apply mul_le_mul_of_nonneg_right _ (nonneg g)
  apply le_trans _ (supply g)
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ U)
  intro p _ _
  apply Finset.sum_nonneg
  intro B _
  split <;> simp [nonnegative]

/-- 六件配置停止后至少撞上三件。若只撞到三件，用残余三元组质量补足一单位。 -/
theorem terminalCharge {liked : P → Finset G} {big : Finset G} {w}
    (m : Menus liked big w) (U : Finset P) (W : Finset G)
    (stop : ∀ p ∈ U, ∀ B, 0 < w p B → Disjoint (m.items p B) big →
      (m.items p B \ W).card ≤ 3) :
    (4 : ℝ) * U.card ≤ 4 * (availableBig liked big U).card + W.card + remainingMass m U W := by
  classical
  let bigHere := availableBig liked big U
  let cost (g : G) : ℝ := (if g ∈ bigHere then 4 else 0) + (if g ∈ W then 1 else 0)
  let extra (p : P) (B : Finset G) : ℝ := if (m.items p B \ W).card = 3 then 1 else 0
  have costSum (S : Finset G) :
      (∑ g ∈ S, cost g) = 4 * (S ∩ bigHere).card + (S ∩ W).card := by
    unfold cost
    rw [Finset.sum_add_distrib]
    rw [← Finset.sum_filter, ← Finset.sum_filter]
    simp [Finset.filter_mem_eq_inter, mul_comm]
  have priceConf (p : P) (hp : p ∈ U) (B : Finset G) (positive : 0 < w p B) :
      (4 : ℝ) ≤ (∑ g ∈ m.items p B, cost g) + extra p B := by
    rw [costSum]
    rcases m.legal p B positive with ⟨g, h, eq⟩ | ⟨sub, card⟩
    · have found : g ∈ bigHere := by
        apply Finset.mem_filter.mpr
        exact ⟨(Finset.mem_inter.mp h).2, p, hp, (Finset.mem_inter.mp h).1⟩
      rw [eq, Finset.inter_eq_left.mpr (Finset.singleton_subset_iff.mpr found)]
      have nonneg : 0 ≤ extra p B := by simp [extra, apply_ite (LE.le (0 : ℝ))]
      have countNonneg : (0 : ℝ) ≤ (({g} : Finset G) ∩ W).card := by positivity
      simp only [Finset.card_singleton, Nat.cast_one, mul_one]
      linarith
    · have disj : Disjoint (m.items p B) big :=
        Finset.disjoint_left.mpr fun _ hg => (Finset.mem_sdiff.mp (sub hg)).2
      have bounded := stop p hp B positive disj
      have partition := Finset.card_sdiff_add_card_inter (m.items p B) W
      rw [card] at partition
      by_cases equal : (m.items p B \ W).card = 3
      · have h3 : (3 : ℝ) ≤ ((m.items p B) ∩ W).card := by exact_mod_cast (show _ from (by omega : 3 ≤ _))
        have nonneg : (0 : ℝ) ≤ 4 * ((m.items p B) ∩ bigHere).card := by positivity
        rw [show extra p B = 1 by simp [extra, equal]]
        linarith
      · have h4 : (4 : ℝ) ≤ ((m.items p B) ∩ W).card := by exact_mod_cast (show _ from (by omega : 4 ≤ _))
        have nonneg : (0 : ℝ) ≤ 4 * ((m.items p B) ∩ bigHere).card := by positivity
        rw [show extra p B = 0 by simp [extra, equal]]
        linarith
  have rows : (4 : ℝ) * U.card ≤ ∑ p ∈ U, ∑ B : Finset G,
      w p B * ((∑ g ∈ m.items p B, cost g) + extra p B) := by
    calc
      (4 : ℝ) * U.card = ∑ _p ∈ U, (4 : ℝ) := by simp [mul_comm]
      _ ≤ _ := Finset.sum_le_sum fun p hp => by
        calc
          (4 : ℝ) = (1 : ℝ) * 4 := by norm_num
          _ ≤ (∑ B, w p B) * 4 := mul_le_mul_of_nonneg_right (m.demand p) (by norm_num)
          _ ≤ _ := by
            rw [Finset.sum_mul]
            apply Finset.sum_le_sum
            intro B _
            by_cases positive : 0 < w p B
            · exact mul_le_mul_of_nonneg_left (priceConf p hp B positive) (le_of_lt positive)
            · have zero : w p B = 0 := le_antisymm (le_of_not_gt positive) (m.nonneg p B)
              simp [zero]
  have sumCost := costSum Finset.univ
  simp only [Finset.univ_inter] at sumCost
  have columns := pricedColumns m.items m.nonneg m.supply U cost (fun g => by
    unfold cost
    split <;> split <;> norm_num)
  have mass :
      (∑ p ∈ U, ∑ B : Finset G, w p B * extra p B) = remainingMass m U W := by
    unfold extra remainingMass
    simp_rw [mul_ite, mul_one, mul_zero]
  simp_rw [mul_add, Finset.sum_add_distrib, mass] at rows
  rw [sumCost] at columns
  change _ ≤ 4 * bigHere.card + W.card + remainingMass m U W
  linarith

/-- 把留下三个物品的各份配置按领取者和剩余物品组聚合。 -/
noncomputable def remainingWeight {liked : P → Finset G} {big : Finset G} {w}
    (m : Menus liked big w) (U : Finset P) (W : Finset G) (p : P) (S : Finset G) :
    ℝ := by
  classical
  exact if p ∈ U ∧ S.card = 3 then
    ∑ B : Finset G, if m.items p B \ W = S then w p B else 0
  else 0

theorem remainingWeight_nonneg {liked : P → Finset G} {big : Finset G} {w}
    (m : Menus liked big w) (U : Finset P) (W : Finset G) (p : P) (S : Finset G) :
    0 ≤ remainingWeight m U W p S := by
  unfold remainingWeight
  split
  · exact Finset.sum_nonneg fun B _ => by split <;> simp [m.nonneg]
  · simp

/-- 正质量的末态标签确实是合法三元组，且与累计覆盖不交。 -/
theorem remainingWeight_legal {liked : P → Finset G} {big : Finset G} {w}
    (m : Menus liked big w) (U : Finset P) (W : Finset G) {p : P} {S : Finset G}
    (positive : 0 < remainingWeight m U W p S) :
    p ∈ U ∧ S.card = 3 ∧ S ⊆ liked p \ big ∧ Disjoint S W := by
  classical
  unfold remainingWeight at positive
  split at positive
  next valid =>
    have someConfig : ∃ B : Finset G, 0 < (if m.items p B \ W = S then w p B else 0) := by
      by_contra! none
      exact (not_lt_of_ge (Finset.sum_nonpos fun B _ => none B)) positive
    obtain ⟨B, hit⟩ := someConfig
    split at hit
    next eq =>
      rcases m.legal p B hit with ⟨g, _, singleton⟩ | ⟨small, _⟩
      · have bound := Finset.card_le_card (Finset.sdiff_subset (s := m.items p B) (t := W))
        rw [eq, singleton, Finset.card_singleton, valid.2] at bound
        omega
      · refine ⟨valid.1, valid.2, ?_, ?_⟩
        · rw [← eq]
          exact Finset.sdiff_subset.trans small
        · rw [← eq]
          exact Finset.sdiff_disjoint
    next => exact (lt_irrefl 0 hit).elim
  next => exact (lt_irrefl 0 positive).elim

private theorem remainingWeight_aggr [DecidableEq P] {liked : P → Finset G} {big : Finset G} {w}
    (m : Menus liked big w) (U : Finset P) (W : Finset G) (p : P)
    (score : Finset G → ℝ) :
    (∑ S, remainingWeight m U W p S * score S) =
      ∑ B : Finset G, if p ∈ U ∧ (m.items p B \ W).card = 3 then
        w p B * score (m.items p B \ W) else 0 := by
  classical
  have distribution (S : Finset G) :
      remainingWeight m U W p S * score S =
        ∑ B : Finset G, if p ∈ U ∧ S.card = 3 ∧ m.items p B \ W = S then
          w p B * score S else 0 := by
    unfold remainingWeight
    by_cases valid : p ∈ U ∧ S.card = 3
    · simp [valid.1, valid.2, Finset.sum_mul, ite_mul]
    · have fail : ∀ B, ¬(p ∈ U ∧ S.card = 3 ∧ m.items p B \ W = S) :=
        fun _ h => valid ⟨h.1, h.2.1⟩
      simp [valid, fail]
  simp_rw [distribution]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro B _
  by_cases member : p ∈ U
  · simp only [member, true_and]
    rw [Finset.sum_eq_single (m.items p B \ W)]
    · simp
    · intro S _ different
      simp [Ne.symm different]
    · simp
  · simp [member]

theorem remainingWeight_total {liked : P → Finset G} {big : Finset G} {w}
    (m : Menus liked big w) (U : Finset P) (W : Finset G) :
    (∑ p, ∑ S, remainingWeight m U W p S) = remainingMass m U W := by
  classical
  unfold remainingMass
  have filter :
      (∑ p ∈ U, ∑ B : Finset G, if (m.items p B \ W).card = 3 then w p B else 0) =
      ∑ p, if p ∈ U then ∑ B : Finset G,
        if (m.items p B \ W).card = 3 then w p B else 0 else 0 := by
    rw [← Finset.sum_filter]
    simp
  rw [filter]
  apply Finset.sum_congr rfl
  intro p _
  have aggreg := remainingWeight_aggr m U W p (fun _ => 1)
  simp only [mul_one] at aggreg
  by_cases member : p ∈ U <;> simpa [member] using aggreg

theorem remainingWeight_capacity {liked : P → Finset G} {big : Finset G} {w}
    (m : Menus liked big w) (U : Finset P) (W : Finset G) (g : G) :
    (∑ p, ∑ S, if g ∈ S then remainingWeight m U W p S else 0) ≤ 1 := by
  classical
  apply le_trans _ (m.supply g)
  apply Finset.sum_le_sum
  intro p _
  have aggregated := remainingWeight_aggr m U W p (fun S => if g ∈ S then 1 else 0)
  simp only [mul_ite, mul_zero, mul_one] at aggregated
  rw [aggregated]
  apply Finset.sum_le_sum
  intro B _
  by_cases mem : g ∈ m.items p B
  · simpa [mem] using
      (show (if p ∈ U ∧ (m.items p B \ W).card = 3 then
        if g ∈ m.items p B \ W then w p B else 0 else 0) ≤ w p B by
        split <;> (try split) <;> simp [m.nonneg])
  · have removed : g ∉ m.items p B \ W := fun hg => mem (Finset.mem_sdiff.mp hg).1
    simp [mem, removed]

/-- 将爆破数和末态同调下界合成彩色 Hall 所需的计数。 -/
theorem chargeToHall (U large cover explosions eta : ℕ) (mass : ℝ)
    (terminal : (4 : ℝ) * U ≤ 4 * large + cover + mass)
    (cheap : cover ≤ 4 * explosions) (remaining : mass ≤ 3 * eta) :
    U ≤ large + explosions + eta := by
  have smallCover : (cover : ℝ) ≤ 4 * (explosions : ℝ) := by exact_mod_cast cheap
  have etaNonneg : (0 : ℝ) ≤ eta := by positivity
  have h : (U : ℝ) ≤ (large : ℝ) + explosions + eta := by linarith
  exact_mod_cast h

end SixthSanta
