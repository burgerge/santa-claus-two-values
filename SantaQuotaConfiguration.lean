
import SantaQuotaSymbols
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.Archimedean.Real.Basic

set_option autoImplicit false

namespace SixthSanta

variable {P G : Type*} [Fintype P] [Fintype G] [DecidableEq G]

set_option maxHeartbeats 1200000 in
/-- 原配置 LP 中，对纯小件配置的件数条件足以给出实际配额。 -/
theorem quota_from_configurations {liked : P → Finset G} {big : Finset G}
    {ε T : ℝ} {w : P → Finset G → ℝ} (h : Feasible liked big ε T w)
    (r : ℕ) (hr : 1 ≤ r)
    (enough : ∀ p B, 0 < w p B → Disjoint B big → 2 * r - 1 ≤ B.card) :
    ExactQuota liked big r := by
  classical
  let k := 2 * r - 1
  let H := QuotaSymbol G k
  let _ : LinearOrder P := LinearOrder.lift' (Fintype.equivFin P) (Fintype.equivFin P).injective
  let _ : LinearOrder H := LinearOrder.lift' (Fintype.equivFin H) (Fintype.equivFin H).injective
  let decode (g : H) : G := g.elim id Prod.fst
  have encoded (p : P) (B : Finset G) : ∃ L : Finset H, 0 < w p B →
      L.card = k ∧ (∀ x ∈ L, decode x ∈ B) ∧
      ((∃ g ∈ liked p ∩ big, L = largeSymbols g) ∨
        (∃ D ⊆ liked p \ big, L = smallSymbols D)) := by
    by_cases hw : 0 < w p B
    · by_cases overlap : (B ∩ big).Nonempty
      · obtain ⟨g, hg⟩ := overlap
        obtain ⟨hgB, hgBig⟩ := Finset.mem_inter.mp hg
        refine ⟨largeSymbols g, fun _ => ⟨largeSymbols_card g, ?_, Or.inl ?_⟩⟩
        · intro x hx
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
          exact hgB
        · exact ⟨g, Finset.mem_inter.mpr ⟨(h.allowed p B hw).1 hgB, hgBig⟩, rfl⟩
      · have apart : Disjoint B big :=
          Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp overlap)
        obtain ⟨D, sub, count⟩ := Finset.exists_subset_card_eq (enough p B hw apart)
        refine ⟨smallSymbols D, fun _ => ⟨(smallSymbols_card D).trans count, ?_, Or.inr ?_⟩⟩
        · intro x hx
          obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hx
          exact sub hg
        · exact ⟨D, fun g hg => Finset.mem_sdiff.mpr
            ⟨(h.allowed p B hw).1 (sub hg), fun hb => Finset.disjoint_left.mp apart (sub hg) hb⟩,
            rfl⟩
    · exact ⟨∅, fun pos => (hw pos).elim⟩
  choose menu spec using encoded
  let row (p : P) := ∑ B : Finset G, w p B
  have rowPositive (p : P) : 0 < row p := lt_of_lt_of_le zero_lt_one (h.demand p)
  let normalized (p : P) (B : Finset G) := w p B / row p
  have scaled (p : P) (B : Finset G) : normalized p B ≤ w p B :=
    (div_le_iff₀ (rowPositive p)).mpr
      (by simpa using mul_le_mul_of_nonneg_left (h.demand p) (h.nonneg p B))
  have normalized_row (p : P) : (∑ B, normalized p B) = 1 := by
    rw [show (∑ B, normalized p B) = (∑ B, w p B) / row p from (Finset.sum_div _ _ _).symm]
    exact div_self (rowPositive p).ne'
  let V := {v : Vertex P G // 0 < w (person v) (bundle v)}
  let color (v : V) : P := person v.val
  let item (v : V) : Finset H := menu (person v.val) (bundle v.val)
  let weight (v : V) : ℝ := normalized (person v.val) (bundle v.val)
  have mono : Monotone color := fun _ _ h' => Prod.Lex.monotone_fst _ _ h'
  have zero (v : Vertex P G) (hv : ¬ 0 < w (person v) (bundle v)) :
      normalized (person v) (bundle v) = 0 := by
    simp [normalized, le_antisymm (le_of_not_gt hv) (h.nonneg _ _)]
  have fullSum (test : Vertex P G → Prop) [DecidablePred test] :
      (∑ v : V, if test v.val then weight v else 0) =
        ∑ v : Vertex P G, if test v then normalized (person v) (bundle v) else 0 := by
    let pred (v : Vertex P G) := 0 < w (person v) (bundle v)
    let f (v : Vertex P G) : ℝ := if test v then normalized (person v) (bundle v) else 0
    calc
      _ = ∑ v ∈ Finset.univ.filter pred, f v := by
        exact (Finset.sum_subtype _ (fun v => by simp [pred]) f).symm
      _ = _ := by
        apply Finset.sum_subset (Finset.filter_subset _ _)
        intro v _ hv
        have hzero := zero v (by simpa [pred] using hv)
        simp [f, hzero]
  have rows (p : P) : (∑ v : V, if color v = p then weight v else 0) = 1 := by
    rw [show _ = _ from fullSum (fun v => person v = p)]
    rw [← Fintype.sum_equiv (vertices P G)
      (fun t => if t.1 = p then normalized t.1 t.2 else 0)
      (fun v => if person v = p then normalized (person v) (bundle v) else 0) (fun _ => rfl),
      Fintype.sum_prod_type]
    simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, normalized_row]
    simp
  have capacity (g : H) : (∑ v : V, if g ∈ item v then weight v else 0) ≤ 1 := by
    rw [show _ = _ from fullSum (fun v => g ∈ menu (person v) (bundle v))]
    rw [← Fintype.sum_equiv (vertices P G)
      (fun t => if g ∈ menu t.1 t.2 then normalized t.1 t.2 else 0)
      (fun v => if g ∈ menu (person v) (bundle v) then normalized (person v) (bundle v) else 0)
      (fun _ => rfl), Fintype.sum_prod_type]
    refine (Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun B _ => ?_).trans (h.supply (decode g))
    by_cases hit : g ∈ menu p B
    · by_cases pos : 0 < w p B
      · rw [ite_eq_left hit, ite_eq_left ((spec p B pos).2.1 g hit)]
        exact scaled p B
      · have hw : w p B = 0 := le_antisymm (le_of_not_gt pos) (h.nonneg p B)
        simp [normalized, hw]
    · simp [hit, apply_ite (LE.le (0 : ℝ)), h.nonneg]
  have orderedCapacity (g : H) :
      (∑ v : V, @ite ℝ (g ∈ item v)
        (@Finset.decidableMem H (fun a b => LinearOrder.toDecidableEq a b) g (item v))
        (weight v) 0) ≤ 1 := by
    calc
      _ = ∑ v : V, if g ∈ item v then weight v else 0 := by
        apply Finset.sum_congr rfl
        intro v _
        by_cases present : g ∈ item v <;> simp [present]
      _ ≤ 1 := capacity g
  obtain ⟨receive, chosen, distinct⟩ := QuotaHall.distribute_color_quotas r hr
    item color mono weight (fun v => div_pos v.property (rowPositive _))
    (fun v => (spec _ _ v.property).1) rows orderedCapacity
  refine restore_symbols (by omega) (show k < 2 * r by dsimp [k]; omega)
    receive distinct (fun p => (chosen p).1) ?_
  intro p
  obtain ⟨v, hp, sub⟩ := (chosen p).2
  change person v.val = p at hp
  rcases (spec _ _ v.property).2.2 with ⟨g, hg, eq⟩ | ⟨D, hs, eq⟩
  · exact Or.inl ⟨g, hp ▸ hg, eq ▸ sub⟩
  · exact Or.inr ⟨D, hp ▸ hs, eq ▸ sub⟩

/-- 小件价值为五分之一时，原配置 LP 推出全员一大件或三小件。 -/
theorem five_take_three {liked : P → Finset G} {big : Finset G} {w : P → Finset G → ℝ}
    (h : Feasible liked big (1 / 5) 1 w) : ExactQuota liked big 3 := by
  apply quota_from_configurations h 3 (by decide)
  intro p B hw disjoint
  have hvalue := (h.allowed p B hw).2
  unfold value at hvalue
  rw [Finset.disjoint_iff_inter_eq_empty.mp disjoint,
    Finset.sdiff_eq_self_iff_disjoint.mpr disjoint] at hvalue
  simp only [Finset.card_empty, Nat.cast_zero, zero_add] at hvalue
  have five : (5 : ℝ) ≤ B.card := by linarith
  exact_mod_cast five

/-- 小目标用向上取整的小物品配额，再兑现每件大物品的专属符号。 -/
theorem half_at_most_two {liked : P → Finset G} {big : Finset G} {ε T : ℝ}
    {w : P → Finset G → ℝ} (εpos : 0 < ε) (pos : 0 < T) (smallTarget : T ≤ 2)
    (h : Feasible liked big ε T w) : HasAllocation liked big ε (T / 2) := by
  let r := ⌈T / (2 * ε)⌉₊
  have halfPositive : 0 < T / (2 * ε) := div_pos pos (by positivity)
  have enoughR := Nat.le_ceil (T / (2 * ε))
  change T / (2 * ε) ≤ (r : ℝ) at enoughR
  have rPositive : 1 ≤ r := by
    by_contra! hs
    have zero : r = 0 := by omega
    rw [zero, Nat.cast_zero] at enoughR
    exact (not_lt_of_ge enoughR) halfPositive
  have quota := quota_from_configurations h r rPositive ?_
  · exact quota.value_at_least (by linarith)
      (by have t := (div_le_iff₀ (show 0 < 2 * ε by positivity)).mp enoughR; linarith)
  · intro p B hw apart
    have allowed := (h.allowed p B hw).2
    unfold value at allowed
    rw [Finset.disjoint_iff_inter_eq_empty.mp apart, Finset.sdiff_eq_self_iff_disjoint.mpr apart] at allowed
    simp only [Finset.card_empty, Nat.cast_zero, zero_add] at allowed
    by_contra! tooFew
    have low : B.card ≤ 2 * r - 2 := by omega
    have lower := Nat.ceil_lt_add_one halfPositive.le
    change (r : ℝ) < T / (2 * ε) + 1 at lower
    have lt := (lt_div_iff₀ (show 0 < 2 * ε by positivity)).mp
      (show (r : ℝ) - 1 < T / (2 * ε) by linarith)
    have smallCard : (B.card : ℝ) ≤ 2 * (r : ℝ) - 2 := by
      have bc : (↑(B.card + 2) : ℝ) ≤ ↑(2 * r) := by
        exact_mod_cast (show B.card + 2 ≤ 2 * r by omega)
      push_cast at bc
      linarith
    have bound := mul_le_mul_of_nonneg_left smallCard εpos.le
    nlinarith only [allowed, lt, bound]

#print axioms five_take_three
#print axioms half_at_most_two

end SixthSanta
