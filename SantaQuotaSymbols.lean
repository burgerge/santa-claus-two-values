
import QuotaHallColor
import SixthThin

set_option autoImplicit false

namespace SixthSanta

variable {P G : Type*} [Fintype P] [Fintype G] [DecidableEq G]

/-- 领取一件合资格大物品，或从合资格的小物品中领取指定件数。 -/
def ExactQuota (liked : P → Finset G) (big : Finset G) (r : ℕ) : Prop :=
  ∃ give : P → Finset G,
    (∀ p, (∃ g ∈ liked p ∩ big, give p = {g}) ∨
      (give p ⊆ liked p \ big ∧ (give p).card = r)) ∧
    ∀ p q, p ≠ q → Disjoint (give p) (give q)

abbrev QuotaSymbol (G : Type*) (k : ℕ) := G ⊕ (G × Fin k)

def largeSymbols {k : ℕ} (g : G) : Finset (QuotaSymbol G k) :=
  (Finset.univ : Finset (Fin k)).image fun a => Sum.inr (g, a)

def smallSymbols {k : ℕ} (B : Finset G) : Finset (QuotaSymbol G k) :=
  B.image Sum.inl

omit [Fintype G] in
@[simp] theorem largeSymbols_card {k : ℕ} (g : G) : (largeSymbols (k := k) g).card = k := by
  unfold largeSymbols
  rw [Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj (Sum.inr.inj h)).2)]
  simp

omit [Fintype G] in
@[simp] theorem smallSymbols_card {k : ℕ} (B : Finset G) :
    (smallSymbols (k := k) B).card = B.card := by
  exact Finset.card_image_of_injective _ Sum.inl_injective

omit [Fintype P] [Fintype G] in
/-- 少于两份配额的大物品符号只能兑现给一位玩家。 -/
theorem restore_symbols {liked : P → Finset G} {big : Finset G} {r k : ℕ}
    (rpos : 0 < r) (shared : k < 2 * r)
    (receive : P → Finset (QuotaSymbol G k))
    (disjoint : ∀ p q, p ≠ q → Disjoint (receive p) (receive q))
    (size : ∀ p, (receive p).card = r)
    (allowed : ∀ p,
      (∃ g ∈ liked p ∩ big, receive p ⊆ largeSymbols g) ∨
      (∃ B ⊆ liked p \ big, receive p ⊆ smallSymbols B)) :
    ExactQuota liked big r := by
  classical
  let original : QuotaSymbol G k → G := fun a => a.elim id Prod.fst
  let give (p : P) := (receive p).image original
  have largeGive (p : P) (g : G) (included : receive p ⊆ largeSymbols g) :
      give p = {g} := by
    have sub : give p ⊆ {g} := by
      intro x hx
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (included hz)
      exact Finset.mem_singleton_self g
    have has : (receive p).Nonempty := Finset.card_pos.mp (by rw [size]; exact rpos)
    obtain ⟨z, hz⟩ := has
    have nonempty : (give p).Nonempty := ⟨original z, Finset.mem_image_of_mem _ hz⟩
    exact Finset.eq_of_subset_of_card_le sub (by
      rw [Finset.card_singleton]
      exact Finset.card_pos.mpr nonempty)
  have smallGive (p : P) (B : Finset G) (included : receive p ⊆ smallSymbols B) :
      give p ⊆ B ∧ (give p).card = r ∧ ∀ g ∈ give p, Sum.inl g ∈ receive p := by
    have mem (g : G) (hg : g ∈ give p) : g ∈ B ∧ Sum.inl g ∈ receive p := by
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hg
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (included hz)
      exact ⟨hx, hz⟩
    refine ⟨fun g hg => (mem g hg).1, ?_, fun g hg => (mem g hg).2⟩
    unfold give
    rw [Finset.card_image_of_injOn, size]
    intro x hx y hy eq
    obtain ⟨g, _, rfl⟩ := Finset.mem_image.mp (included hx)
    obtain ⟨h, _, rfl⟩ := Finset.mem_image.mp (included hy)
    exact congrArg Sum.inl eq
  refine ⟨give, ?_, ?_⟩
  · intro p
    rcases allowed p with ⟨g, hg, sub⟩ | ⟨B, hB, sub⟩
    · exact Or.inl ⟨g, hg, largeGive p g sub⟩
    · exact Or.inr ⟨(smallGive p B sub).1.trans hB, (smallGive p B sub).2.1⟩
  · intro p q different
    apply Finset.disjoint_left.mpr
    intro g hp hq
    rcases allowed p with ⟨a, ha, hA⟩ | ⟨A, hA, incA⟩ <;>
      rcases allowed q with ⟨b, hb, hB⟩ | ⟨B, hB, incB⟩
    · rw [largeGive p a hA] at hp
      rw [largeGive q b hB] at hq
      have eq : a = b := (Finset.mem_singleton.mp hp).symm.trans (Finset.mem_singleton.mp hq)
      subst b
      have count := Finset.card_le_card (Finset.union_subset hA hB)
      rw [largeSymbols_card, Finset.card_union_of_disjoint (disjoint p q different), size, size] at count
      omega
    · rw [largeGive p a hA] at hp
      have eq := Finset.mem_singleton.mp hp
      subst g
      exact (Finset.mem_sdiff.mp (hB ((smallGive q B incB).1 hq))).2 (Finset.mem_inter.mp ha).2
    · rw [largeGive q b hB] at hq
      have eq := Finset.mem_singleton.mp hq
      subst g
      exact (Finset.mem_sdiff.mp (hA ((smallGive p A incA).1 hp))).2 (Finset.mem_inter.mp hb).2
    · exact Finset.disjoint_left.mp (disjoint p q different)
        ((smallGive p A incA).2.2 g hp) ((smallGive q B incB).2.2 g hq)

omit [Fintype P] [Fintype G] in
/-- 任意物品配额达到目标时的原模型实物分配。 -/
theorem ExactQuota.value_at_least {liked : P → Finset G} {big : Finset G} {r : ℕ}
    {ε T : ℝ} (h : ExactQuota liked big r) (high : T ≤ 1) (small : T ≤ r * ε) :
    HasAllocation liked big ε T := by
  obtain ⟨give, legal, distinct⟩ := h
  refine ⟨give, ?_, distinct⟩
  intro p
  rcases legal p with ⟨g, hg, eq⟩ | ⟨sub, size⟩
  · rw [eq]
    have hu := Finset.mem_inter.mp hg
    refine ⟨Finset.singleton_subset_iff.mpr hu.1, ?_⟩
    have noSmall : {g} \ big = ∅ := Finset.sdiff_eq_empty_iff_subset.mpr
      (Finset.singleton_subset_iff.mpr hu.2)
    simpa [value, Finset.singleton_inter_of_mem hu.2, noSmall] using high
  · have apart : Disjoint (give p) big := Finset.disjoint_left.mpr
      fun g hg hb => (Finset.mem_sdiff.mp (sub hg)).2 hb
    refine ⟨sub.trans Finset.sdiff_subset, ?_⟩
    unfold value
    rw [Finset.disjoint_iff_inter_eq_empty.mp apart, Finset.sdiff_eq_self_iff_disjoint.mpr apart,
      Finset.card_empty, Nat.cast_zero, zero_add, size, mul_comm]
    exact small

#print axioms restore_symbols

end SixthSanta
