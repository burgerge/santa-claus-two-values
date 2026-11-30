import PhysicalLinks
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

namespace TwoValueSanta

open scoped BigOperators

variable {P G : Type*} [Fintype P] [Fintype G] [DecidableEq G]

/-- 以三分之一为单位。合法领取的物品加总，任一大物品记三，小物品记一。 -/
def units (big B : Finset G) : ℕ := 3 * (B ∩ big).card + (B \ big).card

/-- 原配置线性规划。正权配置必须有资格并达到目标，行和至少一，物品负载至多一。 -/
structure Feasible (liked : P → Finset G) (big : Finset G) (target : ℕ)
    (w : P → Finset G → ℝ) : Prop where
  nonneg : ∀ p B, 0 ≤ w p B
  allowed : ∀ p B, 0 < w p B → B ⊆ liked p ∧ target ≤ units big B
  demand : ∀ p, 1 ≤ ∑ B : Finset G, w p B
  supply : ∀ g, (∑ p, ∑ B : Finset G, if g ∈ B then w p B else 0) ≤ 1

/-- 将每行独立缩为质量一。 -/
noncomputable def unitMass (w : P → Finset G → ℝ) (p : P) (B : Finset G) : ℝ :=
  w p B / ∑ T : Finset G, w p T

theorem unitMass_le {liked : P → Finset G} {big : Finset G} {target : ℕ} {w}
    (h : Feasible liked big target w) (p : P) (B : Finset G) :
    unitMass w p B ≤ w p B := by
  have denom : 0 < ∑ T : Finset G, w p T := lt_of_lt_of_le zero_lt_one (h.demand p)
  apply (div_le_iff₀ denom).2
  simpa using mul_le_mul_of_nonneg_left (h.demand p) (h.nonneg p B)

theorem unitMass_exact {liked : P → Finset G} {big : Finset G} {target : ℕ} {w}
    (h : Feasible liked big target w) (p : P) : ∑ B : Finset G, unitMass w p B = 1 := by
  have denom : 0 < ∑ T : Finset G, w p T := lt_of_lt_of_le zero_lt_one (h.demand p)
  unfold unitMass
  simp only [div_eq_mul_inv, ← Finset.sum_mul]
  exact mul_inv_cancel₀ (ne_of_gt denom)

abbrev Symbol (G : Type*) := Sum G (G × Fin 3)

/-- 所有有资格领取同一件大物品的人共用相同的三个符号。 -/
def bigSymbols (g : G) : Finset (Symbol G) :=
  Finset.univ.map ⟨fun k => Sum.inr (g,k), by intro a b e; exact congrArg Prod.snd (Sum.inr.inj e)⟩

omit [Fintype G] [DecidableEq G] in
theorem bigSymbols_card (g : G) : (bigSymbols g).card = 3 := by simp [bigSymbols]

/-- 每个符号指回它代表的物品。 -/
def original : Symbol G → G
  | .inl g => g
  | .inr (g,_) => g

omit [Fintype G] in
theorem chooseTriple (big B : Finset G) (value : 3 ≤ units big B) :
    ∃ T : Finset (Symbol G), T.card = 3 ∧ (∀ x ∈ T, original x ∈ B) ∧
      ((∃ b ∈ B ∩ big, T = bigSymbols b) ∨
        ∃ S ⊆ B \ big, S.card = 3 ∧ T = S.map ⟨Sum.inl, Sum.inl_injective⟩) := by
  classical
  by_cases present : (B ∩ big).Nonempty
  · obtain ⟨b, hb⟩ := present
    refine ⟨bigSymbols b, bigSymbols_card b, ?_, Or.inl ⟨b, hb, rfl⟩⟩
    intro x hx
    obtain ⟨k, _, eq⟩ := Finset.mem_map.mp hx
    rw [← eq]
    exact (Finset.mem_inter.mp hb).1
  · have zero : B ∩ big = ∅ := Finset.not_nonempty_iff_eq_empty.mp present
    have bound : 3 ≤ (B \ big).card := by simpa [units, zero] using value
    obtain ⟨S, sub, card⟩ := Finset.exists_subset_card_eq bound
    let emb : G ↪ Symbol G := ⟨Sum.inl, Sum.inl_injective⟩
    refine ⟨S.map emb, by simpa using card, ?_, Or.inr ⟨S, sub, card, rfl⟩⟩
    intro x hx
    obtain ⟨g, hg, eq⟩ := Finset.mem_map.mp hx
    rw [← eq]
    exact (Finset.mem_sdiff.mp (sub hg)).1

/-- 分数配置正规化。用原配置作标签，允许多个标签对应相同的三元物品集。 -/
structure TripleCertificate (liked : P → Finset G) (big : Finset G)
    (w : P → Finset G → ℝ) where
  triple : P → Finset G → Finset (Symbol G)
  legal : ∀ p B, 0 < w p B →
    (∃ b ∈ liked p ∩ big, triple p B = bigSymbols b) ∨
    ∃ S ⊆ liked p \ big, S.card = 3 ∧ triple p B = S.map ⟨Sum.inl, Sum.inl_injective⟩
  size : ∀ p B, 0 < w p B → (triple p B).card = 3
  nonneg : ∀ p B, 0 ≤ w p B
  demand : ∀ p, ∑ B : Finset G, w p B = 1
  supply : ∀ x, (∑ p, ∑ B : Finset G, if x ∈ triple p B then w p B else 0) ≤ 1

noncomputable def normalize {liked : P → Finset G} {big : Finset G} {w}
    (h : Feasible liked big 3 w) : TripleCertificate liked big (unitMass w) := by
  classical
  let opts (B : Finset G) : Finset (Symbol G) :=
    if hb : 3 ≤ units big B then (chooseTriple big B hb).choose else ∅
  have implies (B : Finset G) (hb : 3 ≤ units big B) :=
    (chooseTriple big B hb).choose_spec
  have mass (p : P) (B : Finset G) : 0 ≤ unitMass w p B :=
    div_nonneg (h.nonneg p B) (le_trans zero_le_one (h.demand p))
  refine ⟨fun _ B => opts B, ?_, ?_, mass, unitMass_exact h, ?_⟩
  · intro p B pos
    obtain ⟨sub, hb⟩ := h.allowed p B (lt_of_lt_of_le pos (unitMass_le h p B))
    rcases (implies B hb).2.2 with ⟨b, inside, eq⟩ | ⟨S, inside, three, eq⟩
    · obtain ⟨inB, inBig⟩ := Finset.mem_inter.mp inside
      exact Or.inl ⟨b, Finset.mem_inter.mpr ⟨sub inB, inBig⟩, by simpa [opts, hb] using eq⟩
    · refine Or.inr ⟨S, ?_, three, by simpa [opts, hb] using eq⟩
      intro g hg
      obtain ⟨inB, outside⟩ := Finset.mem_sdiff.mp (inside hg)
      exact Finset.mem_sdiff.mpr ⟨sub inB, outside⟩
  · intro p B pos
    have hb := (h.allowed p B (lt_of_lt_of_le pos (unitMass_le h p B))).2
    simpa [opts, hb] using (implies B hb).1
  · intro x
    apply le_trans _ (h.supply (original x))
    apply Finset.sum_le_sum
    intro p _
    apply Finset.sum_le_sum
    intro B _
    by_cases inside : x ∈ opts B
    · have hb : 3 ≤ units big B := by
        by_contra falseBound
        simp [opts, falseBound] at inside
      have actual := (implies B hb).2.1 x (by simpa [opts, hb] using inside)
      simpa [inside, actual] using unitMass_le h p B
    · split_ifs with actual
      · exact h.nonneg p B
      · exact le_rfl

/-- 颜色齐全的已配对子。每个颜色只取本行实际得到正权的一个选项。 -/
def HasPairs {liked : P → Finset G} {big : Finset G} {w}
    (cert : TripleCertificate liked big w) : Prop :=
  ∃ pick : P → Finset G, (∀ p, 0 < w p (pick p)) ∧
    PhysicalLinks.Serves (fun p => cert.triple p (pick p))

/-- 在原物品上每人所得至少两单位，所有领取资格和互斥约束均保留。 -/
def HasAllocation (liked : P → Finset G) (big : Finset G) (target : ℕ) : Prop :=
  ∃ give : P → Finset G, (∀ p, give p ⊆ liked p ∧ target ≤ units big (give p)) ∧
    ∀ p q, p ≠ q → Disjoint (give p) (give q)

omit [Fintype G] [DecidableEq G] in
private theorem smallEmbed_original {S : Finset G} {x : Symbol G}
    (hx : x ∈ S.map ⟨Sum.inl, Sum.inl_injective⟩) :
    x = Sum.inl (original x) ∧ original x ∈ S := by
  obtain ⟨g, hg, rfl⟩ := Finset.mem_map.mp hx
  exact ⟨rfl, hg⟩

omit [Fintype G] [DecidableEq G] in
private theorem bigSymbols_original {b : G} {x : Symbol G} (hx : x ∈ bigSymbols b) :
    original x = b := by
  obtain ⟨k, hk, rfl⟩ := Finset.mem_map.mp hx
  rfl

omit [Fintype G] in
private theorem oneInBig (big : Finset G) (g : G) (hg : g ∈ big) :
    2 ≤ units big ({g} : Finset G) := by
  have intersection : ({g} : Finset G) ∩ big = {g} := by
    apply Finset.inter_eq_left.mpr
    exact Finset.singleton_subset_iff.mpr hg
  simp only [units, intersection, Finset.card_singleton, Nat.mul_one]
  omega

/-- 两个符号还原为两件小物品或一件大物品。大物品的三个符号容不下两个互斥对子。 -/
theorem realize {liked : P → Finset G} {big : Finset G} {w}
    (cert : TripleCertificate liked big w) (h : HasPairs cert) : HasAllocation liked big 2 := by
  classical
  obtain ⟨pick, pos, give, members, sep⟩ := h
  have inOption (p : P) : give p ⊆ cert.triple p (pick p) := (members p).1
  let concrete (p : P) := (give p).image original
  have classify (p : P) := cert.legal p (pick p) (pos p)
  have belongs (p : P) (b : G) (hb : b ∈ concrete p) :
      (b ∈ big ∧ give p ⊆ bigSymbols b) ∨ (b ∉ big ∧ Sum.inl b ∈ give p) := by
    obtain ⟨x, hx, eq⟩ := Finset.mem_image.mp hb
    have avail := inOption p hx
    rcases classify p with ⟨g, hg, menu⟩ | ⟨S, sub, _, menu⟩
    · rw [menu] at avail
      have same := (bigSymbols_original avail).symm.trans eq
      rw [← same]
      refine Or.inl ⟨(Finset.mem_inter.mp hg).2, ?_⟩
      rw [← menu]
      exact inOption p
    · rw [menu] at avail
      obtain ⟨shape, inS⟩ := smallEmbed_original avail
      exact Or.inr ⟨eq ▸ (Finset.mem_sdiff.mp (sub inS)).2,
        (shape.trans (congrArg Sum.inl eq)) ▸ hx⟩
  refine ⟨concrete, ?_, ?_⟩
  · intro p
    rcases classify p with ⟨g, hg, menu⟩ | ⟨S, sub, _, menu⟩
    · have bundle : concrete p = {g} := by
        ext x
        constructor
        · intro hx
          obtain ⟨t, ht, ht'⟩ := Finset.mem_image.mp hx
          have fromTriple := inOption p ht
          rw [menu] at fromTriple
          exact Finset.mem_singleton.mpr (ht'.symm.trans (bigSymbols_original fromTriple))
        · intro hx
          have existsSymbol : (give p).Nonempty := Finset.card_pos.mp (by rw [(members p).2]; decide)
          obtain ⟨t, ht⟩ := existsSymbol
          have fromTriple := inOption p ht
          rw [menu] at fromTriple
          exact Finset.mem_image.mpr ⟨t, ht, (bigSymbols_original fromTriple).trans
            (Finset.mem_singleton.mp hx).symm⟩
      rw [bundle]
      exact ⟨Finset.singleton_subset_iff.mpr (Finset.mem_inter.mp hg).1,
        oneInBig big g (Finset.mem_inter.mp hg).2⟩
    · have valid (x : Symbol G) (hx : x ∈ give p) :
          x = Sum.inl (original x) ∧ original x ∈ liked p \ big := by
        have inMenu := inOption p hx
        rw [menu] at inMenu
        exact ⟨(smallEmbed_original inMenu).1, sub (smallEmbed_original inMenu).2⟩
      have physicalSmall : concrete p ⊆ liked p \ big := by
        intro x hx
        obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hx
        exact (valid t ht).2
      have qty : (concrete p).card = 2 :=
        (Finset.card_image_of_injOn (fun a ha b hb eq =>
          (valid a ha).1.trans ((congrArg Sum.inl eq).trans (valid b hb).1.symm))).trans (members p).2
      refine ⟨fun x hx => (Finset.mem_sdiff.mp (physicalSmall hx)).1, ?_⟩
      have sb : concrete p \ big = concrete p := Finset.sdiff_eq_self_iff_disjoint.mpr
        (Finset.disjoint_left.mpr fun x hx => (Finset.mem_sdiff.mp (physicalSmall hx)).2)
      simp [units, sb, qty]
  · intro p q ne
    apply Finset.disjoint_left.mpr
    intro g hp hq
    rcases belongs p g hp with ⟨large, sp⟩ | ⟨small, tp⟩ <;>
      rcases belongs q g hq with ⟨large', sq⟩ | ⟨small', tq⟩
    · have cap : ((give p) ∪ (give q)).card ≤ 3 := by
        simpa [bigSymbols_card] using Finset.card_le_card (Finset.union_subset sp sq)
      rw [Finset.card_union_of_disjoint (sep p q ne), (members p).2, (members q).2] at cap
      omega
    · exact small' large
    · exact small large'
    · exact Finset.disjoint_left.mp (sep p q ne) tp tq

end TwoValueSanta

#print axioms TwoValueSanta.normalize
#print axioms TwoValueSanta.realize
