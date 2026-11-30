import SixthConfiguration

namespace SixthSanta

variable {P G : Type*} [DecidableEq G]

/-- 冲突边必须连接不同人，且其两个三元组共享实际物品。删边后仍满足这些条件。 -/
def ThinConflict (adj : (P × Finset G) → (P × Finset G) → Prop) : Prop :=
  ∀ ⦃a b⦄, adj a b → a.1 ≠ b.1 ∧ (a.2 ∩ b.2).Nonempty

/-- 四件物品内的同色三元组，要么能低成本爆破，要么一次爆破后仍有同色三元组。 -/
theorem fourItems {adj : (P × Finset G) → (P × Finset G) → Prop}
    (conflict : ThinConflict adj) (p : P) {D : Finset G} (four : D.card = 4)
    (neighbor : ∀ A ⊆ D, A.card = 3 →
      ∃ b : P × Finset G, b.2.card = 3 ∧ adj (p, A) b) :
    (∃ A ⊆ D, ∃ b : P × Finset G, A.card = 3 ∧ b.2.card = 3 ∧
      adj (p, A) b ∧ (A ∪ b.2).card ≤ 4) ∨
    (∃ A ⊆ D, ∃ b : P × Finset G, A.card = 3 ∧ b.2.card = 3 ∧ adj (p, A) b ∧
      ∃ A' ⊆ D, A'.card = 3 ∧ A' ≠ A ∧ ¬adj (p, A') b) := by
  classical
  by_cases cheap : ∃ A ⊆ D, ∃ b : P × Finset G, A.card = 3 ∧ b.2.card = 3 ∧
      adj (p, A) b ∧ (A ∪ b.2).card ≤ 4
  · exact Or.inl cheap
  · obtain ⟨A, asub, acard⟩ := Finset.exists_subset_card_eq (s := D) (n := 3) (by omega)
    obtain ⟨b, bcard, edge⟩ := neighbor A asub acard
    refine Or.inr ⟨A, asub, b, acard, bcard, edge, ?_⟩
    have intersects : (D ∩ b.2).Nonempty := by
      obtain ⟨g, hg⟩ := (conflict edge).2
      have mem := Finset.mem_inter.mp hg
      exact ⟨g, Finset.mem_inter.mpr ⟨asub mem.1, mem.2⟩⟩
    by_cases one : (D ∩ b.2).card = 1
    · have kept : (D \ b.2).card = 3 := by
        have partition := Finset.card_sdiff_add_card_inter D b.2
        omega
      have avoids : ¬adj (p, D \ b.2) b := by
        intro next
        obtain ⟨g, hg⟩ := (conflict next).2
        have mem := Finset.mem_inter.mp hg
        exact (Finset.mem_sdiff.mp mem.1).2 mem.2
      refine ⟨D \ b.2, Finset.sdiff_subset, kept, ?_, avoids⟩
      intro equal
      exact avoids (equal.symm ▸ edge)
    · have dHits : 2 ≤ (D ∩ b.2).card := by
        have positive := Finset.card_pos.mpr intersects
        omega
      obtain ⟨pair, inside, pairCard⟩ := Finset.exists_subset_card_eq dHits
      have pairD : pair ⊆ D := inside.trans Finset.inter_subset_left
      have pairB : pair ⊆ b.2 := inside.trans Finset.inter_subset_right
      have left : (D \ pair).Nonempty := Finset.card_pos.mp (by
        have subCard := Finset.card_sdiff_of_subset pairD
        omega)
      obtain ⟨g, hg⟩ := left
      have mem := Finset.mem_sdiff.mp hg
      let alt := insert g pair
      have altD : alt ⊆ D := Finset.insert_subset_iff.mpr ⟨mem.1, pairD⟩
      have altCard : alt.card = 3 := by simp [alt, mem.2, pairCard]
      have overlap : 2 ≤ (alt ∩ b.2).card := by
        rw [← pairCard]
        exact Finset.card_le_card (Finset.subset_inter (Finset.subset_insert g pair) pairB)
      have avoids : ¬adj (p, alt) b := by
        intro next
        apply cheap
        have union := Finset.card_union_add_card_inter alt b.2
        exact ⟨alt, altD, b, altCard, bcard, next, by omega⟩
      refine ⟨alt, altD, altCard, ?_, avoids⟩
      intro equal
      exact avoids (equal.symm ▸ edge)

/-- 两个邻居若各碰到四件底集，合并后的覆盖大小至多八。 -/
theorem twoExplosionCover {D B B' : Finset G} (four : D.card = 4)
    (three : B.card = 3) (three' : B'.card = 3)
    (hit : (B ∩ D).Nonempty) (hit' : (B' ∩ D).Nonempty) :
    ((D ∪ B) ∪ B').card ≤ 8 := by
  have first : (D ∩ B).Nonempty := by rwa [Finset.inter_comm]
  have second : ((D ∪ B) ∩ B').Nonempty := by
    obtain ⟨g, hg⟩ := hit'
    obtain ⟨hb, hd⟩ := Finset.mem_inter.mp hg
    exact ⟨g, Finset.mem_inter.mpr ⟨Finset.mem_union_left _ hd, hb⟩⟩
  have pos := Finset.card_pos.mpr first
  have pos' := Finset.card_pos.mpr second
  have union := Finset.card_union_add_card_inter D B
  have union' := Finset.card_union_add_card_inter (D ∪ B) B'
  omega

end SixthSanta
