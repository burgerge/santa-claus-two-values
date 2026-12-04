
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Finset.Max
import Mathlib.Tactic

set_option autoImplicit false

namespace QuotaHall

variable {S G : Type*} [DecidableEq G]

/-- 在指定物品池里的邻域。 -/
def neighbors (likes : S → Finset G) (C : Finset S) (X : Finset G) : Finset G :=
  C.biUnion likes ∩ X

def cutSize (likes : S → Finset G) (A : Finset S) (X : Finset G) (C : Finset S) : ℕ :=
  A.card - C.card + (neighbors likes C X).card

private theorem cuts_nonempty (likes : S → Finset G) (A : Finset S) (X : Finset G) :
    (A.powerset.image (cutSize likes A X)).Nonempty :=
  ⟨cutSize likes A X ∅, Finset.mem_image.mpr ⟨∅, Finset.mem_powerset.mpr
    (Finset.empty_subset _), rfl⟩⟩

/-- 用有限 Hall 割的最小值定义匹配秩。 -/
def rank (likes : S → Finset G) (A : Finset S) (X : Finset G) : ℕ :=
  (A.powerset.image (cutSize likes A X)).min' (cuts_nonempty likes A X)

theorem rank_le_cut (likes : S → Finset G) {A C : Finset S} (X : Finset G) (h : C ⊆ A) :
    rank likes A X ≤ cutSize likes A X C := by
  unfold rank
  exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨C, Finset.mem_powerset.mpr h, rfl⟩)

theorem rank_attained (likes : S → Finset G) (A : Finset S) (X : Finset G) :
    ∃ C ⊆ A, rank likes A X = cutSize likes A X C := by
  have h := Finset.min'_mem _ (cuts_nonempty likes A X)
  obtain ⟨C, hc, he⟩ := Finset.mem_image.mp h
  exact ⟨C, Finset.mem_powerset.mp hc, he.symm⟩

theorem rank_le_slots (likes : S → Finset G) (A : Finset S) (X : Finset G) :
    rank likes A X ≤ A.card := by
  simpa [cutSize, neighbors] using rank_le_cut likes X (Finset.empty_subset A)

theorem rank_eq_slots_iff (likes : S → Finset G) (A : Finset S) (X : Finset G) :
    rank likes A X = A.card ↔ ∀ C ⊆ A, C.card ≤ (neighbors likes C X).card := by
  constructor
  · intro h C hC
    have hc := rank_le_cut likes X hC
    rw [h, cutSize] at hc
    have bound := Finset.card_le_card hC
    omega
  · intro h
    obtain ⟨C, hc, eq⟩ := rank_attained likes A X
    have bound := Finset.card_le_card hc
    have cover := h C hc
    have upper := rank_le_slots likes A X
    unfold cutSize at eq
    omega

private theorem neighbor_mono (likes : S → Finset G) (C : Finset S)
    {X Y : Finset G} (h : X ⊆ Y) : neighbors likes C X ⊆ neighbors likes C Y :=
  Finset.inter_subset_inter (fun _ hx => hx) h

theorem rank_mono_items (likes : S → Finset G) (A : Finset S)
    {X Y : Finset G} (h : X ⊆ Y) : rank likes A X ≤ rank likes A Y := by
  obtain ⟨C, hc, eq⟩ := rank_attained likes A Y
  rw [eq]
  exact (rank_le_cut likes X hc).trans
    (Nat.add_le_add_left (Finset.card_le_card (neighbor_mono likes C h)) _)

theorem rank_insert_le (likes : S → Finset G) (A : Finset S) (X : Finset G) (g : G) :
    rank likes A (insert g X) ≤ rank likes A X + 1 := by
  obtain ⟨C, hc, eq⟩ := rank_attained likes A X
  have sub : neighbors likes C (insert g X) ⊆ insert g (neighbors likes C X) := by
    intro x hx
    simp only [neighbors, Finset.mem_inter, Finset.mem_insert] at hx ⊢
    exact hx.2.imp id fun h => ⟨hx.1, h⟩
  have count := (Finset.card_le_card sub).trans (Finset.card_insert_le _ _)
  have bound := rank_le_cut likes (insert g X) hc
  rw [eq]
  unfold cutSize at bound ⊢
  omega

variable [DecidableEq S]

private theorem neighbor_mix (likes : S → Finset G) (C D : Finset S)
    (X Y U W : Finset G) (hU : U ⊆ X ∪ Y) (hW : W ⊆ X ∩ Y) :
    (neighbors likes (C ∩ D) U).card + (neighbors likes (C ∪ D) W).card ≤
      (neighbors likes C X).card + (neighbors likes D Y).card := by
  classical
  have inter : (C ∩ D).biUnion likes ⊆ C.biUnion likes ∩ D.biUnion likes := by
    intro g hg
    obtain ⟨s, hs, h⟩ := Finset.mem_biUnion.mp hg
    obtain ⟨hc, hd⟩ := Finset.mem_inter.mp hs
    exact Finset.mem_inter.mpr
      ⟨Finset.mem_biUnion.mpr ⟨s, hc, h⟩, Finset.mem_biUnion.mpr ⟨s, hd, h⟩⟩
  have unions : (C ∪ D).biUnion likes = C.biUnion likes ∪ D.biUnion likes := by
    ext g
    simp only [Finset.mem_biUnion, Finset.mem_union]
    constructor
    · rintro ⟨s, h | h, hs⟩
      · exact Or.inl ⟨s, h, hs⟩
      · exact Or.inr ⟨s, h, hs⟩
    · rintro (⟨s, hs, hg⟩ | ⟨s, hs, hg⟩)
      · exact ⟨s, Or.inl hs, hg⟩
      · exact ⟨s, Or.inr hs, hg⟩
  let A := neighbors likes (C ∩ D) U
  let B := neighbors likes (C ∪ D) W
  let L := neighbors likes C X
  let R := neighbors likes D Y
  have hA : ∀ g ∈ A, g ∈ C.biUnion likes ∧ g ∈ D.biUnion likes ∧ g ∈ X ∪ Y := by
    intro g hg
    obtain ⟨hl, hr⟩ := Finset.mem_inter.mp (inter (Finset.mem_inter.mp hg).1)
    exact ⟨hl, hr, hU (Finset.mem_inter.mp hg).2⟩
  have hB : ∀ g ∈ B, g ∈ C.biUnion likes ∪ D.biUnion likes ∧ g ∈ X ∩ Y := by
    intro g hg
    obtain ⟨hl, hr⟩ := Finset.mem_inter.mp hg
    exact ⟨unions ▸ hl, hW hr⟩
  have sumUnion : A ∪ B ⊆ L ∪ R := by
    intro g hg
    apply Finset.mem_union.mpr
    rcases Finset.mem_union.mp hg with ha | hb
    · obtain ⟨hc, hd, hxy⟩ := hA g ha
      rcases Finset.mem_union.mp hxy with hx | hy
      · exact Or.inl (Finset.mem_inter.mpr ⟨hc, hx⟩)
      · exact Or.inr (Finset.mem_inter.mpr ⟨hd, hy⟩)
    · obtain ⟨hn, hp⟩ := hB g hb
      obtain ⟨hx, hy⟩ := Finset.mem_inter.mp hp
      rcases Finset.mem_union.mp hn with hc | hd
      · exact Or.inl (Finset.mem_inter.mpr ⟨hc, hx⟩)
      · exact Or.inr (Finset.mem_inter.mpr ⟨hd, hy⟩)
  have sumInter : A ∩ B ⊆ L ∩ R := by
    intro g hg
    obtain ⟨ha, hb⟩ := Finset.mem_inter.mp hg
    obtain ⟨hc, hd, _⟩ := hA g ha
    obtain ⟨hx, hy⟩ := Finset.mem_inter.mp (hB g hb).2
    exact Finset.mem_inter.mpr
      ⟨Finset.mem_inter.mpr ⟨hc, hx⟩, Finset.mem_inter.mpr ⟨hd, hy⟩⟩
  rw [← Finset.card_union_add_card_inter A B, ← Finset.card_union_add_card_inter L R]
  exact Nat.add_le_add (Finset.card_le_card sumUnion) (Finset.card_le_card sumInter)

/-- 割的并交交换同时控制槽集合扩张和物品前缀扩张。 -/
theorem rank_mix (likes : S → Finset G) {A B : Finset S} (hAB : A ⊆ B)
    (X Y U W : Finset G) (hU : U ⊆ X ∪ Y) (hW : W ⊆ X ∩ Y) :
    rank likes A U + rank likes B W ≤ rank likes A X + rank likes B Y := by
  obtain ⟨C, hc, er⟩ := rank_attained likes A X
  obtain ⟨D, hd, es⟩ := rank_attained likes B Y
  have hi : C ∩ D ⊆ A := (Finset.inter_subset_left).trans hc
  have hu : C ∪ D ⊆ B := Finset.union_subset (hc.trans hAB) hd
  have pi := rank_le_cut likes U hi
  have pu := rank_le_cut likes W hu
  have n := neighbor_mix likes C D X Y U W hU hW
  have count := Finset.card_union_add_card_inter C D
  have cA := Finset.card_le_card hc
  have dB := Finset.card_le_card hd
  have iA := Finset.card_le_card hi
  have uB := Finset.card_le_card hu
  unfold cutSize at er es pi pu
  omega

end QuotaHall
