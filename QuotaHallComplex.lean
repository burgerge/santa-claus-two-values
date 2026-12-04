
import QuotaHallBasis
import RealItemFilling
import RealColorfulHall

set_option autoImplicit false

namespace QuotaHall

open RealFaceChains

variable {V G : Type*} [LinearOrder G] [Fintype G]

def slots (r : ℕ) (s : Finset V) : Finset (V × Fin r) := s ×ˢ Finset.univ

theorem slots_card (r : ℕ) (s : Finset V) : (slots r s).card = r * s.card := by
  simp [slots, Nat.mul_comm]

theorem slots_mono (r : ℕ) : Monotone (slots (V := V) r) :=
  fun _ _ h _ hq => Finset.mem_product.mpr
    ⟨h (Finset.mem_product.mp hq).1, Finset.mem_univ _⟩

/-- 可给每张名单安排相同配额的 Hall 复形。 -/
def faces (items : V → Finset G) (r : ℕ) : Set (Finset V) :=
  {s | rank (fun x : V × Fin r => items x.1) (slots r s) Finset.univ = (slots r s).card}

theorem faces_iff (items : V → Finset G) (r : ℕ) (s : Finset V) :
    s ∈ faces items r ↔ ∀ C ⊆ slots r s, C.card ≤
      (C.biUnion fun x => items x.1).card := by
  simp only [faces, Set.mem_ofPred_eq, rank_eq_slots_iff, neighbors, Finset.inter_univ]

theorem faces_down (items : V → Finset G) (r : ℕ) {s t : Finset V}
    (sub : s ⊆ t) (ht : t ∈ faces items r) : s ∈ faces items r :=
  (faces_iff items r s).mpr fun C hC =>
    (faces_iff items r t).mp ht C (hC.trans (slots_mono r sub))

theorem faces_empty (items : V → Finset G) (r : ℕ) : ∅ ∈ faces items r := by
  apply (faces_iff items r ∅).mpr
  intro C hC
  have hc : C = ∅ := by simpa [slots] using hC
  simp [hc]

noncomputable def faceBasis (items : V → Finset G) (r : ℕ) (s : Finset V) : Finset G :=
  basis (fun x : V × Fin r => items x.1) (slots r s) Finset.univ

variable [LinearOrder V] in
theorem missing_item_subset (items : V → Finset G) (r : ℕ) {s : Finset V}
    (bad : s ∉ faces items r) {v : V} (valid : s.erase v ∈ faces items r) :
    items v ⊆ faceBasis items r s := by
  classical
  let likes := fun x : V × Fin r => items x.1
  let A := slots r s
  obtain ⟨C, hC, eq⟩ := rank_attained likes A Finset.univ
  have strict : rank likes A Finset.univ < A.card := by
    have bound := rank_le_slots likes A Finset.univ
    exact lt_of_le_of_ne bound bad
  have deficient : (C.biUnion likes).card < C.card := by
    rw [eq, cutSize, neighbors, Finset.inter_univ] at strict
    have hc := Finset.card_le_card hC
    omega
  have hit : ∃ x ∈ C, x.1 = v := by
    by_contra! none
    have sub : C ⊆ slots r (s.erase v) := by
      intro x hx
      have membership : x.1 ∈ s := (Finset.mem_product.mp (hC hx)).1
      exact Finset.mem_product.mpr
        ⟨Finset.mem_erase.mpr ⟨none x hx, membership⟩, Finset.mem_univ _⟩
    have bound := (faces_iff items r (s.erase v)).mp valid C sub
    exact (not_lt_of_ge bound) deficient
  obtain ⟨x, hxC, hxv⟩ := hit
  intro g hg
  have ng : g ∈ C.biUnion likes :=
    Finset.mem_biUnion.mpr ⟨x, hxC, by simpa [likes, hxv] using hg⟩
  have sub := rank_le_cut likes (Finset.univ.erase g) hC
  have erase : neighbors likes C (Finset.univ.erase g) = (C.biUnion likes).erase g := by
    ext a
    simp only [neighbors, Finset.mem_inter, Finset.mem_erase, Finset.mem_univ, and_true]
    exact and_comm
  rw [cutSize, erase, Finset.card_erase_of_mem ng] at sub
  rw [cutSize, neighbors, Finset.inter_univ] at eq
  have npos : 0 < (C.biUnion likes).card := Finset.card_pos.mpr ⟨g, ng⟩
  apply mem_basis_of_rank_erase_lt
  change rank likes A (Finset.univ.erase g) < rank likes A Finset.univ
  omega

variable [LinearOrder V] in
theorem face_itemCarrier (items : V → Finset G) (r : ℕ) :
    ItemCarrier (faces items r) items r (faceBasis items r) where
  mono := fun _ _ h => basis_mono_slots _ (slots_mono r h) _
  full := fun s hs => by
    rw [faceBasis, basis_card]
    exact (show _ = (slots r s).card from hs).trans (slots_card r s)
  gap := fun s hs => by
    rw [faceBasis, basis_card, ← slots_card]
    exact lt_of_le_of_ne (rank_le_slots _ _ _) hs
  missing := fun _ bad _ _ valid => missing_item_subset items r bad valid

/-- 从 Hall 面提取实际且互异的匹配物品。 -/
theorem allocate_slots (items : V → Finset G) (r : ℕ) {s : Finset V}
    (h : s ∈ faces items r) :
    ∃ f : ↥(slots r s) → G, Function.Injective f ∧ ∀ x, f x ∈ items x.val.1 := by
  classical
  apply (Finset.all_card_le_biUnion_card_iff_existsInjective'
    (fun x : ↥(slots r s) => items x.val.1)).mp
  intro U
  let C := U.map (Function.Embedding.subtype fun x => x ∈ slots r s)
  have hC : C ⊆ slots r s := by
    intro x hx
    obtain ⟨z, _, rfl⟩ := Finset.mem_map.mp hx
    exact z.property
  have hall := (faces_iff items r s).mp h C hC
  have eq : C.biUnion (fun x => items x.1) = U.biUnion (fun x => items x.val.1) := by
    ext g
    simp [C, Finset.mem_biUnion]
  rw [eq] at hall
  simpa [C] using hall

#print axioms face_itemCarrier
#print axioms allocate_slots

end QuotaHall
