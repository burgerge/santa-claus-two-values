
import QuotaHallRank

set_option autoImplicit false

namespace QuotaHall

variable {S G : Type*} [DecidableEq S] [LinearOrder G]

private def before (X : Finset G) (g : G) : Finset G := X.filter (· < g)

/-- 贪心基的元素是在共同物品顺序中使秩上升的物品。 -/
def basis (likes : S → Finset G) (A : Finset S) (X : Finset G) : Finset G :=
  X.filter fun g => rank likes A (before X g) < rank likes A (insert g (before X g))

theorem basis_mono_slots (likes : S → Finset G) {A B : Finset S} (hAB : A ⊆ B)
    (X : Finset G) : basis likes A X ⊆ basis likes B X := by
  intro g hg
  obtain ⟨inX, strict⟩ := Finset.mem_filter.mp hg
  let L := before X g
  let R := insert g L
  have sub : L ⊆ R := Finset.subset_insert _ _
  have bound := rank_mix likes hAB L R R L Finset.subset_union_right
    (Finset.subset_inter (fun _ h => h) sub)
  exact Finset.mem_filter.mpr ⟨inX, by
    change rank likes A L < rank likes A R at strict
    change rank likes B L < rank likes B R
    omega⟩

omit [DecidableEq S] in
theorem basis_card (likes : S → Finset G) (A : Finset S) (X : Finset G) :
    (basis likes A X).card = rank likes A X := by
  induction X using Finset.induction_on_max with
  | empty =>
      have bound := rank_le_cut likes (∅ : Finset G) (fun _ h => h : A ⊆ A)
      simp [cutSize, neighbors] at bound
      simp [basis, bound]
  | insert g X allLess ih =>
      have fresh : g ∉ X := fun h => (lt_irrefl g) (allLess g h)
      have pref : before (insert g X) g = X := by
        ext a
        simp only [before, Finset.mem_filter, Finset.mem_insert]
        exact ⟨fun ⟨ha, h⟩ => ha.resolve_left (ne_of_lt h), fun ha => ⟨Or.inr ha, allLess a ha⟩⟩
      have oldPref (a : G) (ha : a ∈ X) : before (insert g X) a = before X a := by
        ext b
        simp only [before, Finset.mem_filter, Finset.mem_insert]
        exact ⟨fun ⟨hb, h⟩ => ⟨hb.resolve_left (fun e => (not_lt_of_ge (allLess a ha).le)
          (e ▸ h)), h⟩, fun ⟨hb, h⟩ => ⟨Or.inr hb, h⟩⟩
      by_cases step : rank likes A X < rank likes A (insert g X)
      · have eq : basis likes A (insert g X) = insert g (basis likes A X) := by
          ext a
          by_cases ea : a = g
          · subst a
            simp [basis, pref, step]
          · simp only [basis, Finset.mem_filter, Finset.mem_insert, ea, false_or]
            constructor <;> rintro ⟨ha, h⟩ <;> exact ⟨ha, by simpa [oldPref a ha] using h⟩
        have hf : g ∉ basis likes A X := fun h => fresh (Finset.mem_filter.mp h).1
        rw [eq, Finset.card_insert_of_notMem hf, ih]
        have up := rank_insert_le likes A X g
        omega
      · have eq : basis likes A (insert g X) = basis likes A X := by
          ext a
          by_cases ea : a = g
          · subst a
            simp [basis, pref, step, fresh]
          · simp only [basis, Finset.mem_filter, Finset.mem_insert, ea, false_or]
            constructor <;> rintro ⟨ha, h⟩ <;> exact ⟨ha, by simpa [oldPref a ha] using h⟩
        rw [eq, ih]
        have low := rank_mono_items likes A (Finset.subset_insert g X)
        omega

/-- 删去物品会降低全池秩时，该物品一定在贪心基中。 -/
theorem mem_basis_of_rank_erase_lt [Fintype G] (likes : S → Finset G)
    (A : Finset S) (g : G)
    (essential : rank likes A (Finset.univ.erase g) < rank likes A Finset.univ) :
    g ∈ basis likes A Finset.univ := by
  let L := before (Finset.univ : Finset G) g
  let R := insert g L
  let N := (Finset.univ : Finset G).erase g
  have hL : L ⊆ N := by
    intro x hx
    simp only [L, before, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    exact Finset.mem_erase.mpr ⟨ne_of_lt hx, Finset.mem_univ _⟩
  have union : (Finset.univ : Finset G) ⊆ R ∪ N := by
    intro x _
    by_cases e : x = g
    · exact Finset.mem_union_left _ (e.symm ▸ Finset.mem_insert_self g L)
    · exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨e, Finset.mem_univ _⟩)
  have inter : L ⊆ R ∩ N := Finset.subset_inter (Finset.subset_insert _ _) hL
  have bound := rank_mix likes (fun _ h => h : A ⊆ A) R N Finset.univ L union inter
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
    change rank likes A L < rank likes A R
    change rank likes A N < _ at essential
    omega⟩

#print axioms basis_mono_slots
#print axioms mem_basis_of_rank_erase_lt

end QuotaHall
