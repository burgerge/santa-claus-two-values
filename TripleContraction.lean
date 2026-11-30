import PhysicalLinks

namespace PhysicalLinks

variable {P G H : Type*} [DecidableEq H]

/-- 只需在实际发出的物品上有左逆，就可将一份真实分配逐件搬到新名单。 -/
private theorem transfer (give : P → Finset G) (target : P → Finset H)
    (f : G → H) (back : H → G)
    (card : ∀ i, (give i).card = 2)
    (sep : ∀ i j, i ≠ j → Disjoint (give i) (give j))
    (valid : ∀ i x, x ∈ give i → f x ∈ target i ∧ back (f x) = x) :
    Serves target := by
  refine ⟨fun i => (give i).image f, ?_, ?_⟩
  · intro i
    refine ⟨?_, (Finset.card_image_of_injOn ?_).trans (card i)⟩
    · intro z hz
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
      exact (valid i x hx).1
    · intro x hx y hy e
      exact (valid i x hx).2.symm.trans ((congrArg back e).trans (valid i y hy).2)
  · intro i j ne
    apply Finset.disjoint_left.mpr
    intro z hi hj
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨y, hy, eq⟩ := Finset.mem_image.mp hj
    have ey : y = x := (valid j y hy).2.symm.trans ((congrArg back eq).trans (valid i x hx).2)
    exact Finset.disjoint_left.mp (sep i j ne) hx (ey ▸ hy)

variable [DecidableEq G]

/-- 固定名单中的全部物品映到同一个新符号。 -/
def shrink (X : Finset G) (x : G) : Option G := if x ∈ X then none else some x

/-- 一个三元名单的真实链接恰好等于将它合成一个公共符号后的配对问题。 -/
theorem tripleContract (X : Finset G) (size : X.card = 3) (rows : P → Finset G) :
    Serves (add X rows) ↔ Serves (fun i => (rows i).image (shrink X)) := by
  rw [fixTriple X size]
  constructor
  · rintro ⟨g, hg, give, legal, sep⟩
    apply transfer give _ (shrink X) (fun z => z.getD g) (fun i => (legal i).2) sep
    intro i x hx
    obtain ⟨hr, avoid⟩ := Finset.mem_sdiff.mp ((legal i).1 hx)
    refine ⟨Finset.mem_image_of_mem _ hr, ?_⟩
    by_cases inner : x ∈ X
    · have eq : x = g := by
        by_contra ne
        exact avoid (Finset.mem_erase.mpr ⟨ne, inner⟩)
      simp [eq, shrink, hg]
    · simp [shrink, inner]
  · rintro ⟨give, legal, sep⟩
    have selectRoot : ∃ g ∈ X, ∀ i, none ∈ give i → g ∈ rows i := by
      by_cases used : ∃ i, none ∈ give i
      · obtain ⟨i, hi⟩ := used
        obtain ⟨g, hrow, hnone⟩ := Finset.mem_image.mp ((legal i).1 hi)
        have hg : g ∈ X := by by_contra hn; simp [shrink, hn] at hnone
        refine ⟨g, hg, ?_⟩
        intro j hj
        by_cases same : i = j
        · exact same ▸ hrow
        · exact (Finset.disjoint_left.mp (sep i j same) hi hj).elim
      · have pos : 0 < X.card := by simp [size]
        obtain ⟨g, hg⟩ := Finset.card_pos.mp pos
        exact ⟨g, hg, fun i hi => (used ⟨i, hi⟩).elim⟩
    obtain ⟨g, hg, chosen⟩ := selectRoot
    refine ⟨g, hg, ?_⟩
    apply transfer give _ (fun z => z.getD g) (shrink X) (fun i => (legal i).2) sep
    intro i z hz
    cases z with
    | none => simpa [shrink, hg] using chosen i hz
    | some x =>
      obtain ⟨v, hv, eq⟩ := Finset.mem_image.mp ((legal i).1 hz)
      by_cases inside : v ∈ X
      · simp [shrink, inside] at eq
      · have vx : v = x := by simpa [shrink, inside] using eq
        subst x
        simp [shrink, hv, inside]

/-- 第二张名单在第一次投影后仍有三件时，可以再次使用同一个收缩定理。 -/
theorem doubleContract (X Y : Finset G) (sx : X.card = 3)
    (sy : (Y.image (shrink X)).card = 3) (rows : P → Finset G) :
    Serves (add X (add Y rows)) ↔
      Serves (fun i => ((rows i).image (shrink X)).image (shrink (Y.image (shrink X)))) := by
  rw [tripleContract X sx]
  have eq : (fun i => (add Y rows i).image (shrink X)) =
      add (Y.image (shrink X)) (fun i => (rows i).image (shrink X)) := by
    funext i
    cases i <;> rfl
  rw [eq]
  exact tripleContract _ sy _

/-- 若第二张名单投影后只有两件，固定它会同时耗尽这两件。 -/
theorem contractThenPair (X Y : Finset G) (sx : X.card = 3)
    (sy : (Y.image (shrink X)).card = 2) (rows : P → Finset G) :
    Serves (add X (add Y rows)) ↔
      Serves (fun i => (rows i).image (shrink X) \ Y.image (shrink X)) := by
  rw [tripleContract X sx]
  have eq : (fun i => (add Y rows i).image (shrink X)) =
      add (Y.image (shrink X)) (fun i => (rows i).image (shrink X)) := by
    funext i
    cases i <;> rfl
  rw [eq, fixOne]
  constructor
  · rintro ⟨B, sub, card, rest⟩
    have same := Finset.eq_of_subset_of_card_le sub (show (Y.image (shrink X)).card ≤ B.card by omega)
    simpa only [same] using rest
  · intro rest
    exact ⟨_, Finset.Subset.rfl, sy, rest⟩

end PhysicalLinks

#print axioms PhysicalLinks.tripleContract
#print axioms PhysicalLinks.doubleContract
#print axioms PhysicalLinks.contractThenPair
