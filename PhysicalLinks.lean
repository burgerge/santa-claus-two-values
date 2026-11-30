import Mathlib.Data.Finset.Card

namespace PhysicalLinks

variable {P G : Type*} [DecidableEq G]

/-- 给每个选中的标签分配其名单中的两件实物，且不同标签所得互不相交。 -/
def Serves (rows : P → Finset G) : Prop :=
  ∃ give : P → Finset G, (∀ i, give i ⊆ rows i ∧ (give i).card = 2) ∧
    ∀ i j, i ≠ j → Disjoint (give i) (give j)

/-- 新增一个固定标签，其余标签保持原名单。 -/
def add (X : Finset G) (rows : P → Finset G) : Option P → Finset G
  | none => X
  | some i => rows i

/-- 固定一个标签等价于从其余真实名单同时扣除它实际领取的对子。 -/
theorem fixOne (X : Finset G) (rows : P → Finset G) :
    Serves (add X rows) ↔ ∃ A ⊆ X, A.card = 2 ∧ Serves (fun i => rows i \ A) := by
  constructor
  · rintro ⟨give, legal, sep⟩
    refine ⟨give none, (legal none).1, (legal none).2, fun i => give (some i), ?_, ?_⟩
    · intro i
      refine ⟨fun g hg => Finset.mem_sdiff.mpr ⟨(legal (some i)).1 hg, ?_⟩, (legal (some i)).2⟩
      exact fun h => Finset.disjoint_left.mp (sep (some i) none (by simp)) hg h
    · intro i j h
      exact sep (some i) (some j) (by simpa using h)
  · rintro ⟨A, sub, card, give, legal, sep⟩
    refine ⟨add A give, ?_, ?_⟩
    · intro i
      cases i with
      | none => exact ⟨sub, card⟩
      | some i => exact ⟨fun _ h => (Finset.mem_sdiff.mp ((legal i).1 h)).1, (legal i).2⟩
    · intro i j ne
      cases i <;> cases j
      · exact (ne rfl).elim
      · rename_i j
        exact Finset.disjoint_left.mpr fun _ ha hg => (Finset.mem_sdiff.mp ((legal j).1 hg)).2 ha
      · rename_i i
        exact Finset.disjoint_left.mpr fun _ hg ha => (Finset.mem_sdiff.mp ((legal i).1 hg)).2 ha
      · exact sep _ _ (fun h => ne (congrArg Option.some h))

/-- 两个标签同时固定。第二个只能从第一个已占用之后的真实物品中领取。 -/
theorem fixTwo (X Y : Finset G) (rows : P → Finset G) :
    Serves (add X (add Y rows)) ↔
      ∃ A ⊆ X, A.card = 2 ∧ ∃ B ⊆ Y \ A, B.card = 2 ∧
        Serves (fun i => (rows i \ A) \ B) := by
  rw [fixOne]
  have restrictRow (A : Finset G) :
      (fun i => add Y rows i \ A) = add (Y \ A) (fun i => rows i \ A) := by
    funext i
    cases i <;> rfl
  simp only [restrictRow, fixOne]

/-- 当固定名单恰有三件时，其他领取者合计只能使用其中一个共同的剩余实物。 -/
theorem fixTriple (X : Finset G) (size : X.card = 3) (rows : P → Finset G) :
    Serves (add X rows) ↔ ∃ g ∈ X, Serves (fun i => rows i \ X.erase g) := by
  rw [fixOne]
  constructor
  · rintro ⟨A, sub, card, rest⟩
    have one : (X \ A).card = 1 := by rw [Finset.card_sdiff_of_subset sub, size, card]
    obtain ⟨g, eq⟩ := Finset.card_eq_one.mp one
    have hg : g ∈ X \ A := by simp [eq]
    obtain ⟨hx, ha⟩ := Finset.mem_sdiff.mp hg
    have erase : X.erase g = A := by
      ext b
      constructor
      · intro hb
        obtain ⟨ne, inside⟩ := Finset.mem_erase.mp hb
        by_contra outside
        have h : b ∈ X \ A := Finset.mem_sdiff.mpr ⟨inside, outside⟩
        rw [eq, Finset.mem_singleton] at h
        exact ne h
      · intro hb
        exact Finset.mem_erase.mpr ⟨fun e => ha (e ▸ hb), sub hb⟩
    exact ⟨g, hx, by simpa only [erase] using rest⟩
  · rintro ⟨g, hg, rest⟩
    exact ⟨X.erase g, Finset.erase_subset _ _, by rw [Finset.card_erase_of_mem hg, size], rest⟩

/-- 第二次固定也确实发生在第一次约束后的名单内。 -/
theorem tripleThenFix (X Y : Finset G) (size : X.card = 3) (rows : P → Finset G) :
    Serves (add X (add Y rows)) ↔ ∃ g ∈ X, ∃ B ⊆ Y \ X.erase g, B.card = 2 ∧
      Serves (fun i => (rows i \ X.erase g) \ B) := by
  rw [fixTriple X size]
  have restrictRow (g : G) :
      (fun i => add Y rows i \ X.erase g) =
        add (Y \ X.erase g) (fun i => rows i \ X.erase g) := by
    funext i
    cases i <;> rfl
  simp only [restrictRow, fixOne]

omit [DecidableEq G] in
/-- 底集可以沿嵌入无损改名。反向只取原名单中确实出现在发放结果的物品。 -/
theorem servesMap {H : Type*} [DecidableEq H] (f : G ↪ H) (rows : P → Finset G) :
    Serves (fun i => (rows i).map f) ↔ Serves rows := by
  constructor
  · rintro ⟨give, legal, sep⟩
    let back (p : P) := (rows p).filter fun g => f g ∈ give p
    have exactMap (p : P) : (back p).map f = give p := by
      ext g
      constructor
      · intro hg
        obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hg
        exact (Finset.mem_filter.mp hx).2
      · intro hg
        obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp ((legal p).1 hg)
        exact Finset.mem_map.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, hg⟩, rfl⟩
    refine ⟨back, fun p => ⟨Finset.filter_subset _ _, ?_⟩, ?_⟩
    · rw [← Finset.card_map f, exactMap p, (legal p).2]
    · intro p q ne
      exact Finset.disjoint_left.mpr fun g hp hq =>
        Finset.disjoint_left.mp (sep _ _ ne) (Finset.mem_filter.mp hp).2 (Finset.mem_filter.mp hq).2
  · rintro ⟨give, legal, sep⟩
    refine ⟨fun p => (give p).map f, fun p => ⟨Finset.map_subset_map.mpr (legal p).1, ?_⟩, ?_⟩
    · exact (Finset.card_map f).trans (legal p).2
    · intro p q ne
      apply Finset.disjoint_left.mpr
      intro g hp hq
      obtain ⟨x, hx, eqX⟩ := Finset.mem_map.mp hp
      obtain ⟨y, hy, eqY⟩ := Finset.mem_map.mp hq
      have equal := f.injective (eqX.trans eqY.symm)
      exact Finset.disjoint_left.mp (sep _ _ ne) hx (equal.symm ▸ hy)

end PhysicalLinks

#print axioms PhysicalLinks.fixOne
#print axioms PhysicalLinks.fixTwo
#print axioms PhysicalLinks.fixTriple
#print axioms PhysicalLinks.tripleThenFix
#print axioms PhysicalLinks.servesMap
