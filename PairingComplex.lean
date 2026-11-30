import TripleContraction
import Mathlib.AlgebraicTopology.SimplicialComplex.Basic

namespace PhysicalLinks

variable {P G : Type*}

/-- 允许空面的数学定义，人员类型是参与此面的标签子类型。 -/
def Face (rows : P → Finset G) (s : Finset P) : Prop :=
  Serves (fun i : s => rows i)

/-- 可行面限制到任意一批互异的标签，仍然可行。 -/
theorem restrictLabels {U V : Type*} (e : U → V) (inj : Function.Injective e)
    (rows : V → Finset G) (h : Serves rows) : Serves (fun i => rows (e i)) := by
  obtain ⟨give, legal, sep⟩ := h
  exact ⟨fun i => give (e i), fun i => legal (e i), fun i j ne => sep _ _ (fun h => ne (inj h))⟩

/-- 可行性的向下封闭也适用于空面。 -/
theorem faceSubset {rows : P → Finset G} {s t : Finset P} (sub : t ⊆ s)
    (face : Face rows s) : Face rows t := by
  let incl (i : t) : s := ⟨i.val, sub i.property⟩
  exact restrictLabels incl (fun _ _ e => Subtype.ext (congrArg (fun j : s => j.val) e))
    (fun i : s => rows i) face

/-- 空面不需要任何物品。 -/
theorem faceEmpty (rows : P → Finset G) : Face rows ∅ :=
  ⟨fun i => (Finset.notMem_empty _ i.property).elim,
    fun i => (Finset.notMem_empty _ i.property).elim,
    fun i => (Finset.notMem_empty _ i.property).elim⟩

/-- 可行面中的每个标签都能提供一个对子。 -/
theorem facePointCapacity {rows : P → Finset G} {s : Finset P} (face : Face rows s)
    {v : P} (inside : v ∈ s) : 2 ≤ (rows v).card := by
  obtain ⟨give, legal, _⟩ := face
  obtain ⟨sub, size⟩ := legal ⟨v, inside⟩
  exact size ▸ Finset.card_le_card sub

/-- 配对可行的非空面组成 Mathlib 的抽象预单纯复形。 -/
def pairingComplex (rows : P → Finset G) : PreAbstractSimplicialComplex P where
  faces := {s | s.Nonempty ∧ Face rows s}
  isRelLowerSet_faces := by
    intro s hs
    refine ⟨hs.1, ?_⟩
    intro t sub nt
    exact ⟨nt, faceSubset sub hs.2⟩

variable [DecidableEq P]

private def extendLabel (v : P) (s : Finset P) : Option (↥s) → ↥(insert v s)
  | none => ⟨v, Finset.mem_insert_self _ _⟩
  | some i => ⟨i.val, Finset.mem_insert_of_mem i.property⟩

private theorem extendBijective (v : P) (s : Finset P) (fresh : v ∉ s) :
    Function.Bijective (extendLabel v s) := by
  constructor
  · intro a b eq
    have same := congrArg Subtype.val eq
    cases a <;> cases b
    · rfl
    · rename_i i
      change v = i.val at same
      exact (fresh (same.symm ▸ i.property)).elim
    · rename_i i
      change i.val = v at same
      exact (fresh (same ▸ i.property)).elim
    · exact congrArg some (Subtype.ext same)
  · intro ⟨p, hp⟩
    rcases Finset.mem_insert.mp hp with rfl | hs
    · exact ⟨none, rfl⟩
    · exact ⟨some ⟨p, hs⟩, rfl⟩

/-- 把一个新标签插入任意面，恰好对应之前证明中显式固定一个领取者。 -/
theorem faceInsert (rows : P → Finset G) (s : Finset P) (v : P) (fresh : v ∉ s) :
    Face rows (insert v s) ↔ Serves (add (rows v) (fun i : s => rows i)) := by
  let e := Equiv.ofBijective (extendLabel v s) (extendBijective v s fresh)
  let larger (i : ↥(insert v s)) := rows i
  let smaller := add (rows v) (fun i : s => rows i)
  have eq : ∀ i, smaller i = larger (e i) := by intro i; cases i <;> rfl
  constructor
  · intro h
    change Serves smaller
    rw [funext eq]
    exact restrictLabels e e.injective larger h
  · intro h
    change Serves larger
    have back : larger = fun i => smaller (e.symm i) := by
      funext i
      rw [eq, e.apply_symm_apply]
    rw [back]
    exact restrictLabels e.symm e.symm.injective smaller h

/-- 真实复形的三元标签链接等于在同一批其余标签上收缩三件物品所得的复形。 -/
theorem faceLinkTriple [DecidableEq G] (rows : P → Finset G) (s : Finset P) (v : P)
    (fresh : v ∉ s) (size : (rows v).card = 3) :
    Face rows (insert v s) ↔ Face (fun i => (rows i).image (shrink (rows v))) s :=
  (faceInsert rows s v fresh).trans (tripleContract _ size _)

/-- 固定一个只有两件物品的名单时，真实链接删除这两件。 -/
theorem faceLinkPair [DecidableEq G] (rows : P → Finset G) (s : Finset P) (v : P)
    (fresh : v ∉ s) (size : (rows v).card = 2) :
    Face rows (insert v s) ↔ Face (fun i => rows i \ rows v) s := by
  rw [faceInsert rows s v fresh, fixOne]
  constructor
  · rintro ⟨A, sub, two, valid⟩
    have same : A = rows v := Finset.eq_of_subset_of_card_le sub (by rw [two, size])
    subst A
    exact valid
  · intro valid
    exact ⟨rows v, Finset.Subset.rfl, size, valid⟩

omit [DecidableEq P] in
/-- 恢复完整选项时，可行面在忘掉副本标签之后仍能实际分配。 -/
theorem faceImage {Q : Type*} [DecidableEq Q] (small : P → Finset G) (large : Q → Finset G)
    (forget : P → Q) (fits : ∀ i, small i ⊆ large (forget i))
    (s : Finset P) (valid : Face small s) : Face large (s.image forget) := by
  classical
  have witness (j : s.image forget) : ∃ i : s, forget i.val = j.val := by
    obtain ⟨i, inside, eq⟩ := Finset.mem_image.mp j.property
    exact ⟨⟨i, inside⟩, eq⟩
  choose pick eq using witness
  have injective : Function.Injective pick := by
    intro a b same
    apply Subtype.ext
    rw [← eq a, ← eq b, same]
  obtain ⟨give, legal, sep⟩ := restrictLabels pick injective (fun i : s => small i) valid
  refine ⟨give, ?_, sep⟩
  intro j
  have incl := (legal j).1.trans (fits (pick j).val)
  rw [eq j] at incl
  exact ⟨incl, (legal j).2⟩

omit [DecidableEq P] in
/-- 若目标选项至多三件，一个可行面中不能使用两份同源副本。 -/
theorem noRepeatedCopies {Q : Type*} [DecidableEq G] (small : P → Finset G)
    (large : Q → Finset G) (forget : P → Q) (fits : ∀ i, small i ⊆ large (forget i))
    (short : ∀ i, (large i).card ≤ 3) {s : Finset P} (valid : Face small s) :
    Set.InjOn forget s := by
  intro a ha b hb eq
  by_contra distinct
  obtain ⟨give, legal, sep⟩ := valid
  let a' : s := ⟨a, ha⟩
  let b' : s := ⟨b, hb⟩
  have dif : a' ≠ b' := fun same => distinct (congrArg Subtype.val same)
  have takeA := (legal a').1.trans (fits a)
  have takeB := (legal b').1.trans (fits b)
  rw [← eq] at takeB
  have count := (Finset.card_le_card (Finset.union_subset takeA takeB)).trans (short (forget a))
  rw [Finset.card_union_of_disjoint (sep a' b' dif), (legal a').2, (legal b').2] at count
  omega

/-- 若固定标签拥有一对专属实物，任意可行面都可以添上该标签。 -/
theorem faceInsertPrivate [DecidableEq G] (rows : P → Finset G) (s : Finset P) (v : P)
    (fresh : v ∉ s) (pair : Finset G) (qty : pair.card = 2) (inside : pair ⊆ rows v)
    (exclusive : ∀ w ∈ s, Disjoint (rows w) pair) (face : Face rows s) :
    Face rows (insert v s) := by
  apply (faceInsert rows s v fresh).mpr
  apply (fixOne (rows v) (fun i : s => rows i)).mpr
  refine ⟨pair, inside, qty, ?_⟩
  have lists : (fun i : s => rows i \ pair) = fun i : s => rows i := by
    funext i
    exact Finset.sdiff_eq_self_iff_disjoint.mpr (exclusive i i.property)
  exact lists.symm ▸ face

end PhysicalLinks

#print axioms PhysicalLinks.faceLinkTriple
#print axioms PhysicalLinks.faceImage
#print axioms PhysicalLinks.noRepeatedCopies
#print axioms PhysicalLinks.faceInsertPrivate
