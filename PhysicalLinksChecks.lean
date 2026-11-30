import PairingComplex

open PhysicalLinks

private def nobody : Empty → Finset Nat := Empty.elim

private theorem emptyRows {G : Type*} (r : Empty → Finset G) : Serves r :=
  ⟨Empty.elim, fun i => i.elim, fun i => i.elim⟩

/-- 两个三元名单可以各取两件，须使第二个名单保住唯一可共用的那一件。 -/
example : Serves (add {0, 1, 2} (add {0, 1, 3} nobody)) := by
  apply (tripleThenFix {0, 1, 2} {0, 1, 3} (by decide) nobody).mpr
  exact ⟨0, by decide, {0, 3}, by decide, by decide, emptyRows _⟩

/-- 同一个三元名单的两份副本不能同时兑现。 -/
example : ¬ Serves (add {0, 1, 2} (add {0, 1, 2} nobody)) := by
  intro feasible
  obtain ⟨g, hg, B, sub, two, _⟩ :=
    (tripleThenFix _ _ (by decide) _).mp feasible
  have bound := Finset.card_le_card sub
  simp only [Finset.mem_insert, Finset.mem_singleton] at hg
  rcases hg with rfl | rfl | rfl <;> rw [two] at bound <;> revert bound <;> decide

/-- 两个有公共物品的三元名单收缩后，空余下属集合给出一个真实可行面。 -/
example : Serves (add {0, 1, 2} (add {0, 3, 4} nobody)) := by
  apply (doubleContract {0, 1, 2} {0, 3, 4} (by decide) (by decide) nobody).mpr
  exact emptyRows _

/-- 第一张三元名单占去两件，第二张名单投影后只剩一个公共符号和一件独有物品。 -/
example : Serves (add {0, 1, 2} (add {0, 1, 3} nobody)) := by
  apply (contractThenPair {0, 1, 2} {0, 1, 3} (by decide) (by decide) nobody).mpr
  exact emptyRows _

/-- 单标签在真实复形中可行，包括链接的剩余面为空的边界。 -/
example : Face (fun _ : Nat => ({0, 1, 2} : Finset Nat)) {3} := by
  apply (faceLinkTriple _ ∅ 3 (by decide) (by decide)).mpr
  exact ⟨fun i => False.elim (Finset.notMem_empty _ i.property),
    fun i => False.elim (Finset.notMem_empty _ i.property),
    fun i => False.elim (Finset.notMem_empty _ i.property)⟩
