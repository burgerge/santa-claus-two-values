import SixthMain
import SixthFourItems
import SixthQuadratic
import RealFaceAdjoint
import RealEdgeAttachment
import RealConflictEnergy
import RealMeshulam
import RealWeightedFilling
import Mathlib.Data.Fintype.Card

open SixthSanta

private def sixSmallWeight (_ : Unit) (B : Finset (Fin 6)) : ℝ :=
  if B = Finset.univ then 1 else 0

private theorem sixSmallFeasible (ε : ℝ) :
    Feasible (fun _ : Unit => Finset.univ) (∅ : Finset (Fin 6))
      ε (6 * ε) sixSmallWeight := by
  constructor
  · intro p B
    unfold sixSmallWeight
    split <;> norm_num
  · intro p B h
    have eq : B = Finset.univ := by
      by_contra n
      simp [sixSmallWeight, n] at h
    subst B
    norm_num [SixthSanta.value, mul_comm]
  · intro p
    simp [sixSmallWeight]
  · intro g
    rw [Fintype.sum_unique]
    rw [Finset.sum_eq_single Finset.univ]
    · simp [sixSmallWeight]
    · intro B _ ne
      simp [sixSmallWeight, ne]
    · simp

/-- 用一人六物品实例验证原配置、剩余质量及物品容量的连接。 -/
example (g : Fin 6) :
    (∑ p : Unit, ∑ S, if g ∈ S then
      remainingWeight (normalize (by norm_num) (sixSmallFeasible (1 / 6))) Finset.univ ({0, 1, 2}) p S
      else 0) ≤ 1 :=
  remainingWeight_capacity _ _ _ _

/-- 验证从三个小物品直接还原价值为一半的原物品领取。 -/
example : HasAllocation (fun _ : Unit => Finset.univ) (∅ : Finset (Fin 6)) (1 / 6) (3 * (1 / 6)) := by
  apply restore (by norm_num) (fun _ => {0, 1, 2})
  · intro p
    right
    constructor
    · simp
    · decide
  · intro p q different
    exact (different (Subsingleton.elim p q)).elim

open RealFaceChains in
/-- 三角形的有向增广边界复核，以及正权重下的重标接口。 -/
example (a : Fin 3 → ℝ) :
    boundary a (boundary a (simplex (Finset.univ : Finset (Fin 3)))) = 0 ∧
    boundary (fun _ => 1) (rescale a (simplex (Finset.univ : Finset (Fin 3)))) =
      rescale a (boundary a (simplex (Finset.univ : Finset (Fin 3)))) :=
  ⟨boundary_squared _ _, boundary_rescale _ _⟩

private def twoConflict (u v : Fin 3) : Prop :=
  (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0)

open RealFaceChains in
/-- 真实冲突边以外有一个孤立点，删边和爆破两侧都能填充。 -/
example : FillsAt (Set.univ : Set (Fin 3)) twoConflict 1 := by
  have symmetry : ∀ ⦃u v⦄, twoConflict u v → twoConflict v u := by
    intro u v h
    rcases h with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · exact Or.inr ⟨hv, hu⟩
    · exact Or.inl ⟨hv, hu⟩
  have noLoops (u : Fin 3) : ¬twoConflict u u := by
    intro h
    rcases h with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · have neq : (0 : Fin 3) ≠ 1 := by decide
      exact neq (hu.symm.trans hv)
    · have neq : (1 : Fin 3) ≠ 0 := by decide
      exact neq (hu.symm.trans hv)
  apply meshulam_succ Set.univ twoConflict symmetry noLoops 0 1
    (by decide) (by simp) (by simp) (Or.inl ⟨rfl, rfl⟩) 0
  · refine isolated_fills _ _ ?_ 2 ?_ ?_ _
    · intro u v h
      refine ⟨symmetry h.1, ?_, ?_⟩
      · exact fun ⟨hv, hu⟩ => h.2.2 ⟨hu, hv⟩
      · exact fun ⟨hv, hu⟩ => h.2.1 ⟨hu, hv⟩
    · simp
    · intro u _
      have absent (v : Fin 3) : ¬twoConflict 2 v := by
        have ne0 : (2 : Fin 3) ≠ 0 := by decide
        have ne1 : (2 : Fin 3) ≠ 1 := by decide
        simp [twoConflict, ne0, ne1]
      exact fun h => absent u h.1
  · apply isolated_fills (v := 2) _ _ symmetry
    · simp [afterExplosion, twoConflict]
    · intro u _
      simp [twoConflict]

open RealFaceChains in
/-- 含零权重也能调用包装下界，三件不争用的物品提供填充。 -/
example : FillsAt (Set.univ : Set (Fin 3)) (fun _ _ => False) 1 := by
  classical
  apply fillsFromPacking (fun v : Fin 3 => ({v} : Finset (Fin 3)))
    (fun v => if v = 2 then 0 else 1) 0 1 (fun _ _ => False)
  · intro _ _ h
    exact h
  · intro _ h
    exact h
  · intro _ _ h
    exact h.elim
  · simp
  · intro v
    split <;> norm_num
  · intro g
    have h : (∑ v : Fin 3, if g ∈ ({v} : Finset (Fin 3)) then
        (if v = 2 then (0 : ℝ) else 1) else 0) = if g = 2 then 0 else 1 := by
      simp
    rw [h]
    split <;> norm_num
  · norm_num [Fin.sum_univ_succ]

#print axioms SixthSanta.normalize
#print axioms SixthSanta.fourItems
#print axioms SixthSanta.terminalCharge
#print axioms SixthSanta.remainingWeight_capacity
#print axioms SixthSanta.conflictQuadratic
#print axioms RealFaceChains.boundary_squared
#print axioms RealFaceChains.full_energy

/-- 验证低阈值分支直接使用原配置 LP。 -/
example : HasAllocation (fun _ : Unit => Finset.univ) (∅ : Finset (Fin 6))
    (1 / 6) (6 * (1 / 6) / 2) :=
  santaClaus_half (by norm_num) (by norm_num) rfl (sixSmallFeasible (1 / 6))

/-- 取阈值三，复核普通 Hall 分支仍然直接接受原配置 LP。 -/
example : HasAllocation (fun _ : Unit => Finset.univ) (∅ : Finset (Fin 6))
    (1 / 2) (6 * (1 / 2) / 2) :=
  santaClaus_half (by norm_num) (by norm_num) rfl (sixSmallFeasible (1 / 2))

#print axioms SixthSanta.santaClaus_half
