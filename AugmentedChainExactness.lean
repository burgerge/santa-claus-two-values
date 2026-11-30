import Mathlib.Algebra.Module.LinearMap.Basic

namespace SantaClausChains

variable {R : Type*} [Ring R]

/-- 在当前维度，每条边界为零的链都能填充。空面所在维度也使用同一定义。 -/
def Fills {B C D : Type*} [AddCommGroup B] [AddCommGroup C] [AddCommGroup D]
    [Module R B] [Module R C] [Module R D]
    (down : C →ₗ[R] D) (up : B →ₗ[R] C) : Prop :=
  ∀ c, down c = 0 → ∃ b, up b = c

section Gluing

variable {OldUp OldMid OldDown NewUp NewMid NewDown RelativeUp RelativeMid RelativeDown : Type*}
variable [AddCommGroup OldUp] [AddCommGroup OldMid] [AddCommGroup OldDown]
variable [AddCommGroup NewUp] [AddCommGroup NewMid] [AddCommGroup NewDown]
variable [AddCommGroup RelativeUp] [AddCommGroup RelativeMid] [AddCommGroup RelativeDown]
variable [Module R OldUp] [Module R OldMid] [Module R OldDown]
variable [Module R NewUp] [Module R NewMid] [Module R NewDown]
variable [Module R RelativeUp] [Module R RelativeMid] [Module R RelativeDown]

/-- 从旧复形和相对链的填充推出新复形的填充。只使用此维度涉及的三个链群。 -/
theorem glue
    (oldUp : OldUp →ₗ[R] OldMid) (oldDown : OldMid →ₗ[R] OldDown)
    (newUp : NewUp →ₗ[R] NewMid) (newDown : NewMid →ₗ[R] NewDown)
    (relUp : RelativeUp →ₗ[R] RelativeMid) (relDown : RelativeMid →ₗ[R] RelativeDown)
    (incUp : OldUp →ₗ[R] NewUp) (incMid : OldMid →ₗ[R] NewMid)
    (incDown : OldDown →ₗ[R] NewDown)
    (quotUp : NewUp →ₗ[R] RelativeUp) (quotMid : NewMid →ₗ[R] RelativeMid)
    (quotDown : NewDown →ₗ[R] RelativeDown)
    (incDownInjective : Function.Injective incDown)
    (quotUpSurjective : Function.Surjective quotUp)
    (liftOld : ∀ c, quotMid c = 0 → ∃ a, incMid a = c)
    (incCommUp : ∀ b, newUp (incUp b) = incMid (oldUp b))
    (incCommDown : ∀ a, newDown (incMid a) = incDown (oldDown a))
    (quotCommUp : ∀ b, quotMid (newUp b) = relUp (quotUp b))
    (quotCommDown : ∀ c, quotDown (newDown c) = relDown (quotMid c))
    (square : ∀ b, newDown (newUp b) = 0)
    (old : Fills oldDown oldUp) (relative : Fills relDown relUp) : Fills newDown newUp := by
  intro c cycle
  have relCycle : relDown (quotMid c) = 0 := by rw [← quotCommDown, cycle, map_zero]
  obtain ⟨relSource, fillsRel⟩ := relative (quotMid c) relCycle
  obtain ⟨source, lifts⟩ := quotUpSurjective relSource
  have imageZero : quotMid (c - newUp source) = 0 := by
    rw [map_sub, quotCommUp, lifts, fillsRel, sub_self]
  obtain ⟨oldCycle, covers⟩ := liftOld _ imageZero
  have oldCycleClosed : oldDown oldCycle = 0 := by
    apply incDownInjective
    rw [← incCommDown, covers, map_sub, cycle, square, sub_zero, map_zero]
  obtain ⟨oldSource, fillsOld⟩ := old oldCycle oldCycleClosed
  refine ⟨incUp oldSource + source, ?_⟩
  rw [map_add, incCommUp, fillsOld, covers, sub_add_cancel]

end Gluing

section Retract

variable {LargeUp LargeMid LargeDown SmallUp SmallMid SmallDown : Type*}
variable [AddCommGroup LargeUp] [AddCommGroup LargeMid] [AddCommGroup LargeDown]
variable [AddCommGroup SmallUp] [AddCommGroup SmallMid] [AddCommGroup SmallDown]
variable [Module R LargeUp] [Module R LargeMid] [Module R LargeDown]
variable [Module R SmallUp] [Module R SmallMid] [Module R SmallDown]

/-- 链上的收缩映射使小复形继承所有对应的填充性质。 -/
theorem retract
    (largeUp : LargeUp →ₗ[R] LargeMid) (largeDown : LargeMid →ₗ[R] LargeDown)
    (smallUp : SmallUp →ₗ[R] SmallMid) (smallDown : SmallMid →ₗ[R] SmallDown)
    (incMid : SmallMid →ₗ[R] LargeMid) (incDown : SmallDown →ₗ[R] LargeDown)
    (backUp : LargeUp →ₗ[R] SmallUp) (backMid : LargeMid →ₗ[R] SmallMid)
    (incComm : ∀ c, largeDown (incMid c) = incDown (smallDown c))
    (backComm : ∀ b, smallUp (backUp b) = backMid (largeUp b))
    (idOnSmall : ∀ c, backMid (incMid c) = c)
    (large : Fills largeDown largeUp) : Fills smallDown smallUp := by
  intro c hc
  have cycle : largeDown (incMid c) = 0 := by rw [incComm, hc, map_zero]
  obtain ⟨b, fills⟩ := large (incMid c) cycle
  exact ⟨backUp b, (backComm b).trans (congrArg backMid fills |>.trans (idOnSmall c))⟩

end Retract

section Cone

variable {B C D : Type*} [AddCommGroup B] [AddCommGroup C] [AddCommGroup D]
variable [Module R B] [Module R C] [Module R D]

/-- 给出插入锥点的链同伦恒等式即可填充每一条闭链。 -/
theorem ofContractingHomotopy
    (up : B →ₗ[R] C) (down : C →ₗ[R] D)
    (insertHere : C →ₗ[R] B) (insertBelow : D →ₗ[R] C)
    (identity : ∀ c, up (insertHere c) + insertBelow (down c) = c) : Fills down up := by
  intro c cycle
  exact ⟨insertHere c, by simpa [cycle] using identity c⟩

end Cone

end SantaClausChains

#print axioms SantaClausChains.glue
#print axioms SantaClausChains.retract
#print axioms SantaClausChains.ofContractingHomotopy
