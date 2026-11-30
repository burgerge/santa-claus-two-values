import RealConflictEnergy
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.Real.Sqrt

namespace RealFaceChains

open scoped RealInnerProductSpace

variable {V G : Type*} [Fintype V] [LinearOrder V] [Fintype G] [DecidableEq G]

private noncomputable def coords : Chain V ≃ₗ[ℝ] EuclideanSpace ℝ (Finset V) :=
  (Finsupp.linearEquivFunOnFinite ℝ ℝ (Finset V)).trans
    (WithLp.linearEquiv 2 ℝ (Finset V → ℝ)).symm

omit [LinearOrder V] in
private theorem dot_coords (c d : Chain V) :
    ⟪coords c, coords d⟫ = dot d c := by
  rw [PiLp.inner_apply, dot_sum]
  exact Finset.sum_congr rfl fun _ _ => by
    simp [coords, mul_comm]

/-- 对原物品冲突图，用真实容量限制高维同调。这里用严格质量界，避免端点取整。 -/
theorem fillsFromWeightedRowsOn (active : Set V) (items : V → Finset G) (a : V → ℝ)
    (k rank : ℕ) (adj : V → V → Prop) [DecidableRel adj]
    (sym : ∀ ⦃u v⦄, adj u v → adj v u) (loopless : ∀ u, ¬adj u u)
    (conflict : ∀ u v, adj u v → (items u ∩ items v).Nonempty)
    (size : ∀ u, (items u).card ≤ rank)
    (cap : ∀ g, (∑ v, if g ∈ items v then (a v)^2 else 0) ≤ 1)
    (nonzero : ∀ v ∈ active, a v ≠ 0) (outsideZero : ∀ v ∉ active, a v = 0)
    (mass : (rank : ℝ) * ((k : ℝ) + 1) < ∑ v, a v ^ 2) :
    FillsAt active adj (k + 1) := by
  classical
  let low := degreeFaces active adj (k + 1)
  let high := degreeFaces active adj (k + 2)
  let image := (supported high).map ((coords (V := V)).toLinearMap.comp (boundary a))
  have weighted (c : Chain V) (hc : c ∈ supported low) (cycle : boundary a c = 0) :
      ∃ y ∈ supported high, boundary a y = c := by
    obtain ⟨b, hb, z, hz, splitC⟩ := image.exists_add_mem_mem_orthogonal (coords c)
    obtain ⟨y, hy, mapped⟩ := hb
    have imageY : coords (boundary a y) = b := mapped
    let rest := c - boundary a y
    have restCoords : coords rest = z := by
      rw [show rest = c - boundary a y by rfl, map_sub, splitC, imageY, add_sub_cancel_left]
    have closed : rest ∈ supported low := by
      apply Submodule.sub_mem _ hc
      apply boundary_support _ hy
      intro s hs v hv
      refine ⟨?_, ?_⟩
      · have count : s.card = k + 2 := hs.1
        rw [Finset.card_erase_of_mem hv, count]
        omega
      · exact ⟨fun u hu => hs.2.1 u (Finset.mem_of_mem_erase hu), fun u hu w hw =>
          hs.2.2 u (Finset.mem_of_mem_erase hu) w (Finset.mem_of_mem_erase hw)⟩
    have supportedRest :
        ∀ s, rest s ≠ 0 → s.card = k + 1 ∧ independent active adj s :=
      fun s hs => (Finsupp.mem_supported ℝ rest).mp closed (Finsupp.mem_support_iff.mpr hs)
    have coclosed (s : Finset V) (ind : independent Set.univ adj s) :
        coboundary a rest s = 0 := by
      by_cases wanted : s ∈ high
      · have hface : s ∈ high := wanted
        have inImage : coords (boundary a (simplex s)) ∈ image :=
          ⟨simplex s, simplex_supported hface, rfl⟩
        have ortho := Submodule.inner_right_of_mem_orthogonal inImage hz
        rw [← restCoords, dot_coords, boundary_adjoint,
          dot_comm (coboundary a rest) (simplex s), dot_simplex] at ortho
        exact ortho
      · rw [coboundary_coefficient]
        apply Finset.sum_eq_zero
        intro v hv
        by_cases hvActive : v ∈ active
        swap
        · rw [outsideZero v hvActive, zero_mul, zero_mul]
        have vanish : rest (s.erase v) = 0 := by
          by_contra ne
          obtain ⟨h, indErase⟩ := supportedRest _ ne
          rw [Finset.card_erase_of_mem hv] at h
          apply wanted
          refine ⟨by omega, ?_, ind.2⟩
          intro u hu
          by_cases eq : u = v
          · exact eq.symm ▸ hvActive
          · exact indErase.1 u (Finset.mem_erase.mpr ⟨eq, hu⟩)
        rw [vanish, mul_zero]
    have restCycle : boundary a rest = 0 := by simp [rest, cycle, boundary_squared]
    have eqEnergy := full_energy a rest
    rw [restCycle] at eqEnergy
    simp only [map_zero, zero_add] at eqEnergy
    have upper := energyOutside items a rest k rank adj sym loopless conflict size cap
      (fun s hs => ⟨(supportedRest s hs).1, fun _ _ => Set.mem_univ _, (supportedRest s hs).2.2⟩)
      coclosed
    have norm : dot rest rest = ∑ s ∈ ofSize (k + 1), rest s ^ 2 := by
      rw [dot_sum]
      simp only [← pow_two]
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro s _ out
      have vanish : rest s = 0 := by
        by_contra ne
        exact out (mem_ofSize.mpr (supportedRest s ne).1)
      simp [vanish]
    have restZero : rest = 0 := by
      by_contra hn
      have hpos : 0 < dot rest rest := by
        obtain ⟨s, hs⟩ : ∃ s, rest s ≠ 0 := by
          by_contra! contra
          apply hn
          ext s
          exact contra s
        rw [dot_sum]
        apply lt_of_lt_of_le (mul_self_pos.mpr hs)
        exact Finset.single_le_sum (fun s _ => mul_self_nonneg (rest s)) (Finset.mem_univ s)
      rw [← norm, eqEnergy] at upper
      exact (not_lt_of_ge upper) (mul_lt_mul_of_pos_right mass hpos)
    exact ⟨y, hy, (sub_eq_zero.mp restZero).symm⟩
  intro c hc cyc
  let unitOutside (v : V) := if v ∈ active then a v else 1
  have nz (v : V) : unitOutside v ≠ 0 := by
    by_cases h : v ∈ active
    · simpa [unitOutside, h] using nonzero v h
    · simp [unitOutside, h]
  let inv (v : V) := (unitOutside v)⁻¹
  have inverse (z : Chain V) : rescale unitOutside (rescale inv z) = z := by
    simpa [inv] using rescale_inverse inv (fun v => inv_ne_zero (nz v)) z
  have same (i : ℕ) {z : Chain V} (hz : z ∈ supported (degreeFaces active adj i)) :
      boundary a z = boundary unitOutside z :=
    boundary_agrees _ _ hz fun _ hs v hv => by simp [unitOutside, hs.2.1 v hv]
  have commute := boundary_rescale unitOutside (rescale inv c)
  rw [inverse, cyc] at commute
  have injective : Function.Injective (rescale unitOutside) :=
    Function.LeftInverse.injective (rescale_inverse unitOutside nz)
  have cycleRescaled : boundary a (rescale inv c) = 0 := by
    rw [same _ (rescale_support inv hc)]
    apply injective
    simpa using commute.symm
  obtain ⟨y, hy, yy⟩ := weighted _ (rescale_support inv hc) cycleRescaled
  exact ⟨rescale unitOutside y, rescale_support unitOutside hy,
    by rw [boundary_rescale, ← same _ hy, yy, inverse]⟩

theorem fillsFromWeightedRows (items : V → Finset G) (a : V → ℝ)
    (k rank : ℕ) (adj : V → V → Prop) [DecidableRel adj]
    (sym : ∀ ⦃u v⦄, adj u v → adj v u) (loopless : ∀ u, ¬adj u u)
    (conflict : ∀ u v, adj u v → (items u ∩ items v).Nonempty)
    (size : ∀ u, (items u).card ≤ rank)
    (cap : ∀ g, (∑ v, if g ∈ items v then (a v)^2 else 0) ≤ 1)
    (nonzero : ∀ v, a v ≠ 0)
    (mass : (rank : ℝ) * ((k : ℝ) + 1) < ∑ v, a v ^ 2) :
    FillsAt Set.univ adj (k + 1) :=
  fillsFromWeightedRowsOn Set.univ items a k rank adj sym loopless conflict size cap
    (fun v _ => nonzero v) (fun v h => (h (Set.mem_univ v)).elim) mass

/-- 候选顶点可有零权重。利用严格松弛把有限分数包装稍微向正权重移动。 -/
theorem fillsFromPackingOn (active : Set V) (items : V → Finset G) (weight : V → ℝ)
    (k rank : ℕ) (adj : V → V → Prop) [DecidableRel adj]
    (sym : ∀ ⦃u v⦄, adj u v → adj v u) (loopless : ∀ u, ¬adj u u)
    (conflict : ∀ u v, adj u v → (items u ∩ items v).Nonempty)
    (size : ∀ u, (items u).card ≤ rank) (nonneg : ∀ v, 0 ≤ weight v)
    (outsideZero : ∀ v ∉ active, weight v = 0)
    (cap : ∀ g, (∑ v, if g ∈ items v then weight v else 0) ≤ 1)
    (mass : (rank : ℝ) * ((k : ℝ) + 1) < ∑ v, weight v) :
    FillsAt active adj (k + 1) := by
  classical
  let total := ∑ v, weight v
  let limit := (rank : ℝ) * ((k : ℝ) + 1)
  let δ := (total - limit) / (2 * (total + 1))
  let eps := δ / ((Fintype.card V : ℝ) + 1)
  let positiveWeight (v : V) := (1 - δ) * weight v + if v ∈ active then eps else 0
  have totalNonneg : 0 ≤ total := Finset.sum_nonneg fun v _ => nonneg v
  have limitNonneg : 0 ≤ limit := by dsimp [limit]; positivity
  have slack : limit < total := mass
  have denominator : 0 < 2 * (total + 1) := by linarith
  have deltaPos : 0 < δ := div_pos (sub_pos.mpr slack) denominator
  have deltaSmall : δ < 1 := (div_lt_iff₀ denominator).2 (by linarith)
  have corrected : δ * (2 * (total + 1)) = total - limit := div_mul_cancel₀ _ denominator.ne'
  have massMargin : limit < (1 - δ) * total := by nlinarith only [corrected, deltaPos, slack]
  have epsPos : 0 < eps := div_pos deltaPos (by positivity)
  have positive (v : V) (hv : v ∈ active) : 0 < positiveWeight v := by
    simpa [positiveWeight, hv] using
      add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr deltaSmall.le) (nonneg v)) epsPos
  have weaklyPositive (v : V) : 0 ≤ positiveWeight v := by
    by_cases hv : v ∈ active
    · exact (positive v hv).le
    · simp [positiveWeight, hv, outsideZero v hv]
  let a (v : V) := √(positiveWeight v)
  have weights (v : V) : (a v)^2 = positiveWeight v :=
    Real.sq_sqrt (weaklyPositive v)
  have epsBudget : (Fintype.card V : ℝ) * eps ≤ δ := by
    have identity : eps * ((Fintype.card V : ℝ) + 1) = δ :=
      div_mul_cancel₀ _ (by positivity)
    nlinarith only [identity, epsPos]
  apply fillsFromWeightedRowsOn active items a k rank adj sym loopless conflict size
  · intro g
    simp_rw [weights]
    have h :
        (∑ v, if g ∈ items v then positiveWeight v else 0) ≤
          (1 - δ) * (∑ v, if g ∈ items v then weight v else 0) +
            (Fintype.card V : ℝ) * eps := by
      have uniform : (∑ _v : V, eps) = (Fintype.card V : ℝ) * eps := by simp
      rw [Finset.mul_sum, ← uniform, ← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro v _
      by_cases mem : g ∈ items v
      · by_cases live : v ∈ active <;> simp [positiveWeight, mem, live, epsPos.le]
      · simp [mem, epsPos.le]
    have priced := mul_le_mul_of_nonneg_left (cap g) (sub_nonneg.mpr deltaSmall.le)
    linarith
  · intro v hv
    exact (Real.sqrt_pos.2 (positive v hv)).ne'
  · intro v hv
    simp [a, positiveWeight, hv, outsideZero v hv]
  · simp_rw [weights]
    apply lt_of_lt_of_le massMargin
    unfold positiveWeight total
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun v _ => le_add_of_nonneg_right (by split <;> simp [epsPos.le])

theorem fillsFromPacking (items : V → Finset G) (weight : V → ℝ)
    (k rank : ℕ) (adj : V → V → Prop) [DecidableRel adj]
    (sym : ∀ ⦃u v⦄, adj u v → adj v u) (loopless : ∀ u, ¬adj u u)
    (conflict : ∀ u v, adj u v → (items u ∩ items v).Nonempty)
    (size : ∀ u, (items u).card ≤ rank) (nonneg : ∀ v, 0 ≤ weight v)
    (cap : ∀ g, (∑ v, if g ∈ items v then weight v else 0) ≤ 1)
    (mass : (rank : ℝ) * ((k : ℝ) + 1) < ∑ v, weight v) :
    FillsAt Set.univ adj (k + 1) :=
  fillsFromPackingOn Set.univ items weight k rank adj sym loopless conflict size nonneg
    (fun v h => (h (Set.mem_univ v)).elim) cap mass

/-- 正总质量保证至少存在一个活跃顶点，因此空面也能填充。 -/
theorem fillsZeroFromPositiveMass (active : Set V) (adj : V → V → Prop)
    (loopless : ∀ u, ¬adj u u) (weight : V → ℝ)
    (positive : 0 < ∑ v, weight v) (live : ∀ v, 0 < weight v → v ∈ active) :
    FillsAt active adj 0 := by
  have existsPositive : ∃ v, 0 < weight v := by
    by_contra! no
    exact (not_lt_of_ge (Finset.sum_nonpos fun v _ => no v)) positive
  obtain ⟨v, hv⟩ := existsPositive
  intro c hc cycle
  apply fillCone hc cycle v
  intro s hs _
  have empty : s = ∅ := Finset.card_eq_zero.mp hs.1
  subst s
  refine ⟨by simp, ?_, ?_⟩
  · intro u hu
    have eq : u = v := by simpa using hu
    exact eq.symm ▸ live v hv
  · intro u hu w hw
    have eu : u = v := by simpa using hu
    have ew : w = v := by simpa using hw
    rw [eu, ew]
    exact loopless v

end RealFaceChains
