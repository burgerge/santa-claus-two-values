import RealFaceSupport
import Mathlib.Algebra.Module.BigOperators

namespace RealFaceChains

variable {V : Type*} [Fintype V] [LinearOrder V]

/-- 取所有有限面的单纯链作正交标准基。 -/
noncomputable def dot (d : Chain V) : Chain V →ₗ[ℝ] ℝ :=
  Finsupp.linearCombination ℝ fun s => d s

omit [LinearOrder V] in
theorem dot_sum (c d : Chain V) : dot d c = ∑ s, c s * d s := by
  classical
  unfold dot
  rw [Finsupp.linearCombination_apply]
  change (c.sum fun s z => z * d s) = ∑ s, c s * d s
  exact Finsupp.sum_fintype c _ fun _ => zero_mul _

omit [LinearOrder V] in
theorem dot_comm (c d : Chain V) : dot d c = dot c d := by
  simp only [dot_sum, mul_comm]

omit [Fintype V] [LinearOrder V] in
@[simp] theorem dot_simplex (d : Chain V) (s : Finset V) : dot d (simplex s) = d s := by
  simp [dot, simplex]

omit [Fintype V] [LinearOrder V] in
@[simp] theorem dot_single (d : Chain V) (s : Finset V) (z : ℝ) :
    dot d (Finsupp.single s z) = z * d s := by
  simp [dot]

/-- 加权余边界是全单纯形各加点算子的加权和。 -/
noncomputable def coboundary (a : V → ℝ) : Chain V →ₗ[ℝ] Chain V :=
  ∑ v, a v • cone v

theorem coboundary_apply (a : V → ℝ) (c : Chain V) :
    coboundary a c = ∑ v, a v • cone v c := by
  simp [coboundary, LinearMap.sum_apply]

private theorem adjoint_on_basis (a : V → ℝ) (s t : Finset V) :
    dot (simplex t) (boundary a (simplex s)) =
      dot (simplex s) (coboundary a (simplex t)) := by
  classical
  rw [boundary_simplex, coboundary_apply, map_sum, map_sum]
  have widen (f : V → ℝ) : (∑ v ∈ s, f v) = ∑ v, if v ∈ s then f v else 0 := by
    rw [← Finset.sum_filter]
    simp
  rw [widen]
  apply Finset.sum_congr rfl
  intro v _
  simp only [map_smul, dot_simplex, smul_eq_mul, cone_simplex]
  by_cases vs : v ∈ s
  · by_cases vt : v ∈ t
    · have different : s.erase v ≠ t := fun eq => Finset.notMem_erase v s (eq.symm ▸ vt)
      simp [vs, vt, simplex, Finsupp.single_eq_of_ne different]
    · have agree : s.erase v = t ↔ insert v t = s := by
        constructor
        · intro eq
          rw [← eq, Finset.insert_erase vs]
        · intro eq
          rw [← eq, Finset.erase_insert vt]
      by_cases eq : s.erase v = t
      · have ins := agree.mp eq
        have orientation : orient v s = orient v t := by
          rw [← ins, orient_insert v v t vt, ite_eq_right (lt_irrefl _)]
        simp [vs, vt, simplex, eq, ins, orientation, mul_comm]
      · have nins : insert v t ≠ s := mt agree.mpr eq
        simp [vs, vt, simplex, Finsupp.single_eq_of_ne eq, Finsupp.single_eq_of_ne nins]
  · by_cases vt : v ∈ t
    · simp [vs, vt]
    · have different : insert v t ≠ s := fun eq => vs (eq ▸ Finset.mem_insert_self v t)
      simp [vs, vt, simplex, Finsupp.single_eq_of_ne different]

theorem boundary_adjoint (a : V → ℝ) (c d : Chain V) :
    dot d (boundary a c) = dot c (coboundary a d) := by
  have first (s : Finset V) : dot d (boundary a (simplex s)) =
      dot (simplex s) (coboundary a d) := by
    rw [dot_comm (boundary a (simplex s)) d]
    have eq : (dot (boundary a (simplex s))) =
        (dot (simplex s)).comp (coboundary a) := by
      apply extendFromBasis
      intro t
      rw [dot_comm (simplex t) (boundary a (simplex s)), LinearMap.comp_apply]
      exact adjoint_on_basis a s t
    exact LinearMap.congr_fun eq d
  have eq : (dot d).comp (boundary a) = dot (coboundary a d) := by
    apply extendFromBasis
    intro s
    rw [LinearMap.comp_apply]
    exact (first s).trans (dot_comm (coboundary a d) (simplex s))
  calc
    dot d (boundary a c) = dot (coboundary a d) c := LinearMap.congr_fun eq c
    _ = dot c (coboundary a d) := dot_comm c (coboundary a d)

theorem weighted_homotopy (a : V → ℝ) (c : Chain V) :
    boundary a (coboundary a c) + coboundary a (boundary a c) =
      (∑ v, a v ^ 2) • c := by
  rw [coboundary_apply, coboundary_apply, map_sum, ← Finset.sum_add_distrib, Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro v _
  rw [map_smul, ← smul_add, boundary_cone, smul_smul, pow_two]

theorem full_energy (a : V → ℝ) (c : Chain V) :
    dot (boundary a c) (boundary a c) + dot (coboundary a c) (coboundary a c) =
      (∑ v, a v ^ 2) * dot c c := by
  calc
    _ = dot c (coboundary a (boundary a c)) + dot c (boundary a (coboundary a c)) := by
      rw [boundary_adjoint a c (boundary a c), boundary_adjoint a (coboundary a c) c]
    _ = dot c (boundary a (coboundary a c) + coboundary a (boundary a c)) := by
      rw [map_add, add_comm]
    _ = _ := by rw [weighted_homotopy, map_smul, smul_eq_mul]

theorem cone_coefficient (v : V) (c : Chain V) (s : Finset V) :
    cone v c s = if v ∈ s then orient v s * c (s.erase v) else 0 := by
  have singletonCone : coboundary (fun u : V => if u = v then 1 else 0) c = cone v c := by
    rw [coboundary_apply, Finset.sum_eq_single v]
    · simp
    · intro u _ different
      simp [different]
    · simp
  have h := boundary_adjoint (fun u : V => if u = v then 1 else 0) (simplex s) c
  change dot c (stripVertex v (simplex s)) =
    dot (simplex s) (coboundary (fun u : V => if u = v then 1 else 0) c) at h
  rw [singletonCone, dot_comm (cone v c) (simplex s), dot_simplex, stripVertex_simplex] at h
  rw [← h]
  split <;> simp

/-- 余边界求值，只有删去某个顶点以后得到的面系数会贡献。 -/
theorem coboundary_coefficient (a : V → ℝ) (c : Chain V) (s : Finset V) :
    coboundary a c s = ∑ v ∈ s, a v * orient v s * c (s.erase v) := by
  rw [coboundary_apply]
  change (Finsupp.lapply s : Chain V →ₗ[ℝ] ℝ) (∑ v, a v • cone v c) = _
  rw [map_sum]
  simp_rw [Finsupp.lapply_apply, Finsupp.smul_apply, cone_coefficient, smul_eq_mul,
    mul_ite, mul_zero]
  rw [← Finset.sum_filter]
  simp [mul_assoc]

end RealFaceChains
