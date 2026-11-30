import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Module
import Mathlib.Data.Finset.Card

namespace SantaClausChains

open scoped BigOperators

/-- 以特征二作系数。原论文手稿中的配对归纳对所有域都适用。 -/
abbrev FaceChain (V : Type*) := Finset V →₀ ZMod 2

variable {V : Type*} [DecidableEq V]

noncomputable def simplex (s : Finset V) : FaceChain V := Finsupp.single s 1

/-- 一个面每删去一个顶点给出一项。空面的边界为零。 -/
noncomputable def boundary : FaceChain V →ₗ[ZMod 2] FaceChain V :=
  Finsupp.linearCombination _ fun s => ∑ v ∈ s, simplex (s.erase v)

@[simp] theorem boundary_simplex (s : Finset V) :
    boundary (simplex s) = ∑ v ∈ s, simplex (s.erase v) := by
  simp [boundary, simplex]

/-- 添加锥点。含锥点的面映到零，避免重复顶点。 -/
noncomputable def cone (v : V) : FaceChain V →ₗ[ZMod 2] FaceChain V :=
  Finsupp.linearCombination _ fun s => if v ∈ s then 0 else simplex (insert v s)

@[simp] theorem cone_simplex (v : V) (s : Finset V) :
    cone v (simplex s) = if v ∈ s then 0 else simplex (insert v s) := by
  simp [cone, simplex]

omit [DecidableEq V] in
private theorem addSame (c : FaceChain V) : c + c = 0 := by
  ext s
  exact CharTwo.add_self_eq_zero (c s)

/-- 在基元素上验证锥点的收缩同伦，含空面。 -/
theorem boundary_cone_simplex (v : V) (s : Finset V) :
    boundary (cone v (simplex s)) + cone v (boundary (simplex s)) = simplex s := by
  by_cases present : v ∈ s
  · rw [cone_simplex, ite_eq_left present, map_zero, zero_add, boundary_simplex, map_sum]
    rw [Finset.sum_eq_single v]
    · simp [Finset.insert_erase present]
    · intro x hx ne
      rw [cone_simplex, ite_eq_left (Finset.mem_erase.mpr ⟨Ne.symm ne, present⟩)]
    · exact fun absent => (absent present).elim
  · have fresh (x : V) : v ∉ s.erase x := fun h => present (Finset.mem_of_mem_erase h)
    rw [cone_simplex, ite_eq_right present, boundary_simplex, boundary_simplex, map_sum,
      Finset.sum_insert present]
    have parts : (∑ x ∈ s, simplex ((insert v s).erase x)) =
        ∑ x ∈ s, cone v (simplex (s.erase x)) := by
      apply Finset.sum_congr rfl
      intro x hx
      have ne : x ≠ v := fun eq => present (eq ▸ hx)
      rw [cone_simplex, ite_eq_right (fresh x), Finset.erase_insert_of_ne (Ne.symm ne)]
    rw [parts]
    simp only [Finset.erase_insert present, add_assoc, addSame, add_zero]

omit [DecidableEq V] in
theorem basis_to_all {W : Type*} [AddCommGroup W] [Module (ZMod 2) W]
    (left right : FaceChain V →ₗ[ZMod 2] W)
    (basis : ∀ s, left (simplex s) = right (simplex s)) : left = right := by
  apply Finsupp.lhom_ext
  intro s r
  have scaled : Finsupp.single s r = r • simplex s := by simp [simplex]
  rw [scaled, map_smul, map_smul, basis]

/-- 锥点同伦是线性的，因此适用于每一条有限链。 -/
theorem boundary_cone (v : V) (c : FaceChain V) :
    boundary (cone v c) + cone v (boundary c) = c := by
  have eq := basis_to_all ((boundary.comp (cone v)) + (cone v).comp boundary)
    LinearMap.id (boundary_cone_simplex v)
  exact LinearMap.congr_fun eq c

private theorem boundary_squared_simplex (s : Finset V) :
    boundary (boundary (simplex s)) = 0 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert v s fresh old =>
    have insertBasis : cone v (simplex s) = simplex (insert v s) := by simp [fresh]
    have one := boundary_cone v (simplex s)
    have two := boundary_cone v (boundary (simplex s))
    rw [old, map_zero, add_zero] at two
    have diff : boundary (cone v (simplex s)) = simplex s + cone v (boundary (simplex s)) := by
      have other := congrArg (fun z => z + cone v (boundary (simplex s))) one
      simpa only [add_assoc, addSame, add_zero] using other
    rw [← insertBasis, diff, map_add, two, addSame]

/-- 双重边界为零，包括零维到空面的增广边界。 -/
theorem boundary_squared (c : FaceChain V) : boundary (boundary c) = 0 := by
  have eq : (boundary (V := V)).comp boundary = 0 := by
    apply basis_to_all
    intro s
    simpa only [LinearMap.comp_apply, LinearMap.zero_apply] using boundary_squared_simplex s
  change boundary (boundary c) = (0 : FaceChain V →ₗ[ZMod 2] FaceChain V) c
  exact LinearMap.congr_fun eq c

/-- 链只使用满足指定条件的面。条件可同时限制维度、复形和颜色。 -/
def supported (faces : Set (Finset V)) : Submodule (ZMod 2) (FaceChain V) :=
  Finsupp.supported (ZMod 2) (ZMod 2) faces

omit [DecidableEq V] in
theorem simplex_supported {faces : Set (Finset V)} {s : Finset V} (h : s ∈ faces) :
    simplex s ∈ supported faces :=
  Finsupp.single_mem_supported _ _ h

omit [DecidableEq V] in
theorem supportAlong {W : Type*} {faces : Set (Finset V)} {target : Set (Finset W)}
    (mapChain : FaceChain V →ₗ[ZMod 2] FaceChain W)
    (each : ∀ s ∈ faces, mapChain (simplex s) ∈ supported target)
    {chain : FaceChain V} (h : chain ∈ supported faces) :
    mapChain chain ∈ supported target := by
  change chain ∈ (supported target).comap mapChain
  apply (show supported faces ≤ (supported target).comap mapChain from ?_) h
  unfold supported
  rw [Finsupp.supported_eq_span_single]
  apply Submodule.span_le.mpr
  rintro _ ⟨s, hs, rfl⟩
  exact each s hs

/-- 若每一次合法删点都落在目标面集合，边界链也只支撑在目标集合。 -/
theorem boundary_support {faces target : Set (Finset V)} {c : FaceChain V}
    (h : c ∈ supported faces)
    (closed : ∀ s ∈ faces, ∀ v ∈ s, s.erase v ∈ target) :
    boundary c ∈ supported target := by
  apply supportAlong boundary _ h
  intro s hs
  rw [boundary_simplex]
  exact Submodule.sum_mem _ fun v hv => simplex_supported (closed s hs v hv)

/-- 对实际复形中的锥，填充所用的链可留在指定维度的真实面内。 -/
theorem fillCone {faces target : Set (Finset V)} {c : FaceChain V}
    (h : c ∈ supported faces) (cycle : boundary c = 0) (v : V)
    (inserted : ∀ s ∈ faces, v ∉ s → insert v s ∈ target) :
    ∃ filler ∈ supported target, boundary filler = c := by
  refine ⟨cone v c, ?_, ?_⟩
  · apply supportAlong (cone v) _ h
    intro s hs
    rw [cone_simplex]
    split_ifs with inside
    · exact Submodule.zero_mem _
    · exact simplex_supported (inserted s hs inside)
  · simpa [cycle] using boundary_cone v c

end SantaClausChains

#print axioms SantaClausChains.boundary_cone
#print axioms SantaClausChains.boundary_squared
#print axioms SantaClausChains.fillCone
