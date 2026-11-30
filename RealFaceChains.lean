import FiniteFaceChains
import SixthConfiguration
import Mathlib.Tactic.Ring

/-! 实系数有向增广链。顶点全序只用于确定单纯形的符号。 -/

namespace RealFaceChains

abbrev Chain (V : Type*) := Finset V →₀ ℝ

variable {V : Type*} [LinearOrder V]

/-- 按顶点全序定向时，删除指定顶点的符号。 -/
def orient (v : V) (s : Finset V) : ℝ :=
  (-1) ^ (s.filter (· < v)).card

theorem orient_sq (v : V) (s : Finset V) : orient v s * orient v s = 1 := by
  unfold orient
  rw [← mul_pow]
  norm_num

theorem orient_insert (v u : V) (s : Finset V) (fresh : u ∉ s) :
    orient v (insert u s) = if u < v then -orient v s else orient v s := by
  unfold orient
  rw [Finset.filter_insert]
  by_cases lt : u < v
  · have filteredFresh : u ∉ s.filter (· < v) := fun h => fresh (Finset.mem_filter.mp h).1
    rw [ite_eq_left lt, ite_eq_left lt, Finset.card_insert_of_notMem filteredFresh, pow_succ]
    ring
  · rw [ite_eq_right lt, ite_eq_right lt]

theorem orient_erase (v u : V) (s : Finset V) (present : u ∈ s) :
    orient v (s.erase u) = if u < v then -orient v s else orient v s := by
  have fromInsert := orient_insert v u (s.erase u) (Finset.notMem_erase u s)
  rw [Finset.insert_erase present] at fromInsert
  by_cases lt : u < v <;> simp [lt] at fromInsert ⊢ <;> linarith

noncomputable def simplex (s : Finset V) : Chain V := Finsupp.single s 1

/-- 加权边界。所有系数为一时得到通常的有向增广边界。 -/
noncomputable def boundary (weight : V → ℝ) : Chain V →ₗ[ℝ] Chain V :=
  Finsupp.linearCombination _ fun s =>
    ∑ v ∈ s, (orient v s * weight v) • simplex (s.erase v)

@[simp] theorem boundary_simplex (weight : V → ℝ) (s : Finset V) :
    boundary weight (simplex s) =
      ∑ v ∈ s, (orient v s * weight v) • simplex (s.erase v) := by
  simp [boundary, simplex]

noncomputable def cone (v : V) : Chain V →ₗ[ℝ] Chain V :=
  Finsupp.linearCombination _ fun s => if v ∈ s then 0 else orient v s • simplex (insert v s)

@[simp] theorem cone_simplex (v : V) (s : Finset V) :
    cone v (simplex s) = if v ∈ s then 0 else orient v s • simplex (insert v s) := by
  simp [cone, simplex]

private theorem boundary_cone_simplex (weight : V → ℝ) (v : V) (s : Finset V) :
    boundary weight (cone v (simplex s)) + cone v (boundary weight (simplex s)) =
      weight v • simplex s := by
  by_cases present : v ∈ s
  · rw [cone_simplex, ite_eq_left present, map_zero, zero_add, boundary_simplex, map_sum]
    rw [Finset.sum_eq_single v]
    · rw [map_smul, cone_simplex, ite_eq_right (Finset.notMem_erase v s),
        Finset.insert_erase present, smul_smul, orient_erase v v s present, ite_eq_right (lt_irrefl v)]
      rw [show orient v s * weight v * orient v s = (orient v s * orient v s) * weight v by ring,
        orient_sq, one_mul]
    · intro u _ ne
      rw [map_smul, cone_simplex, ite_eq_left (Finset.mem_erase.mpr ⟨Ne.symm ne, present⟩),
        smul_zero]
    · exact fun absent => (absent present).elim
  · rw [cone_simplex, ite_eq_right present, map_smul, boundary_simplex, Finset.sum_insert present,
      smul_add, boundary_simplex, map_sum, Finset.smul_sum]
    have main : orient v s • ((orient v (insert v s) * weight v) • simplex ((insert v s).erase v)) =
        weight v • simplex s := by
      rw [orient_insert v v s present, ite_eq_right (lt_irrefl v), Finset.erase_insert present, smul_smul,
        ← mul_assoc, orient_sq, one_mul]
    have cancel :
        (∑ u ∈ s, orient v s • ((orient u (insert v s) * weight u) • simplex ((insert v s).erase u))) =
        -(∑ u ∈ s, cone v ((orient u s * weight u) • simplex (s.erase u))) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro u hu
      have ne : v ≠ u := fun he => present (he.symm ▸ hu)
      have fresh : v ∉ s.erase u := fun h => present (Finset.mem_of_mem_erase h)
      rw [map_smul, cone_simplex, ite_eq_right fresh, Finset.erase_insert_of_ne ne, smul_smul,
        smul_smul, ← neg_smul, orient_insert u v s present, orient_erase v u s hu]
      congr 1
      rcases lt_or_gt_of_ne ne with lt | gt
      · simp only [ite_eq_left lt, ite_eq_right (not_lt_of_ge lt.le)]
        ring
      · simp only [ite_eq_right (not_lt_of_ge gt.le), ite_eq_left gt]
        ring
    rw [main, cancel, add_assoc, neg_add_cancel, add_zero]

omit [LinearOrder V] in
theorem extendFromBasis {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f g : Chain V →ₗ[ℝ] E) (h : ∀ s, f (simplex s) = g (simplex s)) : f = g := by
  apply Finsupp.lhom_ext
  intro s x
  have scaled : Finsupp.single s x = x • simplex s := by simp [simplex]
  rw [scaled, map_smul, map_smul, h]

theorem boundary_cone (weight : V → ℝ) (v : V) (c : Chain V) :
    boundary weight (cone v c) + cone v (boundary weight c) = weight v • c := by
  have eq := extendFromBasis ((boundary weight).comp (cone v) + (cone v).comp (boundary weight))
    (weight v • LinearMap.id) (boundary_cone_simplex weight v)
  exact LinearMap.congr_fun eq c

private theorem boundary_squared_simplex (weight : V → ℝ) (s : Finset V) :
    boundary weight (boundary weight (simplex s)) = 0 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert v s fresh old =>
    have coneBasis : cone v (simplex s) = orient v s • simplex (insert v s) := by simp [fresh]
    have first := boundary_cone weight v (simplex s)
    have second := boundary_cone weight v (boundary weight (simplex s))
    rw [old, map_zero, add_zero] at second
    have key := congrArg (boundary weight) first
    rw [map_add, second, map_smul, add_eq_right] at key
    rw [coneBasis, map_smul, map_smul] at key
    exact (smul_eq_zero.mp key).resolve_left (pow_ne_zero _ (by norm_num))

/-- 双重边界为零，适用于权重为一的通常边界及谱论证的加权边界。 -/
theorem boundary_squared (weight : V → ℝ) (c : Chain V) :
    boundary weight (boundary weight c) = 0 := by
  have eq : (boundary weight).comp (boundary weight) = 0 := by
    apply extendFromBasis
    intro s
    exact boundary_squared_simplex weight s
  exact LinearMap.congr_fun eq c

/-- 以顶点权重的乘积重标每个面。正权重时，这给出加权边界和普通边界之间的链同构。 -/
noncomputable def rescale (weight : V → ℝ) : Chain V →ₗ[ℝ] Chain V :=
  Finsupp.linearCombination _ fun s => (∏ v ∈ s, weight v) • simplex s

omit [LinearOrder V] in
@[simp] theorem rescale_simplex (weight : V → ℝ) (s : Finset V) :
    rescale weight (simplex s) = (∏ v ∈ s, weight v) • simplex s := by
  simp [rescale, simplex]

theorem boundary_rescale (weight : V → ℝ) (c : Chain V) :
    boundary (fun _ => 1) (rescale weight c) = rescale weight (boundary weight c) := by
  have eq : (boundary (fun _ => 1)).comp (rescale weight) =
      (rescale weight).comp (boundary weight) := by
    apply extendFromBasis
    intro s
    simp only [LinearMap.comp_apply, rescale_simplex, map_smul, boundary_simplex, map_sum,
      mul_one, Finset.smul_sum, smul_smul]
    apply Finset.sum_congr rfl
    intro v member
    have product : weight v * (∏ x ∈ s.erase v, weight x) = ∏ x ∈ s, weight x := by
      rw [← Finset.prod_insert (Finset.notMem_erase v s), Finset.insert_erase member]
    rw [mul_assoc, product, mul_comm (orient v s)]
  exact LinearMap.congr_fun eq c

omit [LinearOrder V] in
theorem rescale_inverse (weight : V → ℝ) (nonzero : ∀ v, weight v ≠ 0) (c : Chain V) :
    rescale (fun v => (weight v)⁻¹) (rescale weight c) = c := by
  have eq : (rescale (fun v => (weight v)⁻¹)).comp (rescale weight) = LinearMap.id := by
    apply extendFromBasis
    intro s
    simp only [LinearMap.comp_apply, rescale_simplex, map_smul, smul_smul,
      ← Finset.prod_mul_distrib, mul_inv_cancel₀ (nonzero _), Finset.prod_const_one,
      one_smul, LinearMap.id_apply]
  exact LinearMap.congr_fun eq c

end RealFaceChains
