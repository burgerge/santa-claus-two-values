import RealFaceChains

namespace RealFaceChains

variable {V : Type*} [LinearOrder V]

/-- 只允许使用指定面的实系数链。 -/
def supported (faces : Set (Finset V)) : Submodule ℝ (Chain V) :=
  Finsupp.supported ℝ ℝ faces

omit [LinearOrder V] in
theorem simplex_supported {faces : Set (Finset V)} {s : Finset V} (h : s ∈ faces) :
    simplex s ∈ supported faces :=
  Finsupp.single_mem_supported _ _ h

omit [LinearOrder V] in
theorem supportAlong {Y : Type*} {source : Set (Finset V)} {target : Set (Finset Y)}
    (f : Chain V →ₗ[ℝ] Chain Y) (onFace : ∀ s ∈ source, f (simplex s) ∈ supported target)
    {c : Chain V} (inside : c ∈ supported source) : f c ∈ supported target := by
  change c ∈ (supported target).comap f
  apply (show supported source ≤ (supported target).comap f from ?_) inside
  unfold supported
  rw [Finsupp.supported_eq_span_single]
  apply Submodule.span_le.mpr
  rintro _ ⟨s, hs, rfl⟩
  exact onFace s hs

omit [LinearOrder V] in
theorem support_mono {source target : Set (Finset V)} (h : source ⊆ target) {c : Chain V}
    (inside : c ∈ supported source) : c ∈ supported target :=
  supportAlong LinearMap.id (fun _ hs => simplex_supported (h hs)) inside

theorem boundary_support (weight : V → ℝ) {source target : Set (Finset V)} {c : Chain V}
    (h : c ∈ supported source) (closed : ∀ s ∈ source, ∀ v ∈ s, s.erase v ∈ target) :
    boundary weight c ∈ supported target := by
  apply supportAlong (boundary weight) _ h
  intro s hs
  rw [boundary_simplex]
  exact Submodule.sum_mem _ fun v hv => Submodule.smul_mem _ _ (simplex_supported (closed s hs v hv))

theorem boundary_agrees (a b : V → ℝ) {source : Set (Finset V)} {c : Chain V}
    (h : c ∈ supported source) (agree : ∀ s ∈ source, ∀ v ∈ s, a v = b v) :
    boundary a c = boundary b c := by
  apply sub_eq_zero.mp
  change c ∈ LinearMap.ker (boundary a - boundary b)
  apply (show supported source ≤ LinearMap.ker (boundary a - boundary b) from ?_) h
  unfold supported
  rw [Finsupp.supported_eq_span_single]
  apply Submodule.span_le.mpr
  rintro _ ⟨s, hs, rfl⟩
  change boundary a (simplex s) - boundary b (simplex s) = 0
  apply sub_eq_zero.mpr
  rw [boundary_simplex, boundary_simplex]
  exact Finset.sum_congr rfl fun v hv => by rw [agree s hs v hv]

theorem cone_support (v : V) {source target : Set (Finset V)} {c : Chain V}
    (h : c ∈ supported source) (closed : ∀ s ∈ source, v ∉ s → insert v s ∈ target) :
    cone v c ∈ supported target := by
  apply supportAlong (cone v) _ h
  intro s hs
  rw [cone_simplex]
  split
  · exact Submodule.zero_mem _
  · exact Submodule.smul_mem _ _ (simplex_supported (closed s hs ‹_›))

omit [LinearOrder V] in
theorem rescale_support (weight : V → ℝ) {source : Set (Finset V)} {c : Chain V}
    (h : c ∈ supported source) : rescale weight c ∈ supported source := by
  apply supportAlong (rescale weight) _ h
  intro s hs
  rw [rescale_simplex]
  exact Submodule.smul_mem _ _ (simplex_supported hs)

theorem fillCone {source target : Set (Finset V)} {c : Chain V}
    (h : c ∈ supported source) (cycle : boundary (fun _ => 1) c = 0) (v : V)
    (closed : ∀ s ∈ source, v ∉ s → insert v s ∈ target) :
    ∃ filler ∈ supported target, boundary (fun _ => 1) filler = c :=
  ⟨cone v c, cone_support v h closed, by simpa [cycle] using boundary_cone (fun _ => 1) v c⟩

theorem boundary_add (a b : V → ℝ) (c : Chain V) :
    boundary (fun v => a v + b v) c = boundary a c + boundary b c := by
  have eq : boundary (fun v => a v + b v) = boundary a + boundary b := by
    apply extendFromBasis
    intro s
    simp [boundary_simplex, mul_add, add_smul, Finset.sum_add_distrib]
  exact LinearMap.congr_fun eq c

/-- 两个加权边界满足反交换。特别地可抽取含某一顶点或某条边的相对链。 -/
theorem boundary_anticommute (a b : V → ℝ) (c : Chain V) :
    boundary a (boundary b c) + boundary b (boundary a c) = 0 := by
  have h := boundary_squared (fun v => a v + b v) c
  rw [boundary_add, boundary_add, map_add, map_add, boundary_squared, boundary_squared,
    zero_add, add_zero] at h
  exact h

/-- 抽取含一个固定顶点的部分，再按有向符号删除该顶点。 -/
noncomputable def stripVertex (v : V) : Chain V →ₗ[ℝ] Chain V :=
  boundary (fun u => if u = v then 1 else 0)

@[simp] theorem stripVertex_simplex (v : V) (s : Finset V) :
    stripVertex v (simplex s) =
      if v ∈ s then orient v s • simplex (s.erase v) else 0 := by
  rw [stripVertex, boundary_simplex]
  by_cases mem : v ∈ s
  · rw [ite_eq_left mem, Finset.sum_eq_single v]
    · simp
    · intro u _ ne
      simp [ne]
    · exact fun absent => (absent mem).elim
  · rw [ite_eq_right mem]
    apply Finset.sum_eq_zero
    intro u hu
    have ne : u ≠ v := fun eq => mem (eq ▸ hu)
    simp [ne]

theorem stripVertex_anticommute (v : V) (c : Chain V) :
    stripVertex v (boundary (fun _ => 1) c) = -boundary (fun _ => 1) (stripVertex v c) := by
  apply eq_neg_of_add_eq_zero_left
  exact boundary_anticommute (fun u => if u = v then 1 else 0) (fun _ => 1) c

end RealFaceChains
