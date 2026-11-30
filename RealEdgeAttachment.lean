import RealFaceSupport

namespace RealFaceChains

variable {V : Type*} [LinearOrder V]

/-- 抽取同时含两个端点的相对链。两次反交换使其与边界交换。 -/
noncomputable def stripEdge (a b : V) : Chain V →ₗ[ℝ] Chain V :=
  (stripVertex b).comp (stripVertex a)

noncomputable def insertEdge (a b : V) : Chain V →ₗ[ℝ] Chain V :=
  (cone a).comp (cone b)

theorem stripEdge_boundary (a b : V) (c : Chain V) :
    stripEdge a b (boundary (fun _ => 1) c) =
      boundary (fun _ => 1) (stripEdge a b c) := by
  simp only [stripEdge, LinearMap.comp_apply, stripVertex_anticommute, map_neg, neg_neg]

private theorem strip_cone (v : V) (s : Finset V) (fresh : v ∉ s) :
    stripVertex v (cone v (simplex s)) = simplex s := by
  rw [cone_simplex, ite_eq_right fresh, map_smul, stripVertex_simplex,
    ite_eq_left (Finset.mem_insert_self v s), orient_insert v v s fresh,
    ite_eq_right (lt_irrefl v), Finset.erase_insert fresh, smul_smul, orient_sq, one_smul]

private theorem cone_strip (v : V) (s : Finset V) (member : v ∈ s) :
    cone v (stripVertex v (simplex s)) = simplex s := by
  rw [stripVertex_simplex, ite_eq_left member, map_smul, cone_simplex,
    ite_eq_right (Finset.notMem_erase v s), orient_erase v v s member,
    ite_eq_right (lt_irrefl v), Finset.insert_erase member, smul_smul, orient_sq, one_smul]

private theorem insertFace (a b : V) {s : Finset V} {target : Set (Finset V)}
    (fa : a ∉ s) (fb : b ∉ s) (ab : a ≠ b) (h : insert a (insert b s) ∈ target) :
    insertEdge a b (simplex s) ∈ supported target := by
  have aFresh : a ∉ insert b s := by simp [ab, fa]
  simp only [insertEdge, LinearMap.comp_apply, cone_simplex, ite_eq_right fb,
    map_smul, ite_eq_right aFresh]
  exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (simplex_supported h))

private theorem stripFace (a b : V) {s : Finset V} {target : Set (Finset V)}
    (h : a ∈ s → b ∈ s → (s.erase a).erase b ∈ target) :
    stripEdge a b (simplex s) ∈ supported target := by
  simp only [stripEdge, LinearMap.comp_apply, stripVertex_simplex]
  split
  next ha =>
    rw [map_smul, stripVertex_simplex]
    split
    next hb =>
      exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _
        (simplex_supported (h ha (Finset.mem_of_mem_erase hb))))
    next => simp
  next => simp

private theorem strip_insert_identity (a b : V) (ab : a ≠ b)
    {link : Set (Finset V)} (fresh : ∀ s ∈ link, a ∉ s ∧ b ∉ s)
    {c : Chain V} (inside : c ∈ supported link) :
    stripEdge a b (insertEdge a b c) = c := by
  let f := (stripEdge a b).comp (insertEdge a b) - (LinearMap.id : Chain V →ₗ[ℝ] Chain V)
  apply sub_eq_zero.mp
  change c ∈ LinearMap.ker f
  apply (show supported link ≤ LinearMap.ker f from ?_) inside
  unfold supported
  rw [Finsupp.supported_eq_span_single]
  apply Submodule.span_le.mpr
  rintro _ ⟨s, hs, rfl⟩
  obtain ⟨fa, fb⟩ := fresh s hs
  have aFresh : a ∉ insert b s := by simp [ab, fa]
  change stripVertex b (stripVertex a (cone a (cone b (simplex s)))) - simplex s = 0
  have expand : cone b (simplex s) = orient b s • simplex (insert b s) := by simp [fb]
  rw [expand, map_smul, map_smul, strip_cone a _ aFresh, ← expand, strip_cone b _ fb, sub_self]

private theorem discard_edge (a b : V) (ab : a ≠ b)
    {faces : Set (Finset V)} {c : Chain V} (inside : c ∈ supported faces) :
    c - insertEdge a b (stripEdge a b c) ∈
      supported {s | s ∈ faces ∧ (a ∉ s ∨ b ∉ s)} := by
  let f := (LinearMap.id : Chain V →ₗ[ℝ] Chain V) - (insertEdge a b).comp (stripEdge a b)
  change f c ∈ _
  apply supportAlong f _ inside
  intro s hs
  change simplex s - cone a (cone b (stripVertex b (stripVertex a (simplex s)))) ∈ _
  by_cases ha : a ∈ s
  · by_cases hb : b ∈ s
    · have remains : b ∈ s.erase a := Finset.mem_erase.mpr ⟨Ne.symm ab, hb⟩
      have expand : stripVertex a (simplex s) = orient a s • simplex (s.erase a) := by simp [ha]
      rw [expand, map_smul, map_smul, cone_strip b _ remains, ← expand, cone_strip a _ ha, sub_self]
      exact Submodule.zero_mem _
    · have absent : b ∉ s.erase a := fun h => hb (Finset.mem_of_mem_erase h)
      rw [stripVertex_simplex, ite_eq_left ha, map_smul, stripVertex_simplex,
        ite_eq_right absent, smul_zero, map_zero, map_zero, sub_zero]
      exact simplex_supported ⟨hs, Or.inr hb⟩
  · rw [stripVertex_simplex, ite_eq_right ha, map_zero, map_zero, map_zero, sub_zero]
    exact simplex_supported ⟨hs, Or.inl ha⟩

/-- 新添边所产生的相对链先在链接中填充，再用旧复形填充剩余部分。 -/
theorem fillEdgeAttachment (a b : V) (ab : a ≠ b)
    (faces oldFillers linkCycles linkFillers newFillers : Set (Finset V))
    (extract : ∀ s ∈ faces, a ∈ s → b ∈ s → (s.erase a).erase b ∈ linkCycles)
    (linkFresh : ∀ s ∈ linkFillers, a ∉ s ∧ b ∉ s)
    (linkEnters : ∀ s ∈ linkFillers, insert a (insert b s) ∈ newFillers)
    (oldEnters : oldFillers ⊆ newFillers)
    (closed : ∀ s ∈ newFillers, ∀ v ∈ s, s.erase v ∈ faces)
    (oldFills : ∀ c ∈ supported {s | s ∈ faces ∧ (a ∉ s ∨ b ∉ s)},
      boundary (fun _ => 1) c = 0 →
      ∃ filler ∈ supported oldFillers, boundary (fun _ => 1) filler = c)
    (linkFills : ∀ c ∈ supported linkCycles, boundary (fun _ => 1) c = 0 →
      ∃ filler ∈ supported linkFillers, boundary (fun _ => 1) filler = c)
    {c : Chain V} (hc : c ∈ supported faces) (cycle : boundary (fun _ => 1) c = 0) :
    ∃ filler ∈ supported newFillers, boundary (fun _ => 1) filler = c := by
  have relative : stripEdge a b c ∈ supported linkCycles :=
    supportAlong (stripEdge a b) (fun s hs => stripFace a b (extract s hs)) hc
  have relativeCycle : boundary (fun _ => 1) (stripEdge a b c) = 0 := by
    rw [← stripEdge_boundary, cycle, map_zero]
  obtain ⟨linkChain, linkSupport, fillsLink⟩ := linkFills _ relative relativeCycle
  have lifted : insertEdge a b linkChain ∈ supported newFillers :=
    supportAlong (insertEdge a b) (fun s hs =>
      insertFace a b (linkFresh s hs).1 (linkFresh s hs).2 ab (linkEnters s hs)) linkSupport
  let rest := c - boundary (fun _ => 1) (insertEdge a b linkChain)
  have restSupport : rest ∈ supported faces :=
    Submodule.sub_mem _ hc (boundary_support _ lifted closed)
  have restOld : rest ∈ supported {s | s ∈ faces ∧ (a ∉ s ∨ b ∉ s)} := by
    have h : stripEdge a b rest = 0 := by
      unfold rest
      rw [map_sub, stripEdge_boundary, strip_insert_identity a b ab linkFresh linkSupport,
        fillsLink, sub_self]
    simpa [h] using discard_edge a b ab restSupport
  have restCycle : boundary (fun _ => 1) rest = 0 := by
    simp [rest, map_sub, cycle, boundary_squared]
  obtain ⟨oldChain, oldSupport, fillsOld⟩ := oldFills _ restOld restCycle
  refine ⟨oldChain + insertEdge a b linkChain,
    Submodule.add_mem _ (support_mono oldEnters oldSupport) lifted, ?_⟩
  rw [map_add, fillsOld]
  exact sub_add_cancel _ _

/-- 删边后的填充可用爆破后链接中的填充修正，回到原独立复形。 -/
theorem fillBeforeRemovingEdge (a b : V) (ab : a ≠ b)
    (originalCycles afterFillers afterBigger linkCycles linkFillers : Set (Finset V))
    (missing : ∀ s ∈ originalCycles, a ∉ s ∨ b ∉ s)
    (extract : ∀ s ∈ afterFillers, a ∈ s → b ∈ s → (s.erase a).erase b ∈ linkCycles)
    (linkFresh : ∀ s ∈ linkFillers, a ∉ s ∧ b ∉ s)
    (linkEnters : ∀ s ∈ linkFillers, insert a (insert b s) ∈ afterBigger)
    (closed : ∀ s ∈ afterBigger, ∀ v ∈ s, s.erase v ∈ afterFillers)
    (afterFills : ∀ c ∈ supported originalCycles, boundary (fun _ => 1) c = 0 →
      ∃ filler ∈ supported afterFillers, boundary (fun _ => 1) filler = c)
    (linkFills : ∀ c ∈ supported linkCycles, boundary (fun _ => 1) c = 0 →
      ∃ filler ∈ supported linkFillers, boundary (fun _ => 1) filler = c)
    {c : Chain V} (hc : c ∈ supported originalCycles) (cycle : boundary (fun _ => 1) c = 0) :
    ∃ filler ∈ supported {s | s ∈ afterFillers ∧ (a ∉ s ∨ b ∉ s)},
      boundary (fun _ => 1) filler = c := by
  have cutC : stripEdge a b c = 0 := by
    have cut : stripEdge a b c ∈ supported (∅ : Set (Finset V)) := by
      apply supportAlong (stripEdge a b) _ hc
      intro s hs
      exact stripFace a b (fun ha hb =>
        False.elim <| (missing s hs).elim (fun h => h ha) (fun h => h hb))
    simpa [supported, Finsupp.supported_empty] using cut
  obtain ⟨afterChain, afterSupport, afterBoundary⟩ := afterFills _ hc cycle
  have cutSupport : stripEdge a b afterChain ∈ supported linkCycles :=
    supportAlong (stripEdge a b) (fun s hs => stripFace a b (extract s hs)) afterSupport
  have cutCycle : boundary (fun _ => 1) (stripEdge a b afterChain) = 0 := by
    rw [← stripEdge_boundary, afterBoundary, cutC]
  obtain ⟨linkChain, linkSupport, linkBoundary⟩ := linkFills _ cutSupport cutCycle
  have joined : insertEdge a b linkChain ∈ supported afterBigger :=
    supportAlong (insertEdge a b) (fun s hs =>
      insertFace a b (linkFresh s hs).1 (linkFresh s hs).2 ab (linkEnters s hs)) linkSupport
  let fixed := afterChain - boundary (fun _ => 1) (insertEdge a b linkChain)
  have fixedAfter : fixed ∈ supported afterFillers :=
    Submodule.sub_mem _ afterSupport (boundary_support _ joined closed)
  have fixedStrip : stripEdge a b fixed = 0 := by
    unfold fixed
    rw [map_sub, stripEdge_boundary, strip_insert_identity a b ab linkFresh linkSupport,
      linkBoundary, sub_self]
  refine ⟨fixed, ?_, ?_⟩
  · simpa [fixedStrip] using discard_edge a b ab fixedAfter
  · simp [fixed, map_sub, afterBoundary, boundary_squared]

end RealFaceChains
