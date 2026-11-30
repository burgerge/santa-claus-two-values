import FiniteFaceChains

namespace SantaClausChains

open scoped BigOperators

variable {V : Type*} [DecidableEq V]

/-- 只保留含固定顶点的面，并从这些面删除该顶点。 -/
noncomputable def stripVertex (v : V) : FaceChain V →ₗ[ZMod 2] FaceChain V :=
  Finsupp.linearCombination _ fun s => if v ∈ s then simplex (s.erase v) else 0

@[simp] theorem stripVertex_simplex (v : V) (s : Finset V) :
    stripVertex v (simplex s) = if v ∈ s then simplex (s.erase v) else 0 := by
  simp [stripVertex, simplex]

/-- 界面方向在特征二上与边界交换。 -/
theorem stripVertex_boundary (v : V) (c : FaceChain V) :
    stripVertex v (boundary c) = boundary (stripVertex v c) := by
  have eq : (stripVertex v).comp boundary = boundary.comp (stripVertex v) := by
    apply basis_to_all
    intro s
    change stripVertex v (boundary (simplex s)) = boundary (stripVertex v (simplex s))
    rw [boundary_simplex, map_sum, stripVertex_simplex]
    by_cases hv : v ∈ s
    · rw [ite_eq_left hv, boundary_simplex,
        ← Finset.sum_erase_add s _ hv, stripVertex_simplex,
        ite_eq_right (Finset.notMem_erase v s), add_zero]
      apply Finset.sum_congr rfl
      intro a ha
      have va := Ne.symm (Finset.mem_erase.mp ha).1
      rw [stripVertex_simplex, ite_eq_left (Finset.mem_erase.mpr ⟨va, hv⟩)]
      congr 1
      ext x
      simp [and_left_comm]
    · rw [ite_eq_right hv, map_zero]
      apply Finset.sum_eq_zero
      intro a _
      have absent : v ∉ s.erase a := fun h => hv (Finset.mem_of_mem_erase h)
      rw [stripVertex_simplex, ite_eq_right absent]
  exact LinearMap.congr_fun eq c

/-- 把含顶点的部分原样重建，剩下的链只含不含该顶点的面。 -/
theorem discardVertex_support (v : V) {faces : Set (Finset V)} {c : FaceChain V}
    (inside : c ∈ supported faces) :
    c + cone v (stripVertex v c) ∈ supported {s | s ∈ faces ∧ v ∉ s} := by
  let filter := LinearMap.id + (cone v).comp (stripVertex v)
  change filter c ∈ _
  apply supportAlong filter _ inside
  intro s hs
  change simplex s + cone v (stripVertex v (simplex s)) ∈ _
  by_cases hv : v ∈ s
  · rw [stripVertex_simplex, ite_eq_left hv, cone_simplex,
      ite_eq_right (Finset.notMem_erase v s), Finset.insert_erase hv]
    have cancel : simplex s + simplex s = 0 := by
      ext a
      exact CharTwo.add_self_eq_zero (simplex s a)
    rw [cancel]
    exact Submodule.zero_mem _
  · rw [stripVertex_simplex, ite_eq_right hv, map_zero, add_zero]
    exact simplex_supported ⟨hs, hv⟩

/-- 对只支撑在不含固定点的链，先加点再删点得到原链。 -/
theorem strip_cone (v : V) {c : FaceChain V} (h : c ∈ supported {s | v ∉ s}) :
    stripVertex v (cone v c) = c := by
  let lhs := (stripVertex v).comp (cone v)
  let rhs := (LinearMap.id : FaceChain V →ₗ[ZMod 2] FaceChain V)
  let agreement := LinearMap.ker (lhs - rhs)
  have all : supported {s | v ∉ s} ≤ agreement := by
    unfold supported
    rw [Finsupp.supported_eq_span_single]
    apply Submodule.span_le.mpr
    rintro _ ⟨s, hs, rfl⟩
    change stripVertex v (cone v (simplex s)) - simplex s = 0
    rw [cone_simplex, ite_eq_right hs, stripVertex_simplex,
      ite_eq_left (Finset.mem_insert_self _ _), Finset.erase_insert hs, sub_self]
  exact sub_eq_zero.mp (all h)

/-- 附加操作先在相对链中填充，再在旧复形中填完余项。 -/
theorem fillAttachmentWith
    (faces oldCycles oldFiller linkCycle linkFiller newFiller : Set (Finset V))
    (strip insertPart : FaceChain V →ₗ[ZMod 2] FaceChain V)
    (commute : ∀ c, strip (boundary c) = boundary (strip c))
    (stripInside : ∀ s ∈ faces, strip (simplex s) ∈ supported linkCycle)
    (linkEnters : ∀ s ∈ linkFiller, insertPart (simplex s) ∈ supported newFiller)
    (stripInsert : ∀ l ∈ supported linkFiller, strip (insertPart l) = l)
    (removed : ∀ c ∈ supported faces, c + insertPart (strip c) ∈ supported oldCycles)
    (oldEnters : oldFiller ⊆ newFiller)
    (coneBoundaryInside : ∀ s ∈ newFiller, ∀ a ∈ s, s.erase a ∈ faces)
    (oldFills : ∀ c ∈ supported oldCycles, boundary c = 0 →
      ∃ b ∈ supported oldFiller, boundary b = c)
    (linkFills : ∀ c ∈ supported linkCycle, boundary c = 0 →
      ∃ b ∈ supported linkFiller, boundary b = c)
    {c : FaceChain V} (hc : c ∈ supported faces) (cycle : boundary c = 0) :
    ∃ b ∈ supported newFiller, boundary b = c := by
  have pInside := supportAlong strip stripInside hc
  have pCycle : boundary (strip c) = 0 := by
    rw [← commute, cycle, map_zero]
  obtain ⟨l, hl, hlBoundary⟩ := linkFills _ pInside pCycle
  have qInside := supportAlong insertPart linkEnters hl
  let remain := c + boundary (insertPart l)
  have remainInside : remain ∈ supported faces :=
    Submodule.add_mem _ hc (boundary_support qInside coneBoundaryInside)
  have cut : strip remain = 0 := by
    unfold remain
    rw [map_add, commute, stripInsert _ hl, hlBoundary]
    ext s
    exact CharTwo.add_self_eq_zero (strip c s)
  have inOld := removed remain remainInside
  rw [cut, map_zero, add_zero] at inOld
  have remainClosed : boundary remain = 0 := by
    simp only [remain, map_add, cycle, boundary_squared, add_zero]
  obtain ⟨b, hb, hbBoundary⟩ := oldFills _ inOld remainClosed
  have hbNew : b ∈ supported newFiller := by
    apply supportAlong LinearMap.id _ hb
    intro s hs
    exact simplex_supported (oldEnters hs)
  refine ⟨b + insertPart l, Submodule.add_mem _ hbNew qInside, ?_⟩
  rw [map_add, hbBoundary]
  unfold remain
  rw [add_assoc]
  have cancel : boundary (insertPart l) + boundary (insertPart l) = 0 := by
    ext s
    exact CharTwo.add_self_eq_zero (boundary (insertPart l) s)
  rw [cancel, add_zero]

/-- 加顶点时，先在链接中填充含该点的边界，再在旧复形中填完余项。 -/
theorem fillAttachment (v : V)
    (faces oldFiller linkCycle linkFiller newFiller : Set (Finset V))
    (stripInside : ∀ s ∈ faces, v ∈ s → s.erase v ∈ linkCycle)
    (linkExcludes : ∀ s ∈ linkFiller, v ∉ s)
    (linkEnters : ∀ s ∈ linkFiller, insert v s ∈ newFiller)
    (oldEnters : oldFiller ⊆ newFiller)
    (coneBoundaryInside : ∀ s ∈ newFiller, ∀ a ∈ s, s.erase a ∈ faces)
    (oldFills : ∀ c ∈ supported {s | s ∈ faces ∧ v ∉ s}, boundary c = 0 →
      ∃ b ∈ supported oldFiller, boundary b = c)
    (linkFills : ∀ c ∈ supported linkCycle, boundary c = 0 →
      ∃ b ∈ supported linkFiller, boundary b = c)
    {c : FaceChain V} (hc : c ∈ supported faces) (cycle : boundary c = 0) :
    ∃ b ∈ supported newFiller, boundary b = c := by
  refine fillAttachmentWith faces {s | s ∈ faces ∧ v ∉ s} oldFiller linkCycle linkFiller
    newFiller (stripVertex v) (cone v) (stripVertex_boundary v) ?_ ?_ ?_
    (fun _ => discardVertex_support v) oldEnters coneBoundaryInside oldFills linkFills hc cycle
  · intro s hs
    rw [stripVertex_simplex]
    split_ifs with inside
    · exact simplex_supported (stripInside s hs inside)
    · exact Submodule.zero_mem _
  · intro s hs
    rw [cone_simplex, ite_eq_right (linkExcludes s hs)]
    exact simplex_supported (linkEnters s hs)
  · intro l hl
    apply strip_cone v
    apply supportAlong LinearMap.id _ hl
    intro s hs
    exact simplex_supported (linkExcludes s hs)

private noncomputable def stripEdge (a b : V) :=
  (stripVertex b).comp (stripVertex a)

private noncomputable def insertEdge (a b : V) :=
  (cone a).comp (cone b)

private theorem stripEdge_simplex (a b : V) (ne : a ≠ b) (s : Finset V) :
    stripEdge a b (simplex s) =
      if a ∈ s ∧ b ∈ s then simplex ((s.erase a).erase b) else 0 := by
  by_cases ha : a ∈ s <;> by_cases hb : b ∈ s <;>
    simp [stripEdge, ha, hb, Finset.mem_erase, Ne.symm ne]

private theorem insertEdge_simplex (a b : V) (ne : a ≠ b) (s : Finset V)
    (ha : a ∉ s) (hb : b ∉ s) :
    insertEdge a b (simplex s) = simplex (insert a (insert b s)) := by
  simp [insertEdge, ha, hb, ne]

set_option maxHeartbeats 600000 in
/-- 加含一条边的新面时，两端点都在的相对链精确降两维。 -/
theorem fillEdgeAttachment (a b : V) (ne : a ≠ b)
    (faces oldFiller linkCycle linkFiller newFiller : Set (Finset V))
    (stripInside : ∀ s ∈ faces, a ∈ s → b ∈ s → (s.erase a).erase b ∈ linkCycle)
    (linkExcludes : ∀ s ∈ linkFiller, a ∉ s ∧ b ∉ s)
    (linkEnters : ∀ s ∈ linkFiller, insert a (insert b s) ∈ newFiller)
    (oldEnters : oldFiller ⊆ newFiller)
    (coneBoundaryInside : ∀ s ∈ newFiller, ∀ v ∈ s, s.erase v ∈ faces)
    (oldFills : ∀ c ∈ supported {s | s ∈ faces ∧ ¬ (a ∈ s ∧ b ∈ s)}, boundary c = 0 →
      ∃ b ∈ supported oldFiller, boundary b = c)
    (linkFills : ∀ c ∈ supported linkCycle, boundary c = 0 →
      ∃ b ∈ supported linkFiller, boundary b = c)
    {c : FaceChain V} (hc : c ∈ supported faces) (cycle : boundary c = 0) :
    ∃ b ∈ supported newFiller, boundary b = c := by
  refine fillAttachmentWith faces {s | s ∈ faces ∧ ¬ (a ∈ s ∧ b ∈ s)} oldFiller
    linkCycle linkFiller newFiller (stripEdge a b) (insertEdge a b) ?_ ?_ ?_ ?_ ?_
    oldEnters coneBoundaryInside oldFills linkFills hc cycle
  · intro c
    simp only [stripEdge, LinearMap.comp_apply, stripVertex_boundary]
  · intro s hs
    rw [stripEdge_simplex a b ne]
    split_ifs with endpoints
    · exact simplex_supported (stripInside s hs endpoints.1 endpoints.2)
    · exact Submodule.zero_mem _
  · intro s hs
    rw [insertEdge_simplex a b ne s (linkExcludes s hs).1 (linkExcludes s hs).2]
    exact simplex_supported (linkEnters s hs)
  · intro l hl
    let agreement := LinearMap.ker ((stripEdge a b).comp (insertEdge a b) - LinearMap.id)
    have all : supported linkFiller ≤ agreement := by
      unfold supported
      rw [Finsupp.supported_eq_span_single]
      apply Submodule.span_le.mpr
      rintro _ ⟨s, hs, rfl⟩
      obtain ⟨ha, hb⟩ := linkExcludes s hs
      change stripEdge a b (insertEdge a b (simplex s)) - simplex s = 0
      rw [insertEdge_simplex a b ne s ha hb, stripEdge_simplex a b ne]
      simp [ne, ha, hb]
    exact sub_eq_zero.mp (all hl)
  · intro chain inside
    let removeBoth := LinearMap.id + (insertEdge a b).comp (stripEdge a b)
    change removeBoth chain ∈ _
    apply supportAlong removeBoth _ inside
    intro s hs
    change simplex s + insertEdge a b (stripEdge a b (simplex s)) ∈ _
    rw [stripEdge_simplex a b ne]
    split_ifs with endpoints
    · let subface := (s.erase a).erase b
      have ha : a ∉ subface := by simp [subface]
      have hb : b ∉ subface := by simp [subface]
      change simplex s + insertEdge a b (simplex subface) ∈ _
      rw [insertEdge_simplex a b ne subface ha hb]
      have restored : insert a (insert b subface) = s := by
        have kept : b ∈ s.erase a := Finset.mem_erase.mpr ⟨Ne.symm ne, endpoints.2⟩
        simp only [subface, Finset.insert_erase kept, Finset.insert_erase endpoints.1]
      rw [restored]
      have eq : simplex s + simplex s = 0 := by
        ext x
        exact CharTwo.add_self_eq_zero (simplex s x)
      rw [eq]
      exact Submodule.zero_mem _
    · rw [map_zero, add_zero]
      exact simplex_supported ⟨hs, endpoints⟩

end SantaClausChains

#print axioms SantaClausChains.fillAttachment
#print axioms SantaClausChains.fillEdgeAttachment
