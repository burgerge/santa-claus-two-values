import RealFaceAdjoint
import RealMeshulam
import SixthQuadratic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

namespace RealFaceChains

variable {V : Type*} [Fintype V] [LinearOrder V]

private theorem edgeCoefficient_ordered (a : V → ℝ) (c : Chain V) {Q : Finset V}
    {u v : V} (hu : u ∈ Q) (hv : v ∈ Q) (order : u < v)
    (onlyEnds : ∀ w ∈ Q, w ≠ u → w ≠ v → c (Q.erase w) = 0) :
    coboundary a c Q ^ 2 =
      (a v * (orient u (Q.erase v) * c (Q.erase v)) -
        a u * (orient v (Q.erase u) * c (Q.erase u))) ^ 2 := by
  have distinct := ne_of_lt order
  have hErase : v ∈ Q.erase u := Finset.mem_erase.mpr ⟨Ne.symm distinct, hv⟩
  rw [coboundary_coefficient, ← Finset.sum_erase_add Q _ hu,
    ← Finset.sum_erase_add (Q.erase u) _ hErase]
  have vanished :
      (∑ w ∈ (Q.erase u).erase v, a w * orient w Q * c (Q.erase w)) = 0 := by
    apply Finset.sum_eq_zero
    intro w hw
    have wv := Finset.mem_erase.mp hw
    have wu := Finset.mem_erase.mp wv.2
    rw [onlyEnds w wu.2 wu.1 wv.1, mul_zero]
  rw [vanished, zero_add, orient_erase u v Q hv, orient_erase v u Q hu,
    ite_eq_right (not_lt_of_ge order.le), ite_eq_left order]
  have orientedU : orient u Q ^ 2 = 1 := by rw [pow_two, orient_sq]
  have orientedV : orient v Q ^ 2 = 1 := by rw [pow_two, orient_sq]
  let x := c (Q.erase u)
  let y := c (Q.erase v)
  let p := orient u Q
  let q := orient v Q
  change (a v * q * y + a u * p * x) ^ 2 =
    (a v * (p * y) - a u * (-q * x)) ^ 2
  have signed :
      p * q * (a v * (p * y) - a u * (-q * x)) = a v * q * y + a u * p * x := by
    calc
      _ = a v * p ^ 2 * q * y + a u * q ^ 2 * p * x := by ring
      _ = _ := by
        rw [show p ^ 2 = 1 from orientedU, show q ^ 2 = 1 from orientedV, mul_one, mul_one]
  rw [← signed, mul_pow, mul_pow, show p ^ 2 = 1 from orientedU,
    show q ^ 2 = 1 from orientedV, one_mul, one_mul]

/-- 若一个面含冲突边，且删去其他顶点仍不合法，只需计算两个端点给余边界的贡献。 -/
theorem edgeCoefficient (a : V → ℝ) (c : Chain V) {Q : Finset V}
    {u v : V} (hu : u ∈ Q) (hv : v ∈ Q) (distinct : u ≠ v)
    (onlyEnds : ∀ w ∈ Q, w ≠ u → w ≠ v → c (Q.erase w) = 0) :
    coboundary a c Q ^ 2 =
      (a v * (orient u (Q.erase v) * c (Q.erase v)) -
        a u * (orient v (Q.erase u) * c (Q.erase u))) ^ 2 := by
  rcases lt_or_gt_of_ne distinct with forward | backward
  · exact edgeCoefficient_ordered a c hu hv forward onlyEnds
  · rw [edgeCoefficient_ordered a c hv hu backward (fun w hw nv nu => onlyEnds w hw nu nv)]
    ring

/-- 固定一个少一顶点的面，按可添的顶点读取链系数。 -/
def slice (c : Chain V) (s : Finset V) (v : V) : ℝ :=
  if v ∈ s then 0 else orient v s * c (insert v s)

def ofSize (k : ℕ) : Finset (Finset V) := Finset.univ.filter fun s => s.card = k

omit [LinearOrder V] in
@[simp] theorem mem_ofSize {k : ℕ} {s : Finset V} :
    s ∈ ofSize k ↔ s.card = k := by simp [ofSize]

omit [Fintype V] in
private theorem slice_sq (c : Chain V) (s : Finset V) (v : V) :
    slice c s v ^ 2 = if v ∉ s then c (insert v s) ^ 2 else 0 := by
  by_cases inside : v ∈ s
  · simp [slice, inside]
  · have sign : orient v s ^ 2 = 1 := by rw [pow_two, orient_sq]
    simp [slice, inside, mul_pow, sign]

private theorem slice_reindex (c : Chain V) (v : V) (k : ℕ) :
    (∑ s ∈ ofSize k, slice c s v ^ 2) =
      ∑ s ∈ (ofSize (k + 1)).filter (v ∈ ·), c s ^ 2 := by
  simp_rw [slice_sq]
  rw [← Finset.sum_filter]
  apply Finset.sum_nbij' (insert v) (Finset.erase · v)
  · intro s hs
    rcases Finset.mem_filter.mp hs with ⟨size, fresh⟩
    rw [mem_ofSize] at size
    exact Finset.mem_filter.mpr
      ⟨mem_ofSize.mpr (by rw [Finset.card_insert_of_notMem fresh, size]),
        Finset.mem_insert_self _ _⟩
  · intro s hs
    rcases Finset.mem_filter.mp hs with ⟨size, found⟩
    rw [mem_ofSize] at size
    exact Finset.mem_filter.mpr
      ⟨mem_ofSize.mpr (by simp [Finset.card_erase_of_mem found, size]), Finset.notMem_erase _ _⟩
  · intro s hs
    exact Finset.erase_insert (Finset.mem_filter.mp hs).2
  · intro s hs
    exact Finset.insert_erase (Finset.mem_filter.mp hs).2
  · intro _ _
    rfl

/-- 每个高一层的面在切片能量总计中恰出现其顶点数次。 -/
theorem slice_norm (c : Chain V) (k : ℕ) :
    (∑ s ∈ ofSize k, ∑ v, slice c s v ^ 2) =
      ((k : ℝ) + 1) * ∑ s ∈ ofSize (k + 1), c s ^ 2 := by
  rw [Finset.sum_comm]
  simp_rw [slice_reindex, Finset.sum_filter]
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s hs
  rw [← Finset.sum_filter]
  have count : s.card = k + 1 := mem_ofSize.mp hs
  simp [count]

/-- 把非法增广面的能量分配给一个实际冲突边，再用逐物品容量控制总能量。 -/
theorem energyOutside {G : Type*} [Fintype G] [DecidableEq G]
    (items : V → Finset G) (a : V → ℝ) (c : Chain V) (k rank : ℕ)
    (adj : V → V → Prop) [DecidableRel adj]
    (sym : ∀ ⦃u v⦄, adj u v → adj v u) (loopless : ∀ u, ¬adj u u)
    (conflict : ∀ u v, adj u v → (items u ∩ items v).Nonempty)
    (bundleSize : ∀ u, (items u).card ≤ rank)
    (cap : ∀ g, (∑ v, if g ∈ items v then (a v)^2 else 0) ≤ 1)
    (supportedC : ∀ s, c s ≠ 0 → s.card = k + 1 ∧ independent Set.univ adj s)
    (coclosed : ∀ s, independent Set.univ adj s → coboundary a c s = 0) :
    dot (coboundary a c) (coboundary a c) ≤
      rank * ((k : ℝ) + 1) * (∑ s ∈ ofSize (k + 1), c s ^ 2) := by
  classical
  let bad := (ofSize (V := V) (k + 2)).filter fun Q =>
    ∃ u ∈ Q, ∃ v ∈ Q, u < v ∧ adj u v
  have restrictSum : (∑ Q : Finset V, coboundary a c Q ^ 2) =
      ∑ Q ∈ bad, coboundary a c Q ^ 2 := by
    symm
    apply Finset.sum_subset (Finset.subset_univ bad)
    intro Q _ omitted
    by_cases sized : Q.card = k + 2
    · have good : independent Set.univ adj Q := by
        refine ⟨fun _ _ => Set.mem_univ _, ?_⟩
        intro u hu v hv edge
        rcases lt_trichotomy u v with prior | eq | after
        · exact omitted (Finset.mem_filter.mpr ⟨mem_ofSize.mpr sized, u, hu, v, hv, prior, edge⟩)
        · subst v
          exact loopless u edge
        · exact omitted (Finset.mem_filter.mpr ⟨mem_ofSize.mpr sized, v, hv, u, hu, after, sym edge⟩)
      simp [coclosed Q good]
    · have vanishes : coboundary a c Q = 0 := by
        rw [coboundary_coefficient]
        apply Finset.sum_eq_zero
        intro v hv
        have h : c (Q.erase v) = 0 := by
          by_contra nonzero
          have card := (supportedC _ nonzero).1
          rw [Finset.card_erase_of_mem hv] at card
          exact sized (by omega)
        rw [h, mul_zero]
      simp [vanishes]
  have someEdge (Q : {Q : Finset V // Q ∈ bad}) :
      ∃ u v, u ∈ Q.val ∧ v ∈ Q.val ∧ u < v ∧ adj u v := by
    obtain ⟨_, u, hu, v, hv, order, edge⟩ := Finset.mem_filter.mp Q.property
    exact ⟨u, v, hu, hv, order, edge⟩
  choose u v hu hv order edge using someEdge
  let rest (Q : {Q : Finset V // Q ∈ bad}) := (Q.val.erase (u Q)).erase (v Q)
  let enc (Q : {Q : Finset V // Q ∈ bad}) : Finset V × (V × V) :=
    (rest Q, u Q, v Q)
  let term (t : Finset V × (V × V)) : ℝ :=
    if t.2.1 < t.2.2 ∧ adj t.2.1 t.2.2 then
      (a t.2.2 * slice c t.1 t.2.1 - a t.2.1 * slice c t.1 t.2.2)^2 else 0
  have reassemble (Q : {Q : Finset V // Q ∈ bad}) :
      insert (u Q) (insert (v Q) (rest Q)) = Q.val := by
    unfold rest
    rw [Finset.insert_erase (Finset.mem_erase.mpr ⟨(ne_of_lt (order Q)).symm, hv Q⟩),
      Finset.insert_erase (hu Q)]
  have reindex :
      (∑ Q ∈ bad.attach, coboundary a c Q.val ^ 2) ≤
        ∑ t ∈ (ofSize k) ×ˢ (Finset.univ ×ˢ Finset.univ), term t := by
    apply Finset.sum_le_sum_of_injOn enc
    · intro Q _ R _ equal
      apply Subtype.ext
      rw [← reassemble Q, ← reassemble R]
      change insert (enc Q).2.1 (insert (enc Q).2.2 (enc Q).1) =
        insert (enc R).2.1 (insert (enc R).2.2 (enc R).1)
      rw [equal]
    · intro t ht
      obtain ⟨Q, _, rfl⟩ := Finset.mem_image.mp ht
      apply Finset.mem_product.mpr
      refine ⟨mem_ofSize.mpr ?_, Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩⟩
      have count : Q.val.card = k + 2 := mem_ofSize.mp (Finset.mem_filter.mp Q.property).1
      change ((Q.val.erase (u Q)).erase (v Q)).card = k
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨(ne_of_lt (order Q)).symm, hv Q⟩),
        Finset.card_erase_of_mem (hu Q), count]
      omega
    · intro Q _
      have only (w : V) (_ : w ∈ Q.val) (nu : w ≠ u Q) (nv : w ≠ v Q) :
          c (Q.val.erase w) = 0 := by
        by_contra nonzero
        exact (supportedC _ nonzero).2.2 (u Q) (Finset.mem_erase.mpr ⟨nu.symm, hu Q⟩)
          (v Q) (Finset.mem_erase.mpr ⟨nv.symm, hv Q⟩) (edge Q)
      have first : insert (u Q) (rest Q) = Q.val.erase (v Q) := by
        have swap : rest Q = (Q.val.erase (v Q)).erase (u Q) := by
          ext g
          simp [rest, and_left_comm]
        rw [swap, Finset.insert_erase (Finset.mem_erase.mpr ⟨ne_of_lt (order Q), hu Q⟩)]
      have second : insert (v Q) (rest Q) = Q.val.erase (u Q) :=
        Finset.insert_erase (Finset.mem_erase.mpr ⟨(ne_of_lt (order Q)).symm, hv Q⟩)
      have fu : u Q ∉ rest Q := fun h => Finset.notMem_erase _ _ (Finset.mem_of_mem_erase h)
      have fv : v Q ∉ rest Q := Finset.notMem_erase _ _
      have oriU : orient (u Q) (Q.val.erase (v Q)) = orient (u Q) (rest Q) := by
        rw [← first, orient_insert _ _ _ fu, ite_eq_right (lt_irrefl _)]
      have oriV : orient (v Q) (Q.val.erase (u Q)) = orient (v Q) (rest Q) := by
        rw [← second, orient_insert _ _ _ fv, ite_eq_right (lt_irrefl _)]
      simp only [term, enc, order Q, edge Q, and_self, ite_true, slice,
        ite_eq_right fu, ite_eq_right fv, first, second]
      rw [edgeCoefficient a c (hu Q) (hv Q) (ne_of_lt (order Q)) only, oriU, oriV]
    · intro t _ _
      unfold term
      split <;> positivity
  have budget :
      (∑ t ∈ (ofSize k) ×ˢ (Finset.univ ×ˢ Finset.univ), term t) ≤
        (rank : ℝ) * ∑ s ∈ ofSize k, ∑ v, slice c s v ^ 2 := by
    simp only [Finset.sum_product, Finset.mul_sum]
    exact Finset.sum_le_sum fun s _ => by
      simpa only [term, Finset.mul_sum] using
        SixthSanta.orderedConflictQuadratic items a (slice c s) adj rank sym conflict bundleSize cap
  rw [dot_sum]
  simp only [← pow_two]
  rw [restrictSum, ← Finset.sum_attach]
  exact reindex.trans (budget.trans_eq (by rw [slice_norm, mul_assoc]))

end RealFaceChains
