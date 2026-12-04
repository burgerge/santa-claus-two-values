
import RealItemProjection
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

set_option autoImplicit false

namespace RealFaceChains

variable {V G : Type*} [Fintype V] [LinearOrder V] [Fintype G] [DecidableEq G]

/-- 载体需要满足的组合性质。前两项用于面内计数，末项由最大 Hall 缺额割提供。 -/
structure ItemCarrier (K : Set (Finset V)) (items : V → Finset G) (r : ℕ)
    (P : Finset V → Finset G) : Prop where
  mono : Monotone P
  full : ∀ s ∈ K, (P s).card = r * s.card
  gap : ∀ s ∉ K, (P s).card < r * s.card
  missing : ∀ s ∉ K, ∀ v ∈ s, s.erase v ∈ K → items v ⊆ P s

/-- 固定维数和允许名单的面空间。 -/
def activeItemFaces (K : Set (Finset V)) (active : Set V) (n : ℕ) : Set (Finset V) :=
  {s | s ∈ K ∧ s.card = n ∧ ∀ v ∈ s, v ∈ active}

open scoped RealInnerProductSpace

private noncomputable def itemCoords : Chain V ≃ₗ[ℝ] EuclideanSpace ℝ (Finset V) :=
  (Finsupp.linearEquivFunOnFinite ℝ ℝ (Finset V)).trans
    (WithLp.linearEquiv 2 ℝ (Finset V → ℝ)).symm

omit [LinearOrder V] in
private theorem itemCoords_inner (c d : Chain V) :
    ⟪itemCoords c, itemCoords d⟫ = dot d c := by
  rw [PiLp.inner_apply, dot_sum]
  exact Finset.sum_congr rfl fun _ _ => by simp [itemCoords, mul_comm]

/-- 点投影排除非零谐波链，因此每条闭链都能在同一诱导复形内填充。 -/
theorem fills_from_item_carrier (K : Set (Finset V)) (active : Set V)
    (down : ∀ ⦃s t : Finset V⦄, s ⊆ t → t ∈ K → s ∈ K)
    (items : V → Finset G) (P : Finset V → Finset G)
    (r n : ℕ) (a : V → ℝ) (carrier : ItemCarrier K items r P)
    (capacity : ∀ g, itemMass items a g ≤ 1)
    (nonzero : ∀ v ∈ active, a v ≠ 0) (outsideZero : ∀ v ∉ active, a v = 0)
    (mass : (r * n : ℕ) + ((r * (n + 1) - 1 : ℕ) - (r * n : ℕ)) *
        (∑ v, a v ^ 2) < (∑ g, itemMass items a g))
    (c : Chain V) (hc : c ∈ supported (activeItemFaces K active n))
    (cyc : boundary (fun _ => 1) c = 0) :
    ∃ b ∈ supported (activeItemFaces K active (n + 1)), boundary (fun _ => 1) b = c := by
  classical
  let low := activeItemFaces K active n
  let high := activeItemFaces K active (n + 1)
  let image := (supported high).map ((itemCoords (V := V)).toLinearMap.comp (boundary a))
  have weighted (z : Chain V) (hz : z ∈ supported low) (cycle : boundary a z = 0) :
      ∃ b ∈ supported high, boundary a b = z := by
    obtain ⟨u, hu, w, hw, split⟩ := image.exists_add_mem_mem_orthogonal (itemCoords z)
    obtain ⟨b, hb, mapped⟩ := hu
    have bCoords : itemCoords (boundary a b) = u := mapped
    let x := z - boundary a b
    have xCoords : itemCoords x = w := by
      rw [show x = z - boundary a b by rfl, map_sub, split, bCoords, add_sub_cancel_left]
    have hx : x ∈ supported low := by
      apply Submodule.sub_mem _ hz
      apply boundary_support _ hb
      intro s hs v hv
      obtain ⟨legal, count, hactive⟩ := hs
      exact ⟨down (Finset.erase_subset _ _) legal, by simp [Finset.card_erase_of_mem hv, count],
        fun w hw => hactive w (Finset.mem_of_mem_erase hw)⟩
    have xfaces (s : Finset V) (hn : x s ≠ 0) : s ∈ low :=
      (Finsupp.mem_supported ℝ x).mp hx (Finsupp.mem_support_iff.mpr hn)
    have extend (s : Finset V) (v : V) (hv : v ∈ s) (ha : a v ≠ 0)
        (hc : x (s.erase v) ≠ 0) : s.card = n + 1 ∧ ∀ w ∈ s, w ∈ active := by
      obtain ⟨_, count, inActive⟩ := xfaces (s.erase v) hc
      rw [Finset.card_erase_of_mem hv] at count
      have positive : 0 < s.card := Finset.card_pos.mpr ⟨v, hv⟩
      refine ⟨by omega, ?_⟩
      intro w hw
      by_cases he : w = v
      · subst w
        exact by_contra fun h => ha (outsideZero v h)
      · exact inActive w (Finset.mem_erase.mpr ⟨he, hw⟩)
    have high_nonzero (s : Finset V) (hn : coboundary a x s ≠ 0) :
        ∃ v ∈ s, a v ≠ 0 ∧ x (s.erase v) ≠ 0 := by
      by_contra! none
      apply hn
      rw [coboundary_coefficient]
      apply Finset.sum_eq_zero
      intro v hv
      by_cases ha : a v = 0
      · simp [ha]
      · simp [none v hv ha]
    have invalid (s : Finset V) (hn : coboundary a x s ≠ 0) : s ∉ K := by
      intro hs
      obtain ⟨v, hv, ha, hc⟩ := high_nonzero s hn
      obtain ⟨count, inside⟩ := extend s v hv ha hc
      have face : s ∈ high := ⟨hs, count, inside⟩
      have inImage : itemCoords (boundary a (simplex s)) ∈ image :=
        ⟨simplex s, simplex_supported face, rfl⟩
      have ortho := Submodule.inner_right_of_mem_orthogonal inImage hw
      rw [← xCoords, itemCoords_inner, boundary_adjoint,
        dot_comm (coboundary a x) (simplex s), dot_simplex] at ortho
      exact hn ortho
    have xcycle : boundary a x = 0 := by simp [x, cycle, boundary_squared]
    have xzero : x = 0 := by
      by_contra notZero
      have inequality := projection_mass_bound items P a x (r * n) (r * (n + 1) - 1)
        capacity
        (fun s hs => by obtain ⟨hf, he, _⟩ := xfaces s hs; rw [carrier.full s hf, he])
        (fun s hs => by
          obtain ⟨v, hv, ha, hc⟩ := high_nonzero s hs
          have count := (extend s v hv ha hc).1
          have upper := carrier.gap s (invalid s hs)
          rw [count] at upper
          omega)
        (fun g s v hs absent _ _ nonvanishing => by
          have hf := (xfaces (s.erase v) nonvanishing).1
          refine ⟨?_, ?_⟩
          · exact fun h => absent (carrier.mono (Finset.erase_subset _ _) h)
          · intro h
            by_cases hv : v ∈ s
            · exact absent (carrier.missing s (invalid s hs) v hv hf h)
            · have eq : s.erase v = s := Finset.erase_eq_of_notMem hv
              exact invalid s hs (eq ▸ hf))
        xcycle notZero
      exact (not_lt_of_ge inequality) mass
    exact ⟨b, hb, (sub_eq_zero.mp xzero).symm⟩
  let a' (v : V) := if v ∈ active then a v else 1
  have nz (v : V) : a' v ≠ 0 := by
    by_cases h : v ∈ active
    · simpa [a', h] using nonzero v h
    · simp [a', h]
  let ai (v : V) := (a' v)⁻¹
  have inverse (b : Chain V) : rescale a' (rescale ai b) = b := by
    simpa [ai] using rescale_inverse ai (fun v => inv_ne_zero (nz v)) b
  have same (k : ℕ) {b : Chain V} (hb : b ∈ supported (activeItemFaces K active k)) :
      boundary a b = boundary a' b :=
    boundary_agrees _ _ hb fun _ hs v hv => by simp [a', hs.2.2 v hv]
  have commute := boundary_rescale a' (rescale ai c)
  rw [inverse, cyc] at commute
  have inj : Function.Injective (rescale a') :=
    Function.LeftInverse.injective (rescale_inverse a' nz)
  have cycle : boundary a (rescale ai c) = 0 := by
    rw [same n (rescale_support ai hc)]
    apply inj
    simpa using commute.symm
  obtain ⟨b, hb, eb⟩ := weighted _ (rescale_support ai hc) cycle
  exact ⟨rescale a' b, rescale_support a' hb,
    by rw [boundary_rescale, ← same (n + 1) hb, eb, inverse]⟩

#print axioms fills_from_item_carrier

end RealFaceChains
