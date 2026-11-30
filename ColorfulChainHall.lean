import FaceChainMaps
import Mathlib.Data.Finset.Attach

namespace SantaClausChains

open scoped BigOperators

variable {V C : Type*} [DecidableEq V] [DecidableEq C]

/-- 颜色限定的面，仍含空面。 -/
def colorFaces (K : Set (Finset V)) (f : V → C) (s : Finset C) (n : ℕ) :
    Set (Finset V) :=
  {t | t ∈ K ∧ t.card = n ∧ t.image f ⊆ s}

/-- 有限形式的增广同调 Hall 假设。颜色数为 n 时，填充使用 n 个顶点的面。 -/
def ColorFilling (K : Set (Finset V)) (f : V → C) : Prop :=
  ∀ s : Finset C, s.Nonempty → ∀ c ∈ supported (colorFaces K f s (s.card - 1)),
    boundary c = 0 → ∃ b ∈ supported (colorFaces K f s s.card), boundary b = c

noncomputable def liftColorFace (K : Set (Finset V)) (f : V → C) (s : Finset C) : FaceChain V := by
  classical
  exact if s.Nonempty then
    let c := ∑ a ∈ s.attach, liftColorFace K f (s.erase a.val)
    if h : ∃ b ∈ supported (colorFaces K f s s.card), boundary b = c then h.choose else 0
  else simplex ∅
termination_by s.card
decreasing_by
  exact Finset.card_erase_lt_of_mem a.property

private theorem support_mono {W : Type*} {a b : Set (Finset W)}
    (h : a ⊆ b) : supported a ≤ supported b := by
  intro c hc
  exact (Finsupp.mem_supported _ c).mpr ((Finsupp.mem_supported _ c).mp hc |>.trans h)

private theorem emptyLift {K : Set (Finset V)} {f : V → C} :
    liftColorFace K f ∅ = simplex ∅ := by rw [liftColorFace]; simp

private theorem boundary_simplex_coeff (s : Finset C) {a : C} (ha : a ∈ s) :
    (boundary (simplex s)) (s.erase a) = 1 := by
  rw [boundary_simplex, Finsupp.finsetSum_apply, Finset.sum_eq_single a]
  · simp [simplex]
  · intro b hb ne
    have different : s.erase b ≠ s.erase a :=
      fun eq => ne (Finset.erase_injOn s hb ha eq)
    simp [simplex, different]
  · exact fun h => (h ha).elim

omit [DecidableEq V] in
private theorem push_in_one_face (K : Set (Finset V)) (f : V → C)
    (s : Finset C) (c : FaceChain V) (h : c ∈ supported (colorFaces K f s s.card)) :
    push f c ∈ supported ({s} : Set (Finset C)) := by
  change c ∈ (supported ({s} : Set (Finset C))).comap (push f)
  apply (show supported (colorFaces K f s s.card) ≤ (supported ({s} : Set (Finset C))).comap (push f) from ?_) h
  unfold supported
  rw [Finsupp.supported_eq_span_single]
  apply Submodule.span_le.mpr
  rintro _ ⟨t, ht, rfl⟩
  change push f (simplex t) ∈ supported ({s} : Set (Finset C))
  rw [push_simplex]
  split_ifs with eq
  · obtain ⟨_, sameSize, sub⟩ := ht
    have image : t.image f = s := Finset.eq_of_subset_of_card_le sub (by omega)
    rw [image]
    exact simplex_supported (Set.mem_singleton s)
  · exact Submodule.zero_mem _

/-- 给定局部增广链填充后，构造一份在每个颜色集合上相容的链并保持颜色投影。 -/
theorem liftColorFace_correct {K : Set (Finset V)} (empty : ∅ ∈ K) {f : V → C}
    (fill : ColorFilling K f) (s : Finset C) :
    liftColorFace K f s ∈ supported (colorFaces K f s s.card) ∧
      boundary (liftColorFace K f s) = ∑ a ∈ s, liftColorFace K f (s.erase a) ∧
      push f (liftColorFace K f s) = simplex s := by
  classical
  refine Finset.strongInductionOn s ?_
  intro s ih
  next =>
    by_cases nonempty : s.Nonempty
    · let liftMap : FaceChain C →ₗ[ZMod 2] FaceChain V :=
        Finsupp.linearCombination _ (liftColorFace K f)
      have onBasis (t : Finset C) : liftMap (simplex t) = liftColorFace K f t := by
        simp [liftMap, simplex]
      let c := ∑ a ∈ s, liftColorFace K f (s.erase a)
      have equivalent : ∑ a ∈ s.attach, liftColorFace K f (s.erase a.val) = c := by
        exact Finset.sum_attach s (fun a => liftColorFace K f (s.erase a))
      have cEq : c = liftMap (boundary (simplex s)) := by
        rw [boundary_simplex, map_sum]
        simp [c, onBasis]
      have prev (a : C) (ha : a ∈ s) := ih (s.erase a) (Finset.erase_ssubset ha)
      have cInside : c ∈ supported (colorFaces K f s (s.card - 1)) := by
        apply Submodule.sum_mem
        intro a ha
        apply support_mono _ (prev a ha).1
        rintro t ⟨valid, card, sub⟩
        exact ⟨valid, card.trans (Finset.card_erase_of_mem ha), sub.trans (Finset.erase_subset _ _)⟩
      have closed : boundary c = 0 := by
        unfold c
        rw [map_sum]
        calc
          _ = ∑ a ∈ s, liftMap (boundary (simplex (s.erase a))) := by
            apply Finset.sum_congr rfl
            intro a ha
            rw [(prev a ha).2.1, boundary_simplex, map_sum]
            simp only [onBasis]
          _ = 0 := by rw [← map_sum, ← map_sum, ← boundary_simplex, boundary_squared, map_zero]
      have candidate := fill s nonempty c cInside closed
      have chosen : liftColorFace K f s = candidate.choose := by
        rw [liftColorFace]
        simp only [ite_eq_left nonempty, equivalent]
        rw [dite_eq_left candidate]
      have inside := candidate.choose_spec.1
      have bd := candidate.choose_spec.2
      refine ⟨chosen ▸ inside, chosen ▸ bd, ?_⟩
      rw [chosen]
      let d := push f candidate.choose
      have dSingle := push_in_one_face K f s candidate.choose inside
      have dRep : d = (d s) • simplex s := by
        ext t
        by_cases eq : t = s
        · subst t
          simp [simplex]
        · have z := (Finsupp.mem_supported' _ _).mp dSingle t (by simpa using eq)
          change d t = 0 at z
          simp [z, simplex, Ne.symm eq]
      have dBoundary : boundary d = boundary (simplex s) := by
        rw [show d = push f candidate.choose from rfl, ← push_boundary, bd, map_sum, boundary_simplex]
        exact Finset.sum_congr rfl (fun a ha => (prev a ha).2.2)
      obtain ⟨a, ha⟩ := nonempty
      have sameCoeff := congrArg (fun q : FaceChain C => q (s.erase a)) dBoundary
      rw [dRep, map_smul, Finsupp.smul_apply, boundary_simplex_coeff s ha, smul_eq_mul, mul_one] at sameCoeff
      change d = simplex s
      rw [dRep, sameCoeff, one_smul]
    · have eq := Finset.not_nonempty_iff_eq_empty.mp nonempty
      subst s
      rw [emptyLift]
      refine ⟨simplex_supported ⟨empty, rfl, by simp⟩, by simp, by simp⟩

/-- 同调彩色 Hall 定理的有限版本。可输出恰好覆盖给定颜色集的真实面。 -/
theorem colorfulHall {K : Set (Finset V)} (empty : ∅ ∈ K) {f : V → C}
    (fill : ColorFilling K f) (s : Finset C) :
    ∃ t ∈ K, t.image f = s := by
  classical
  by_contra missing
  have constructed := liftColorFace_correct empty fill s
  have zero : push f (liftColorFace K f s) ∈ supported (∅ : Set (Finset C)) := by
    apply supportAlong (push f) _ constructed.1
    rintro t ⟨inside, size, sub⟩
    rw [push_simplex]
    split_ifs with equal
    · have image : t.image f = s := Finset.eq_of_subset_of_card_le sub (by omega)
      exact (missing ⟨t, inside, image⟩).elim
    · exact Submodule.zero_mem _
  rw [constructed.2.2] at zero
  have contradiction := (Finsupp.mem_supported' _ _).mp zero s (by simp)
  simp [simplex] at contradiction

end SantaClausChains

#print axioms SantaClausChains.liftColorFace_correct
#print axioms SantaClausChains.colorfulHall
