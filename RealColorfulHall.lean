import RealColorProjection
import Mathlib.Data.Finset.Attach

namespace RealFaceChains

variable {V C : Type*} [LinearOrder V] [LinearOrder C]

def colorFaces (K : Set (Finset V)) (f : V → C) (s : Finset C) (n : ℕ) :
    Set (Finset V) :=
  {t | t ∈ K ∧ t.card = n ∧ t.image f ⊆ s}

def ColorFilling (K : Set (Finset V)) (f : V → C) : Prop :=
  ∀ s : Finset C, s.Nonempty → ∀ c ∈ supported (colorFaces K f s (s.card - 1)),
    boundary (fun _ => 1) c = 0 →
      ∃ b ∈ supported (colorFaces K f s s.card), boundary (fun _ => 1) b = c

noncomputable def liftColorFace (K : Set (Finset V)) (f : V → C) (s : Finset C) : Chain V := by
  classical
  exact if s.Nonempty then
    let c := ∑ a ∈ s.attach, orient a.val s • liftColorFace K f (s.erase a.val)
    if h : ∃ b ∈ supported (colorFaces K f s s.card), boundary (fun _ => 1) b = c
    then h.choose else 0
  else simplex ∅
termination_by s.card
decreasing_by
  exact Finset.card_erase_lt_of_mem a.property

private theorem boundary_coefficient (s : Finset C) {a : C} (ha : a ∈ s) :
    (boundary (fun _ => 1) (simplex s)) (s.erase a) = orient a s := by
  rw [boundary_simplex, Finsupp.finsetSum_apply, Finset.sum_eq_single a]
  · simp [simplex]
  · intro b hb ne
    have different : s.erase b ≠ s.erase a :=
      fun eq => ne (Finset.erase_injOn s hb ha eq)
    simp [simplex, different]
  · exact fun h => (h ha).elim

omit [LinearOrder V] in
private theorem push_in_one_face (K : Set (Finset V)) (f : V → C)
    (s : Finset C) (c : Chain V) (h : c ∈ supported (colorFaces K f s s.card)) :
    push f c ∈ supported ({s} : Set (Finset C)) := by
  classical
  apply supportAlong (push f) _ h
  rintro t ⟨_, size, sub⟩
  rw [push_simplex]
  split
  next injective =>
    have same : (t.image f).card = t.card := Finset.card_image_of_injOn injective
    have image : t.image f = s := Finset.eq_of_subset_of_card_le sub (by omega)
    rw [image]
    exact simplex_supported (Set.mem_singleton s)
  next => exact Submodule.zero_mem _

/-- 递归提升颜色单纯形，保持实系数边界及颜色投影。 -/
theorem liftColorFace_correct {K : Set (Finset V)} (empty : ∅ ∈ K) {f : V → C}
    (mono : Monotone f) (fill : ColorFilling K f) (s : Finset C) :
    liftColorFace K f s ∈ supported (colorFaces K f s s.card) ∧
      boundary (fun _ => 1) (liftColorFace K f s) =
        ∑ a ∈ s, orient a s • liftColorFace K f (s.erase a) ∧
      push f (liftColorFace K f s) = simplex s := by
  classical
  refine Finset.strongInductionOn s ?_
  intro s ih
  next =>
    by_cases nonempty : s.Nonempty
    · let liftMap : Chain C →ₗ[ℝ] Chain V := Finsupp.linearCombination _ (liftColorFace K f)
      have onBasis (t : Finset C) : liftMap (simplex t) = liftColorFace K f t := by
        simp [liftMap, simplex]
      let c := ∑ a ∈ s, orient a s • liftColorFace K f (s.erase a)
      have equivalent : (∑ a ∈ s.attach, orient a.val s • liftColorFace K f (s.erase a.val)) = c :=
        Finset.sum_attach s (fun a => orient a s • liftColorFace K f (s.erase a))
      have prev (a : C) (ha : a ∈ s) := ih (s.erase a) (Finset.erase_ssubset ha)
      have cInside : c ∈ supported (colorFaces K f s (s.card - 1)) := by
        apply Submodule.sum_mem
        intro a ha
        apply Submodule.smul_mem
        apply support_mono _ (prev a ha).1
        rintro t ⟨valid, card, sub⟩
        exact ⟨valid, card.trans (Finset.card_erase_of_mem ha), sub.trans (Finset.erase_subset _ _)⟩
      have closed : boundary (fun _ => 1) c = 0 := by
        unfold c
        rw [map_sum]
        simp only [map_smul]
        calc
          _ = ∑ a ∈ s, orient a s • liftMap (boundary (fun _ => 1) (simplex (s.erase a))) := by
            apply Finset.sum_congr rfl
            intro a ha
            rw [(prev a ha).2.1, boundary_simplex, map_sum]
            simp only [map_smul, mul_one, onBasis]
          _ = 0 := by
            have together :
                (∑ a ∈ s, orient a s • liftMap (boundary (fun _ => 1) (simplex (s.erase a)))) =
                  liftMap (boundary (fun _ => 1) (boundary (fun _ => 1) (simplex s))) := by
              rw [boundary_simplex (fun _ => 1) s]
              simp only [mul_one, map_sum, map_smul]
            rw [together, boundary_squared, map_zero]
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
      have dBoundary : boundary (fun _ => 1) d = boundary (fun _ => 1) (simplex s) := by
        rw [show d = push f candidate.choose from rfl, ← push_boundary f mono, bd, map_sum,
          boundary_simplex]
        simp only [map_smul, mul_one]
        exact Finset.sum_congr rfl (fun a ha => congrArg (orient a s • ·) (prev a ha).2.2)
      obtain ⟨a, ha⟩ := nonempty
      have coeff := congrArg (fun q : Chain C => q (s.erase a)) dBoundary
      rw [dRep, map_smul, Finsupp.smul_apply, boundary_coefficient s ha, smul_eq_mul] at coeff
      have unit : d s = 1 :=
        mul_right_cancel₀ (pow_ne_zero _ (by norm_num : (-1 : ℝ) ≠ 0))
          (coeff.trans (one_mul _).symm)
      change d = simplex s
      rw [dRep, unit, one_smul]
    · have eq := Finset.not_nonempty_iff_eq_empty.mp nonempty
      subst s
      have lifts : liftColorFace K f ∅ = simplex ∅ := by rw [liftColorFace]; simp
      rw [lifts]
      exact ⟨simplex_supported ⟨empty, rfl, Finset.empty_subset _⟩, by simp, by simp⟩

theorem colorfulHall {K : Set (Finset V)} (empty : ∅ ∈ K) {f : V → C}
    (mono : Monotone f) (fill : ColorFilling K f) (s : Finset C) :
    ∃ t ∈ K, t.image f = s := by
  classical
  by_contra missing
  have constructed := liftColorFace_correct empty mono fill s
  have zero : push f (liftColorFace K f s) ∈ supported (∅ : Set (Finset C)) := by
    apply supportAlong (push f) _ constructed.1
    rintro t ⟨inside, size, sub⟩
    rw [push_simplex]
    split
    next injective =>
      have bound : (t.image f).card = t.card := Finset.card_image_of_injOn injective
      have image : t.image f = s := Finset.eq_of_subset_of_card_le sub (by omega)
      exact (missing ⟨t, inside, image⟩).elim
    next => exact Submodule.zero_mem _
  rw [constructed.2.2] at zero
  have contradiction := (Finsupp.mem_supported' _ _).mp zero s (by simp)
  simp [simplex] at contradiction

end RealFaceChains
