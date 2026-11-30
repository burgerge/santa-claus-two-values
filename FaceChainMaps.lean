import FiniteFaceChains

namespace SantaClausChains

open scoped BigOperators

variable {V W : Type*} [DecidableEq V] [DecidableEq W]

/-- 非单射的面在规范化链上映为零。 -/
noncomputable def push (f : V → W) : FaceChain V →ₗ[ZMod 2] FaceChain W :=
  Finsupp.linearCombination _ fun s =>
    if (s.image f).card = s.card then simplex (s.image f) else 0

omit [DecidableEq V] in
@[simp] theorem push_simplex (f : V → W) (s : Finset V) :
    push f (simplex s) = if (s.image f).card = s.card then simplex (s.image f) else 0 := by
  simp [push, simplex]

private theorem erasePreservesImage (f : V → W) (s : Finset V) {a b : V}
    (hasB : b ∈ s) (ne : b ≠ a) (same : f a = f b) :
    (s.erase a).image f = s.image f := by
  apply Finset.Subset.antisymm (Finset.image_subset_image (Finset.erase_subset _ _))
  intro w hw
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hw
  by_cases eq : x = a
  · exact Finset.mem_image.mpr ⟨b, Finset.mem_erase.mpr ⟨ne, hasB⟩, same.symm.trans (congrArg f eq).symm⟩
  · exact Finset.mem_image.mpr ⟨x, Finset.mem_erase.mpr ⟨eq, hx⟩, rfl⟩

private theorem eraseImageInj (f : V → W) (s : Finset V) (inj : Set.InjOn f s) {a : V}
    (ha : a ∈ s) : (s.erase a).image f = (s.image f).erase (f a) := by
  ext w
  constructor
  · intro hw
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨ne, inside⟩ := Finset.mem_erase.mp hx
    exact Finset.mem_erase.mpr ⟨fun equal => ne (inj inside ha equal), Finset.mem_image_of_mem _ inside⟩
  · intro hw
    obtain ⟨ne, inImage⟩ := Finset.mem_erase.mp hw
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp inImage
    exact Finset.mem_image.mpr ⟨x, Finset.mem_erase.mpr ⟨fun eq => ne (congrArg f eq), hx⟩, rfl⟩

theorem push_boundary_simplex (f : V → W) (s : Finset V) :
    push f (boundary (simplex s)) = boundary (push f (simplex s)) := by
  rw [boundary_simplex, map_sum, push_simplex]
  by_cases injective : Set.InjOn f s
  · rw [ite_eq_left (Finset.card_image_of_injOn injective), boundary_simplex,
      Finset.sum_image (f := fun z => simplex ((s.image f).erase z)) injective]
    apply Finset.sum_congr rfl
    intro a ha
    have sub : Set.InjOn f (s.erase a : Finset V) := injective.mono (Finset.erase_subset _ _)
    rw [push_simplex, ite_eq_left (Finset.card_image_of_injOn sub), eraseImageInj f s injective ha]
  · have unequal : (s.image f).card ≠ s.card := fun same => injective (Finset.card_image_iff.mp same)
    rw [ite_eq_right unequal, map_zero]
    have repeated : ∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ f a = f b := by
      unfold Set.InjOn at injective
      push Not at injective
      obtain ⟨a, ha, b, hb, fab, ab⟩ := injective
      exact ⟨a, ha, b, hb, ab, fab⟩
    obtain ⟨a, ha, b, hb, ne, equal⟩ := repeated
    let term (x : V) := push f (simplex (s.erase x))
    change ∑ x ∈ s, term x = 0
    have sameTerms : term a = term b := by
      simp only [term, push_simplex, erasePreservesImage f s hb (Ne.symm ne) equal,
        erasePreservesImage f s ha ne equal.symm, Finset.card_erase_of_mem ha,
        Finset.card_erase_of_mem hb]
    have zeroRest : ∀ x ∈ (s.erase a).erase b, term x = 0 := by
      intro x hx
      have xb := (Finset.mem_erase.mp hx).1
      have xa := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
      have ha' := Finset.mem_erase.mpr ⟨Ne.symm xa, ha⟩
      have hb' := Finset.mem_erase.mpr ⟨Ne.symm xb, hb⟩
      have no : (Finset.image f (s.erase x)).card ≠ (s.erase x).card := by
        intro same
        exact ne (Finset.card_image_iff.mp same ha' hb' equal)
      simp [term, no]
    rw [← Finset.sum_erase_add _ _ ha,
      ← Finset.sum_erase_add _ _ (Finset.mem_erase.mpr ⟨Ne.symm ne, hb⟩),
      Finset.sum_eq_zero zeroRest, zero_add, sameTerms]
    ext t
    exact CharTwo.add_self_eq_zero (term b t)

/-- 颜色投影和复形收缩均可使用这条链映射恒等式。 -/
theorem push_boundary (f : V → W) (c : FaceChain V) :
    push f (boundary c) = boundary (push f c) := by
  have eq : (push f).comp boundary = boundary.comp (push f) := by
    apply basis_to_all
    exact push_boundary_simplex f
  exact LinearMap.congr_fun eq c

omit [DecidableEq V] in
/-- 复形顶点映射保持链的支持。允许映射合并同一面内的顶点。 -/
theorem push_support (f : V → W) {source : Set (Finset V)} {target : Set (Finset W)}
    (images : ∀ s ∈ source, s.image f ∈ target) {c : FaceChain V}
    (hc : c ∈ supported source) : push f c ∈ supported target := by
  apply supportAlong (push f) _ hc
  intro s hs
  rw [push_simplex]
  split_ifs
  · exact simplex_supported (images s hs)
  · exact Submodule.zero_mem _

omit [DecidableEq V] in
theorem push_compose {X : Type*} [DecidableEq X] (f : V → W) (g : W → X) (c : FaceChain V) :
    push g (push f c) = push (g ∘ f) c := by
  have maps : (push g).comp (push f) = push (g ∘ f) := by
    apply basis_to_all
    intro s
    change push g (push f (simplex s)) = push (g ∘ f) (simplex s)
    rw [push_simplex, push_simplex, ← Finset.image_image]
    by_cases same : (s.image f).card = s.card
    · rw [ite_eq_left same, push_simplex, same]
    · have changed : ((s.image f).image g).card ≠ s.card := by
        have one := Finset.card_image_le (s := s) (f := f)
        have two := Finset.card_image_le (s := s.image f) (f := g)
        omega
      rw [ite_eq_right same, map_zero, ite_eq_right changed]
  exact LinearMap.congr_fun maps c

theorem push_fixes_on {faces : Set (Finset V)} (f : V → V) {c : FaceChain V}
    (hc : c ∈ supported faces) (pointwise : ∀ s ∈ faces, ∀ v ∈ s, f v = v) :
    push f c = c := by
  let agreement := LinearMap.ker (push f - LinearMap.id)
  have all : supported faces ≤ agreement := by
    unfold supported
    rw [Finsupp.supported_eq_span_single]
    apply Submodule.span_le.mpr
    rintro _ ⟨s, hs, rfl⟩
    change push f (simplex s) - simplex s = 0
    have image : s.image f = s := by
      ext v
      rw [Finset.mem_image]
      constructor
      · rintro ⟨u, hu, eq⟩
        exact ((pointwise s hs u hu).symm.trans eq) ▸ hu
      · intro hv
        exact ⟨v, hv, pointwise s hs v hv⟩
    rw [push_simplex, image, ite_eq_left rfl, sub_self]
  exact sub_eq_zero.mp (all hc)

/-- 真正的面级收缩将大复形中的填充带回小复形。 -/
theorem fillRetract {smallCycles smallFillers : Set (Finset V)}
    {largeCycles largeFillers : Set (Finset W)} (incl : V → W) (back : W → V)
    (forward : ∀ s ∈ smallCycles, s.image incl ∈ largeCycles)
    (reverse : ∀ s ∈ largeFillers, s.image back ∈ smallFillers)
    (identity : ∀ s ∈ smallCycles, ∀ v ∈ s, back (incl v) = v)
    (fill : ∀ c ∈ supported largeCycles, boundary c = 0 →
      ∃ b ∈ supported largeFillers, boundary b = c)
    {c : FaceChain V} (hc : c ∈ supported smallCycles) (cycle : boundary c = 0) :
    ∃ b ∈ supported smallFillers, boundary b = c := by
  obtain ⟨b, hb, bd⟩ := fill (push incl c) (push_support incl forward hc) (by
    rw [← push_boundary, cycle, map_zero])
  refine ⟨push back b, push_support back reverse hb, ?_⟩
  rw [← push_boundary, bd, push_compose]
  exact push_fixes_on (back ∘ incl) hc identity

end SantaClausChains

#print axioms SantaClausChains.push_boundary
#print axioms SantaClausChains.fillRetract
