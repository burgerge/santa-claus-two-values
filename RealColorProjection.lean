import RealFaceSupport

namespace RealFaceChains

variable {V C : Type*} [LinearOrder V] [LinearOrder C]

/-- 保序的顶点映射在有向链上发送有效面，重复颜色的面映为零。 -/
noncomputable def push (f : V → C) : Chain V →ₗ[ℝ] Chain C := by
  classical
  exact Finsupp.linearCombination _ fun s =>
    if Set.InjOn f s then simplex (s.image f) else 0

omit [LinearOrder V] in
open scoped Classical in
@[simp] theorem push_simplex (f : V → C) (s : Finset V) :
    push f (simplex s) = if Set.InjOn f s then simplex (s.image f) else 0 := by
  simp [push, simplex]

private theorem orientation_image (f : V → C) (monotone : Monotone f)
    (v : V) (s : Finset V) (injective : Set.InjOn f s) (fresh : f v ∉ s.image f) :
    orient (f v) (s.image f) = orient v s := by
  unfold orient
  rw [Finset.filter_image]
  have filterEq : s.filter (fun x => f x < f v) = s.filter (· < v) := by
    ext x
    simp only [Finset.mem_filter]
    refine and_congr_right fun hx => ⟨?_, ?_⟩
    · exact fun h => lt_of_not_ge fun h' => not_lt_of_ge (monotone h') h
    · intro h
      exact lt_of_le_of_ne (monotone h.le) fun same => fresh
        (Finset.mem_image.mpr ⟨x, hx, same⟩)
  rw [filterEq, Finset.card_image_of_injOn (injective.mono (Finset.filter_subset _ _))]

private theorem push_cone_simplex (f : V → C) (monotone : Monotone f) (v : V) (s : Finset V) :
    push f (cone v (simplex s)) = cone (f v) (push f (simplex s)) := by
  classical
  rw [cone_simplex, push_simplex]
  by_cases has : v ∈ s
  · rw [ite_eq_left has, map_zero]
    by_cases injective : Set.InjOn f s
    · rw [ite_eq_left injective, cone_simplex, ite_eq_left (Finset.mem_image_of_mem f has)]
    · rw [ite_eq_right injective, map_zero]
  · rw [ite_eq_right has, map_smul, push_simplex]
    by_cases injective : Set.InjOn f s
    · rw [ite_eq_left injective, cone_simplex]
      by_cases duplicate : f v ∈ s.image f
      · have failed : ¬Set.InjOn f (↑(insert v s) : Set V) := by
          intro enlarged
          obtain ⟨u, hu, same⟩ := Finset.mem_image.mp duplicate
          exact has ((enlarged (Finset.mem_insert_self v s) (Finset.mem_insert_of_mem hu)
            same.symm).symm ▸ hu)
        rw [ite_eq_left duplicate, ite_eq_right failed, smul_zero]
      · have enlarged : Set.InjOn f (↑(insert v s) : Set V) := by
          intro a ha b hb equal
          rcases Finset.mem_insert.mp ha with haEq | haS
          · rcases Finset.mem_insert.mp hb with hbEq | hbS
            · exact haEq.trans hbEq.symm
            · exact (duplicate (Finset.mem_image.mpr ⟨b, hbS,
                equal.symm.trans (congrArg f haEq)⟩)).elim
          · rcases Finset.mem_insert.mp hb with hbEq | hbS
            · exact (duplicate (Finset.mem_image.mpr ⟨a, haS,
                equal.trans (congrArg f hbEq)⟩)).elim
            · exact injective haS hbS equal
        rw [ite_eq_right duplicate, ite_eq_left enlarged, Finset.image_insert,
          orientation_image f monotone v s injective duplicate]
    · have failed : ¬Set.InjOn f (↑(insert v s) : Set V) :=
        fun enlarged => injective (enlarged.mono (Finset.subset_insert _ _))
      rw [ite_eq_right injective, ite_eq_right failed, map_zero, smul_zero]

theorem push_cone (f : V → C) (monotone : Monotone f) (v : V) (c : Chain V) :
    push f (cone v c) = cone (f v) (push f c) := by
  have eq : (push f).comp (cone v) = (cone (f v)).comp (push f) :=
    extendFromBasis _ _ (push_cone_simplex f monotone v)
  exact LinearMap.congr_fun eq c

private theorem push_boundary_simplex (f : V → C) (monotone : Monotone f) (s : Finset V) :
    push f (boundary (fun _ => 1) (simplex s)) =
      boundary (fun _ => 1) (push f (simplex s)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert v s fresh ih =>
    have eq : cone v (simplex s) = orient v s • simplex (insert v s) := by simp [fresh]
    have source := boundary_cone (fun _ => 1) v (simplex s)
    have target := boundary_cone (fun _ => 1) (f v) (push f (simplex s))
    have bridge := congrArg (push f) source
    rw [map_add, push_cone f monotone v (boundary (fun _ => 1) (simplex s)), ih, one_smul] at bridge
    rw [one_smul, ← push_cone f monotone v (simplex s)] at target
    have same := add_right_cancel (bridge.trans target.symm)
    simp only [eq, map_smul] at same
    apply sub_eq_zero.mp
    have vanish := congrArg (fun t => t - orient v s •
      boundary (fun _ => 1) (push f (simplex (insert v s)))) same
    rw [sub_self, ← smul_sub] at vanish
    exact (smul_eq_zero.mp vanish).resolve_left (pow_ne_zero _ (by norm_num))

theorem push_boundary (f : V → C) (monotone : Monotone f) (c : Chain V) :
    push f (boundary (fun _ => 1) c) = boundary (fun _ => 1) (push f c) := by
  have eq : (push f).comp (boundary (fun _ => 1)) =
      (boundary (fun _ => 1)).comp (push f) :=
    extendFromBasis _ _ (push_boundary_simplex f monotone)
  exact LinearMap.congr_fun eq c

end RealFaceChains
