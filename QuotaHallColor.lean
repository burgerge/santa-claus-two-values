
import QuotaHallComplex
import Mathlib.Analysis.Real.Sqrt

set_option autoImplicit false

namespace QuotaHall

open RealFaceChains

variable {V C G : Type*} [Fintype V] [LinearOrder V] [Fintype C] [LinearOrder C]
variable [Fintype G] [LinearOrder G]

/-- 每色总权为一，长度二倍配额减一，即可选出包含所有颜色的真实 Hall 面。 -/
theorem colorful_quotas (r : ℕ) (hr : 1 ≤ r)
    (items : V → Finset G) (f : V → C) (mono : Monotone f) (w : V → ℝ)
    (positive : ∀ v, 0 < w v)
    (size : ∀ v, (items v).card = 2 * r - 1)
    (rows : ∀ c, (∑ v, if f v = c then w v else 0) = 1)
    (capacity : ∀ g, (∑ v, if g ∈ items v then w v else 0) ≤ 1) :
    ∃ t ∈ faces items r, t.image f = Finset.univ := by
  classical
  apply colorfulHall (faces_empty items r) mono _ Finset.univ
  intro S inhabited c hc cycle
  let active : Set V := {v | f v ∈ S}
  let a (v : V) := if f v ∈ S then Real.sqrt (w v) else 0
  have active_eq (n : ℕ) : activeItemFaces (faces items r) active n =
      colorFaces (faces items r) f S n := by
    ext t
    simp only [activeItemFaces, colorFaces, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hK, hs, ha⟩
      exact ⟨hK, hs, fun _ hg => by
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hg
        exact ha v hv⟩
    · rintro ⟨hK, hs, ha⟩
      exact ⟨hK, hs, fun v hv => ha (Finset.mem_image_of_mem f hv)⟩
  have square (v : V) : a v ^ 2 = if f v ∈ S then w v else 0 := by
    by_cases h : f v ∈ S <;> simp [a, h, Real.sq_sqrt (positive v).le]
  have total : (∑ v, a v ^ 2) = (S.card : ℝ) := by
    simp_rw [square]
    calc
      _ = ∑ v, ∑ p ∈ S, if f v = p then w v else 0 := by
        apply Finset.sum_congr rfl
        intro v _
        by_cases h : f v ∈ S
        · rw [ite_eq_left h, Finset.sum_eq_single_of_mem (f v) h]
          · simp
          · intro p _ hp
            simp [Ne.symm hp]
        · rw [ite_eq_right h]
          symm
          apply Finset.sum_eq_zero
          intro p hp
          simp [show f v ≠ p from fun he => h (he.symm ▸ hp)]
      _ = _ := by rw [Finset.sum_comm]; simp [rows]
  have bounded (g : G) : itemMass items a g ≤ 1 := by
    unfold itemMass
    refine (Finset.sum_le_sum fun v _ => ?_).trans (capacity g)
    rw [square]
    by_cases h : g ∈ items v <;> by_cases k : f v ∈ S <;> simp [h, k, (positive v).le]
  have massSum : (∑ g, itemMass items a g) = ((2 * r - 1 : ℕ) : ℝ) * S.card := by
    simp only [sum_itemMass, size, ← Finset.mul_sum, total]
  let n := S.card - 1
  have hn : n + 1 = S.card := by have := Finset.card_pos.mpr inhabited; omega
  have eEq : r * (n + 1) - 1 = r * n + (r - 1) := by rw [Nat.mul_succ]; omega
  have arithmetic : (↑(r * n) : ℝ) + ((↑(r * (n + 1) - 1) : ℝ) - ↑(r * n)) *
      (∑ v, a v ^ 2) < ∑ g, itemMass items a g := by
    rw [total, massSum, eEq, ← hn]
    have twice : 1 ≤ 2 * r := by omega
    push_cast [Nat.cast_sub hr, Nat.cast_sub twice]
    have rpos : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
    nlinarith only [rpos]
  have nz : ∀ v ∈ active, a v ≠ 0 := by
    intro v hv
    exact by simpa only [a, ite_eq_left (show f v ∈ S from hv)] using
      (Real.sqrt_pos.2 (positive v)).ne'
  have out : ∀ v ∉ active, a v = 0 := by
    intro v hv
    exact ite_eq_right hv
  rw [← active_eq n] at hc
  obtain ⟨b, hb, eq⟩ := fills_from_item_carrier (faces items r) active (fun {_ _} sub legal => faces_down items r sub legal)
    items (faceBasis items r) r n a (face_itemCarrier items r) bounded nz out arithmetic c hc cycle
  rw [hn, active_eq] at hb
  exact ⟨b, hb, eq⟩

/-- 把全色 Hall 面的匹配按玩家还原成互不相交的实物配额。 -/
theorem distribute_color_quotas (r : ℕ) (hr : 1 ≤ r)
    (items : V → Finset G) (f : V → C) (mono : Monotone f) (w : V → ℝ)
    (positive : ∀ v, 0 < w v) (size : ∀ v, (items v).card = 2 * r - 1)
    (rows : ∀ c, (∑ v, if f v = c then w v else 0) = 1)
    (capacity : ∀ g, (∑ v, if g ∈ items v then w v else 0) ≤ 1) :
    ∃ give : C → Finset G,
      (∀ c, (give c).card = r ∧ ∃ v, f v = c ∧ give c ⊆ items v) ∧
      (∀ c d, c ≠ d → Disjoint (give c) (give d)) := by
  classical
  obtain ⟨t, ht, covers⟩ := colorful_quotas r hr items f mono w positive size rows capacity
  obtain ⟨m, injective, hm⟩ := allocate_slots items r ht
  have available (c : C) : ∃ v ∈ t, f v = c :=
    Finset.mem_image.mp (covers.symm ▸ Finset.mem_univ c)
  choose label inT labelColor using available
  let key (c : C) (i : Fin r) : ↥(slots r t) :=
    ⟨(label c, i), Finset.mem_product.mpr ⟨inT c, Finset.mem_univ _⟩⟩
  let give (c : C) := Finset.univ.image (fun i => m (key c i))
  refine ⟨give, ?_, ?_⟩
  · intro c
    have counted : (give c).card = r := by
      unfold give
      rw [Finset.card_image_of_injective _]
      · simp
      · intro i j eq
        exact congrArg (fun x : ↥(slots r t) => x.val.2) (injective eq)
    refine ⟨counted, label c, labelColor c, ?_⟩
    intro g hg
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hg
    exact hm (key c i)
  · intro c d distinct
    apply Finset.disjoint_left.mpr
    intro g hgc hgd
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hgc
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hgd
    have eq := congrArg (fun x : ↥(slots r t) => x.val.1) (injective (hi.trans hj.symm))
    apply distinct
    rw [← labelColor c, ← labelColor d]
    exact congrArg f eq

#print axioms distribute_color_quotas

end QuotaHall
