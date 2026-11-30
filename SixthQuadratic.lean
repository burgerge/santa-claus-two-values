import SixthConfiguration
import Mathlib.Tactic.Ring

namespace SixthSanta

variable {V G : Type*} [Fintype V] [Fintype G] [DecidableEq G]

omit [Fintype V] in
/-- 一个物品诱导的加权完全图，其二次型由这件物品的总负载控制。 -/
theorem cliqueQuadratic (S : Finset V) (a x : V → ℝ) :
    (∑ u ∈ S, ∑ v ∈ S, (a v * x u - a u * x v)^2) ≤
      2 * (∑ v ∈ S, (a v)^2) * (∑ u ∈ S, (x u)^2) := by
  have expand (u v : V) :
      (a v * x u - a u * x v)^2 =
        x u ^ 2 * a v ^ 2 + a u ^ 2 * x v ^ 2 - 2 * (a u * x u) * (a v * x v) := by
    ring
  simp_rw [expand, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  simp_rw [← Finset.sum_mul]
  simp only [← Finset.mul_sum]
  have square := sq_nonneg (∑ u ∈ S, a u * x u)
  nlinarith only [square]

/-- 对应真实物品冲突的图能量。已经删去的边无需重新加入图中。 -/
theorem conflictQuadratic (items : V → Finset G) (a x : V → ℝ)
    (adj : V → V → Prop) [DecidableRel adj] (rank : ℕ)
    (conflict : ∀ u v, adj u v → (items u ∩ items v).Nonempty)
    (size : ∀ u, (items u).card ≤ rank)
    (capacity : ∀ g, (∑ u, if g ∈ items u then (a u)^2 else 0) ≤ 1) :
    (∑ u, ∑ v, if adj u v then (a v * x u - a u * x v)^2 else 0) ≤
      2 * rank * ∑ u, (x u)^2 := by
  classical
  let users (g : G) := Finset.univ.filter (fun u => g ∈ items u)
  let e (u v : V) := (a v * x u - a u * x v)^2
  have dominated (u v : V) :
      (if adj u v then e u v else 0) ≤
        ∑ g, if g ∈ items u ∧ g ∈ items v then e u v else 0 := by
    by_cases edge : adj u v
    · obtain ⟨g, hg⟩ := conflict u v edge
      rw [ite_eq_left edge]
      calc
        e u v = (if g ∈ items u ∧ g ∈ items v then e u v else 0) := by
          simp [Finset.mem_inter.mp hg]
        _ ≤ _ := by
          apply Finset.single_le_sum (f := fun t =>
            if t ∈ items u ∧ t ∈ items v then e u v else 0)
          · intro t _
            split <;> simp [e, sq_nonneg]
          · exact Finset.mem_univ g
    · rw [ite_eq_right edge]
      exact Finset.sum_nonneg fun g _ => by split <;> simp [e, sq_nonneg]
  have rearrange :
      (∑ u, ∑ v, ∑ g, if g ∈ items u ∧ g ∈ items v then e u v else 0) =
        ∑ g, ∑ u ∈ users g, ∑ v ∈ users g, e u v := by
    have inner (u : V) :
        (∑ v, ∑ g, if g ∈ items u ∧ g ∈ items v then e u v else 0) =
          ∑ g, ∑ v, if g ∈ items u ∧ g ∈ items v then e u v else 0 :=
      Finset.sum_comm
    simp_rw [inner]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro g _
    simp only [users, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro u _
    by_cases hu : g ∈ items u <;> simp [hu]
  have upper (g : G) : (∑ u ∈ users g, ∑ v ∈ users g, e u v) ≤
      2 * (∑ u ∈ users g, (x u)^2) := by
    have cap : (∑ v ∈ users g, (a v)^2) ≤ 1 := by
      simpa only [users, Finset.sum_filter] using capacity g
    have sign : 0 ≤ (∑ u ∈ users g, (x u)^2) := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have bound := cliqueQuadratic (users g) a x
    change _ ≤ _ at bound
    exact bound.trans (by nlinarith only [mul_le_mul_of_nonneg_right cap sign])
  calc
    (∑ u, ∑ v, if adj u v then (a v * x u - a u * x v)^2 else 0) ≤
        ∑ u, ∑ v, ∑ g, if g ∈ items u ∧ g ∈ items v then e u v else 0 :=
      Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => dominated u v
    _ = ∑ g, ∑ u ∈ users g, ∑ v ∈ users g, e u v := rearrange
    _ ≤ ∑ g, 2 * (∑ u ∈ users g, (x u)^2) := Finset.sum_le_sum fun g _ => upper g
    _ = ∑ u, 2 * ((items u).card : ℝ) * (x u)^2 := by
      simp only [users, Finset.sum_filter, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro u _
      simp_rw [mul_ite, mul_zero]
      rw [← Finset.sum_filter]
      simp [mul_comm, mul_left_comm]
    _ ≤ 2 * rank * ∑ u, (x u)^2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun u _ => by
        have bound : ((items u).card : ℝ) ≤ rank := by exact_mod_cast size u
        gcongr

/-- 对称冲突只按一个方向计数，得到秩乘以切片平方范数的能量界。 -/
theorem orderedConflictQuadratic [LinearOrder V] (items : V → Finset G) (a x : V → ℝ)
    (adj : V → V → Prop) [DecidableRel adj] (rank : ℕ)
    (sym : ∀ ⦃u v⦄, adj u v → adj v u)
    (conflict : ∀ u v, adj u v → (items u ∩ items v).Nonempty)
    (size : ∀ u, (items u).card ≤ rank)
    (capacity : ∀ g, (∑ u, if g ∈ items u then (a u)^2 else 0) ≤ 1) :
    (∑ u, ∑ v, if u < v ∧ adj u v then (a v * x u - a u * x v)^2 else 0) ≤
      rank * ∑ u, (x u)^2 := by
  let e (u v : V) := (a v * x u - a u * x v)^2
  have edgeSym (u v : V) : e v u = e u v := by unfold e; ring
  have split (u v : V) : (if adj u v then e u v else 0) =
      (if u < v ∧ adj u v then e u v else 0) + (if v < u ∧ adj u v then e u v else 0) := by
    rcases lt_trichotomy u v with h | h | h
    · simp [h, not_lt_of_ge h.le]
    · subst v
      simp [e]
    · simp [h, not_lt_of_ge h.le]
  have reversed : (∑ u, ∑ v, if v < u ∧ adj u v then e u v else 0) =
      ∑ u, ∑ v, if u < v ∧ adj u v then e u v else 0 := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro u _
    apply Finset.sum_congr rfl
    intro v _
    rw [edgeSym]
    by_cases h : adj u v
    · simp [h, sym h]
    · have reverse : ¬adj v u := fun hvu => h (sym hvu)
      simp [h, reverse]
  have bound := conflictQuadratic items a x adj rank conflict size capacity
  change (∑ u, ∑ v, if adj u v then e u v else 0) ≤ 2 * rank * ∑ u, (x u)^2 at bound
  simp_rw [split, Finset.sum_add_distrib, reversed] at bound
  linarith

end SixthSanta
