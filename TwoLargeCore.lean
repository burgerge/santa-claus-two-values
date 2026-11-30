import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.IntervalCases
import Mathlib.Basic.Real.Basic
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Prod

namespace SantaTwo
open Finset
open scoped BigOperators

def loss (y : ℝ) : ℝ := (1-y)*(3*y-1)

/-- 恒等式给出两种取等情形：三个人取三分之二，或四个人各取一半。 -/
theorem core_bound {P : Type*} (H : Finset P) (y : P → ℝ)
    (mass : ∑ i ∈ H, y i ≤ 2) :
    (∑ i ∈ H, loss (y i)) < 1 ∨
    (H.card = 3 ∧ ∀ i ∈ H, y i = 2/3) ∨
    (H.card = 4 ∧ ∀ i ∈ H, y i = 1/2) := by
  classical
  have sqsum (t : ℝ) : 0 ≤ ∑ i ∈ H, (y i-t)^2 :=
    sum_nonneg (fun i _ => sq_nonneg (y i-t))
  have flat (t : ℝ) (h : ∑ i ∈ H, (y i-t)^2 = 0) :
      ∀ i ∈ H, y i = t := by
    intro i hi
    have hz := (sum_eq_zero_iff_of_nonneg (fun j (_ : j ∈ H) => sq_nonneg (y j-t))).mp h i hi
    nlinarith
  by_cases sz : H.card ≤ 3
  · have eq : (∑ i ∈ H, loss (y i)) =
        (H.card : ℝ)/3 - 3*(∑ i ∈ H, (y i-2/3)^2) := by
      calc
        _ = ∑ i ∈ H, ((1/3:ℝ)-3*(y i-2/3)^2) := by
          apply sum_congr rfl; intro i _; unfold loss; ring
        _ = _ := by rw [sum_sub_distrib,← mul_sum]; simp; ring
    have sc : (H.card : ℝ) ≤ 3 := by exact_mod_cast sz
    by_cases lt : (∑ i ∈ H, loss (y i)) < 1
    · exact Or.inl lt
    · right; left
      have hc : (H.card : ℝ) = 3 := by linarith [sqsum (2/3)]
      exact ⟨by exact_mod_cast hc, flat _ (by linarith [sqsum (2/3)])⟩
  · have sc : (4:ℝ) ≤ H.card := by exact_mod_cast (show 4 ≤ H.card by omega)
    have eq : (∑ i ∈ H, loss (y i)) = (∑ i ∈ H, y i) -
        (H.card : ℝ)/4 - 3*(∑ i ∈ H, (y i-1/2)^2) := by
      calc
        _ = ∑ i ∈ H, (y i-(1/4:ℝ)-3*(y i-1/2)^2) := by
          apply sum_congr rfl; intro i _; unfold loss; ring
        _ = _ := by simp only [sum_sub_distrib,← mul_sum, sum_const,nsmul_eq_mul]; ring
    by_cases lt : (∑ i ∈ H, loss (y i)) < 1
    · exact Or.inl lt
    · right; right
      have hc : (H.card : ℝ) = 4 := by linarith [sqsum (1/2)]
      exact ⟨by exact_mod_cast hc, flat _ (by linarith [sqsum (1/2)])⟩

/-- 六个一半边际的总量为三，原期望界失效。 -/
example : 1 < 6 * loss (1/2) := by norm_num [loss]

section Hall
variable {P S : Type*} [Fintype P] [DecidableEq P] [DecidableEq S]

/-- 余下参与者的正部总量小于一时，分数容量蕴含整数双份 Hall 条件。 -/
theorem hall_of_loss_lt (y : P → ℝ) (friends : P → Finset S)
    (recipients : Finset P)
    (cap : ∀ U : Finset P, 3*((U.card : ℝ)-∑ i ∈ U, y i) ≤ ((U.biUnion friends).card : ℝ))
    (budget : (∑ i ∈ univ \ recipients, max 0 (3*y i-1)) < 1)
    (U : Finset P) (sub : U ⊆ univ \ recipients) :
    2*U.card ≤ (U.biUnion friends).card := by
  have h₁ := sum_le_sum (s := U) (fun i _ => le_max_right (0 : ℝ) (3*y i-1))
  have h₂ := sum_le_sum_of_subset_of_nonneg (f := fun i => max 0 (3*y i-1)) sub
    (fun i _ _ => le_max_left _ _)
  have h₃ : (∑ i ∈ U, (3*y i-1)) < 1 := lt_of_le_of_lt (h₁.trans h₂) budget
  rw [sum_sub_distrib, ← mul_sum] at h₃
  simp only [sum_const,nsmul_eq_mul,mul_one] at h₃
  by_contra! hn
  have smaller : ((U.biUnion friends).card : ℝ)+1 ≤ 2*(U.card : ℝ) := by
    exact_mod_cast (show (U.biUnion friends).card+1 ≤ 2*U.card by omega)
  linarith [cap U]

/-- 将每人两份的 Hall 容量条件还原为带标号、互异的小物品分配。 -/
theorem assign_two (friends : P → Finset S)
    (cap : ∀ U : Finset P, 2*U.card ≤ (U.biUnion friends).card) :
    ∃ f : P × Fin 2 → S, Function.Injective f ∧ ∀ x, f x ∈ friends x.1 := by
  classical
  apply (Finset.all_card_le_biUnion_card_iff_existsInjective' (fun x : P × Fin 2 => friends x.1)).mp
  intro A
  let V := A.image Prod.fst
  have sub : A ⊆ V ×ˢ (univ : Finset (Fin 2)) := by
    intro x hx
    exact mem_product.mpr ⟨mem_image_of_mem _ hx,mem_univ _⟩
  have cnt := card_le_card sub
  simp only [card_product,card_univ,Fintype.card_fin] at cnt
  have eq : V.biUnion friends = A.biUnion (fun x => friends x.1) := by
    ext r
    simp [V]
  rw [← eq]
  have := cap V
  omega
end Hall

/-- 给定大物品匹配的凸组合，未获大物品的权重满足逐人边际的期望恒等式。 -/
theorem expected_budget {P K : Type*} [Fintype P] [Fintype K] [DecidableEq P]
    (rec : K → Finset P) (w : K → ℝ) (y a : P → ℝ)
    (tot : ∑ k, w k = 1)
    (marg : ∀ i, (∑ k, if i ∈ rec k then w k else 0) = y i) :
    (∑ k, w k * ∑ i ∈ univ \ rec k, a i) = ∑ i, (1-y i)*a i := by
  classical
  have line (k : K) : (∑ i ∈ univ \ rec k, a i) =
      ∑ i, (if i ∈ rec k then 0 else a i) := by
    rw [Finset.sum_ite]
    simp only [sum_const_zero, zero_add]
    congr 1
    ext i; simp
  simp_rw [line,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro i _
  have split (k : K) :
      w k * (if i ∈ rec k then 0 else a i) =
      (w k - (if i ∈ rec k then w k else 0))*a i := by
    split_ifs <;> simp
  simp_rw [split]
  rw [← sum_mul,sum_sub_distrib,tot,marg]

/-- 失败的双份 Hall 见证至多含 3k-1 人，k 是大物品总用量的上界。 -/
theorem small_obstruction (n z k : ℕ) (largeUse : ℝ)
    (cap : 3*((n : ℝ)-largeUse) ≤ z) (mass : largeUse ≤ k)
    (fails : z < 2*n) : n < 3*k ∧ z < 6*k-2 := by
  have hn : (n : ℝ) < 3*(k : ℝ) := by
    have hz : (z : ℝ) < 2*(n : ℝ) := by exact_mod_cast fails
    linarith
  have nat : n < 3*k := by exact_mod_cast hn
  omega

/-- 三人边界：选掉两人后，单人有足够邻居，较大集合由总容量保证。 -/
theorem thirds_hall (n N : ℕ) (singleton : n = 1 → 2 ≤ N)
    (cap : 3*n ≤ N+2) : 2*n ≤ N := by omega

/-- 四人边界：余下两名半权者，惟一需要单独排除的是两人合计不足四件。 -/
theorem halves_hall (n N h : ℕ) (few : h ≤ 2) (sub : h ≤ n)
    (pair : n = 2 → h = 2 → 4 ≤ N)
    (cap : 6*n ≤ 2*N+3*h) : 2*n ≤ N := by omega

/-- Edmonds 奇集约束的局部算术。m 是小物品数，s 是落在集内的单个副本数。 -/
theorem odd_cut_budget (m s : ℕ) (odd : Odd (m+s)) (A E : ℝ) (pos : 0 ≤ A)
    (globalCap : E ≤ 2*(m : ℝ)/3)
    (localOne : m = 1 → s = 0 → E ≤ 2*A/3)
    (localTwo : m = 2 → s = 1 → E ≤ 4*A/3+2/3)
    (degrees : 2*(E-A) ≤ (m : ℝ)+s-(m : ℝ)/3) :
    2*(E-A) ≤ (m : ℝ)+s-1 := by
  obtain ⟨q,hq⟩ := odd
  by_cases hm : 3 ≤ m
  · have : (3:ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have upper : m ≤ 2 := by omega
  interval_cases m
  · have : (1:ℝ) ≤ s := by exact_mod_cast (show 1 ≤ s by omega)
    norm_num at globalCap ⊢
    linarith
  · by_cases zero : s = 0
    · subst s; have h := localOne rfl rfl; norm_num; linarith
    · have : (2:ℝ) ≤ s := by exact_mod_cast (show 2 ≤ s by omega)
      norm_num at globalCap ⊢; linarith

  · by_cases one : s = 1
    · subst s; have h := localTwo rfl rfl
      norm_num at globalCap ⊢; linarith
    · have : (3:ℝ) ≤ s := by exact_mod_cast (show 3 ≤ s by omega)
      norm_num at globalCap ⊢; linarith

/-- 两个非空的大物品候选组，合起来至少有两件时，能跨组各取一件。 -/
theorem distinct_across {G : Type*} [DecidableEq G] (A B : Finset G)
    (ha : A.Nonempty) (hb : B.Nonempty) (two : 2 ≤ (A ∪ B).card) :
    ∃ a ∈ A, ∃ b ∈ B, a ≠ b := by
  classical
  by_contra! same
  obtain ⟨a,ha⟩ := ha
  obtain ⟨b,hb⟩ := hb
  have eq := same a ha b hb
  have sub : A ∪ B ⊆ {a} := by
    intro c hc
    rcases mem_union.mp hc with h|h
    · exact mem_singleton.mpr ((same c h b hb).trans eq.symm)
    · exact mem_singleton.mpr (same a ha c h).symm
  have hh := card_le_card sub
  simp only [card_singleton] at hh
  omega

/-- 两个坏对如有公共参与者，三人的全部邻居落在同一组三件物品中。 -/
theorem overlaps_force_small_union {S : Type*} [DecidableEq S] (A B C : Finset S)
    (degree : 3 ≤ A.card) (ab : (A ∪ B).card < 4) (ac : (A ∪ C).card < 4) :
    (A ∪ B ∪ C).card ≤ 3 := by
  have e₁ : A = A ∪ B := Finset.eq_of_subset_of_card_le Finset.subset_union_left (by omega)
  have e₂ : A = A ∪ C := Finset.eq_of_subset_of_card_le Finset.subset_union_left (by omega)
  rw [← e₁,← e₂]
  rw [← e₁] at ab
  omega
/-- 三件大物品的期望损失严格小于二，因而最多差一个小物品名额。 -/
theorem three_loss_bound {P : Type*} (H : Finset P) (y : P → ℝ)
    (mass : ∑ i ∈ H, y i ≤ 3) : (∑ i ∈ H, loss (y i)) < 2 := by
  have point (v : ℝ) : loss v ≤ (7/13:ℝ)*v := by
    unfold loss
    nlinarith [sq_nonneg (26*v-15)]
  have h := sum_le_sum (s := H) (fun i _ => point (y i))
  rw [← mul_sum] at h
  linarith

/-- 将共同的一个虚拟物品加入物理邻居集，补足亏一的所有 Hall 条件。 -/
theorem one_extra_slot {P S : Type*} [Fintype P] [DecidableEq P] [DecidableEq S]
    (friends : P → Finset S)
    (cap : ∀ U : Finset P, 2*U.card ≤ (U.biUnion friends).card+1) :
    ∃ f : P × Fin 2 → Option S, Function.Injective f ∧
      ∀ a, ∀ j, f a = some j → j ∈ friends a.1 := by
  classical
  let inc : S ↪ Option S := ⟨some, fun _ _ h => Option.some.inj h⟩
  let extend (i : P) := insert none ((friends i).map inc)
  have memSome (A : Finset S) (j : S) : some j ∈ A.map inc ↔ j ∈ A := Finset.mem_map' inc
  have extended (U : Finset P) : 2*U.card ≤ (U.biUnion extend).card := by
    by_cases emp : U = ∅
    · simp [emp]
    obtain ⟨i,hi⟩ := Finset.nonempty_iff_ne_empty.mpr emp
    have eq : (U.biUnion extend) = insert none ((U.biUnion friends).map inc) := by
      ext x
      cases x with
      | none =>
        simp only [Finset.mem_biUnion,extend,Finset.mem_insert_self,iff_true]
        exact ⟨i,hi,trivial⟩
      | some j => simp only [Finset.mem_biUnion,extend,Finset.mem_insert,
          Option.some_ne_none,false_or,memSome]
    rw [eq, Finset.card_insert_of_notMem, Finset.card_map]
    · exact cap U
    · simp [inc]
  obtain ⟨f,inj,inside⟩ := assign_two extend extended
  refine ⟨f,inj,?_⟩
  intro a j hj
  have h := inside a
  rw [hj] at h
  simpa only [extend,Finset.mem_insert,Option.some_ne_none,false_or,memSome] using h

/-- 每一布尔量指定一件实物的接受者。前两位选择组内的大物品受领人，
后六位选择小物品给行或给列，所得按三分之一计。 -/
def fourGridScore (row col a b c d e f : Bool) : Nat :=
  let v (x : Bool) : Nat := if x then 1 else 0
  let r₀ := 3*v row + v a + v b + v c
  let r₁ := 3*v (!row) + v d + v e + v f
  let c₀ := 3*v col + v (!a) + v (!d) + v (!e)
  let c₁ := 3*v (!col) + v (!b) + v (!c) + v (!f)
  min r₀ (min r₁ (min c₀ c₁))

/-- 四人、两件大物品、六件小物品的实例，整数最优最低所得恰为三分之二。 -/
theorem four_grid_exact :
    (∀ row col a b c d e f, fourGridScore row col a b c d e f ≤ 2) ∧
    (∃ row col a b c d e f, fourGridScore row col a b c d e f = 2) := by
  decide

#print axioms four_grid_exact
#print axioms three_loss_bound
#print axioms one_extra_slot
#print axioms core_bound
#print axioms hall_of_loss_lt
#print axioms assign_two
#print axioms expected_budget
#print axioms small_obstruction
#print axioms thirds_hall
#print axioms halves_hall
#print axioms odd_cut_budget
#print axioms distinct_across
#print axioms overlaps_force_small_union
end SantaTwo
