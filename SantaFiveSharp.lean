
import SantaQuotaConfiguration
import SixthCharge
import Mathlib.Algebra.BigOperators.Fin

set_option autoImplicit false

namespace SixthSanta

/-- 五件情形的整数下界直接来自原配置 LP 的五取三。 -/
theorem five_value_three_fifths {P G : Type*} [Fintype P] [Fintype G] [DecidableEq G]
    {liked : P → Finset G} {big : Finset G} {w : P → Finset G → ℝ}
    (h : Feasible liked big (1 / 5) 1 w) : HasAllocation liked big (1 / 5) (3 / 5) :=
  (five_take_three h).value_at_least (by norm_num) (by norm_num)

namespace TightFive

abbrev Group := Option (Fin 5)
abbrev Player := Group × Fin 5
abbrev Item := (Group × Fin 4) ⊕ ((Fin 5 × Fin 5) ⊕ (Fin 5 × Fin 5))

/-- 六个组分别共享四件大物品。两类小物品分别是中心原物品和伴随私有物品。 -/
def largeItem (g : Group) (a : Fin 4) : Item := Sum.inl (g, a)
def originalItem (i j : Fin 5) : Item := Sum.inr (Sum.inl (i, j))
def privateItem (i j : Fin 5) : Item := Sum.inr (Sum.inr (i, j))

def big : Finset Item := Finset.univ.image Sum.inl
def large (g : Group) : Finset Item := Finset.univ.image (largeItem g)
def original (i : Fin 5) : Finset Item := Finset.univ.image (originalItem i)

def small (p : Player) : Finset Item :=
  match p.1 with
  | none => original p.2
  | some i => insert (privateItem i p.2) ((original i).erase (originalItem i p.2))

def accepts (p : Player) : Finset Item := large p.1 ∪ small p

noncomputable def weight (p : Player) (B : Finset Item) : ℝ :=
  (if B = small p then 1 / 5 else 0) +
    ∑ a : Fin 4, if B = {largeItem p.1 a} then 1 / 5 else 0

private theorem large_subset (g : Group) : large g ⊆ big := by
  intro x hx
  obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx
  exact Finset.mem_image_of_mem _ (Finset.mem_univ (g, a))

private theorem original_card (i : Fin 5) : (original i).card = 5 := by
  unfold original
  rw [Finset.card_image_of_injective _]
  · simp
  · intro a b eq
    exact congrArg Prod.snd (Sum.inl.inj (Sum.inr.inj eq))

private theorem original_mem (i j : Fin 5) : originalItem i j ∈ original i :=
  Finset.mem_image_of_mem _ (Finset.mem_univ _)

private theorem private_fresh (i j : Fin 5) : privateItem i j ∉ original i := by
  intro h
  obtain ⟨a, _, eq⟩ := Finset.mem_image.mp h
  cases Sum.inr.inj eq

private theorem small_card (p : Player) : (small p).card = 5 := by
  rcases p with ⟨_ | i, j⟩
  · exact original_card j
  · change (insert (privateItem i j) ((original i).erase (originalItem i j))).card = 5
    rw [Finset.card_insert_of_notMem (fun hx => private_fresh i j (Finset.mem_of_mem_erase hx)),
      Finset.card_erase_of_mem (original_mem i j), original_card]

private theorem original_apart (i : Fin 5) : Disjoint (original i) big := by
  apply Finset.disjoint_left.mpr
  intro x hi hb
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi
  obtain ⟨a, _, eq⟩ := Finset.mem_image.mp hb
  cases eq

private theorem private_not_big (i j : Fin 5) : privateItem i j ∉ big := by
  intro hg
  obtain ⟨a, _, eq⟩ := Finset.mem_image.mp hg
  cases eq

private theorem small_apart (p : Player) : Disjoint (small p) big := by
  rcases p with ⟨_ | i, j⟩
  · exact original_apart j
  · apply Finset.disjoint_left.mpr
    intro x hx hb
    change x ∈ insert (privateItem i j) ((original i).erase (originalItem i j)) at hx
    rcases Finset.mem_insert.mp hx with eq | retained
    · exact private_not_big i j (eq ▸ hb)
    · exact Finset.disjoint_left.mp (original_apart i) (Finset.mem_of_mem_erase retained) hb

private theorem sum_weight (p : Player) (f : Finset Item → ℝ) :
    (∑ B, weight p B * f B) =
      (1 / 5 : ℝ) * f (small p) + ∑ a : Fin 4, (1 / 5 : ℝ) * f {largeItem p.1 a} := by
  classical
  simp only [weight, add_mul, Finset.sum_add_distrib, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_eq_single (small p), Finset.sum_comm]
  · simp
  · intro B _ ne
    simp [ne]
  · simp

private def uses (p : Player) (x : Item) : ℕ :=
  (if x ∈ small p then 1 else 0) + ∑ a : Fin 4, if x ∈ ({largeItem p.1 a} : Finset Item) then 1 else 0

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
/-- 只计算显式名单上的整数出现次数，不枚举配置的幂集。 -/
private theorem uses_bound : ∀ x : Item, (∑ p : Player, uses p x) ≤ 5 := by
  decide

theorem feasible_one : Feasible accepts big (1 / 5) 1 weight := by
  classical
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p B
    unfold weight
    apply add_nonneg
    · split <;> norm_num
    · apply Finset.sum_nonneg
      intro a _
      split <;> norm_num
  · intro p B positive
    by_cases smallEq : B = small p
    · subst B
      have apart := small_apart p
      refine ⟨Finset.subset_union_right, ?_⟩
      unfold value
      rw [Finset.disjoint_iff_inter_eq_empty.mp apart,
        Finset.sdiff_eq_self_iff_disjoint.mpr apart, small_card]
      norm_num
    · have bigEq : ∃ a : Fin 4, B = {largeItem p.1 a} := by
        by_contra! no
        simp [weight, smallEq, no] at positive
      obtain ⟨a, rfl⟩ := bigEq
      have hl : largeItem p.1 a ∈ large p.1 := Finset.mem_image_of_mem _ (Finset.mem_univ _)
      have hb := large_subset p.1 hl
      have empty : ({largeItem p.1 a} : Finset Item) \ big = ∅ :=
        Finset.sdiff_eq_empty_iff_subset.mpr (Finset.singleton_subset_iff.mpr hb)
      refine ⟨Finset.singleton_subset_iff.mpr (Finset.mem_union_left _ hl), ?_⟩
      simp [value, Finset.singleton_inter_of_mem hb, empty]
  · intro p
    have total := sum_weight p (fun _ => 1)
    norm_num [Fin.sum_univ_succ] at total
    exact le_of_eq total.symm
  · intro x
    have oneRow (p : Player) : (∑ B, if x ∈ B then weight p B else 0) =
        (1 / 5 : ℝ) * (uses p x : ℝ) := by
      have line (B : Finset Item) : (if x ∈ B then weight p B else 0) =
          weight p B * (if x ∈ B then 1 else 0) := by split <;> simp_all
      simp_rw [line]
      rw [sum_weight]
      simp only [uses, Nat.cast_add, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
        Finset.mul_sum, mul_add]
    simp_rw [oneRow]
    rw [← Finset.mul_sum]
    have load : (∑ p : Player, (uses p x : ℝ)) ≤ 5 := by exact_mod_cast uses_bound x
    linarith

private theorem onlySmall {B : Finset Item} (p : Player) (sub : B ⊆ accepts p)
    (apart : Disjoint B big) : B ⊆ small p := by
  intro x hx
  rcases Finset.mem_union.mp (sub hx) with hl | hs
  · exact (Finset.disjoint_left.mp apart hx (large_subset p.1 hl)).elim
  · exact hs

/-- 分数最优超过一时，所有正权配置都需要大物品，超过全图大物品总容量。 -/
theorem no_fractional_above_one {T : ℝ} (gt : 1 < T) :
    ¬ ∃ w, Feasible accepts big (1 / 5) T w := by
  classical
  rintro ⟨w, h⟩
  let price (x : Item) : ℝ := if x ∈ big then 1 else 0
  have price_nonneg (x : Item) : 0 ≤ price x := by unfold price; split <;> norm_num
  have priceSum (B : Finset Item) : (∑ x ∈ B, price x) = (B ∩ big).card := by
    unfold price
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter]
    simp
  have priceAll : ∑ x, price x = 24 := by
    rw [priceSum Finset.univ, Finset.univ_inter]
    have count : big.card = 24 := by decide
    norm_num [count]
  have enough (p : Player) (B : Finset Item) (hw : 0 < w p B) :
      (1 : ℝ) ≤ ∑ x ∈ B, price x := by
    rw [priceSum]
    by_contra! smallPrice
    have cardinal : (B ∩ big).card < 1 := by exact_mod_cast smallPrice
    have empty := Finset.card_eq_zero.mp (show (B ∩ big).card = 0 by omega)
    have apart := Finset.disjoint_iff_inter_eq_empty.mpr empty
    have legal := h.allowed p B hw
    have bound := Finset.card_le_card (onlySmall p legal.1 apart)
    rw [small_card] at bound
    have bound' : (B.card : ℝ) ≤ 5 := by exact_mod_cast bound
    have valueB := legal.2
    unfold value at valueB
    rw [empty, Finset.sdiff_eq_self_iff_disjoint.mpr apart] at valueB
    simp only [Finset.card_empty, Nat.cast_zero, zero_add] at valueB
    linarith
  have total := pricedColumns (fun _ B => B) h.nonneg h.supply Finset.univ price price_nonneg
  rw [priceAll] at total
  have each (p : Player) : (1 : ℝ) ≤ ∑ B, w p B * (∑ x ∈ B, price x) := by
    refine (h.demand p).trans (Finset.sum_le_sum fun B _ => ?_)
    by_cases positive : 0 < w p B
    · simpa using mul_le_mul_of_nonneg_left (enough p B positive) positive.le
    · have zero := le_antisymm (le_of_not_gt positive) (h.nonneg p B)
      simp [zero]
  have lower := Finset.sum_le_sum (s := (Finset.univ : Finset Player)) (fun p _ => each p)
  have players : Fintype.card Player = 30 := by decide
  simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, players, mul_one] at lower
  norm_num at lower
  exact (by norm_num : ¬ (30 : ℝ) ≤ 24) (lower.trans total)

/-- 中心组和每个伴随组都有人未分到大物品。 -/
private theorem misses_large (give : Player → Finset Item)
    (legal : ∀ p, give p ⊆ accepts p) (disjoint : ∀ p q, p ≠ q → Disjoint (give p) (give q))
    (g : Group) : ∃ j : Fin 5, Disjoint (give (g, j)) big := by
  classical
  by_contra! none
  have witness (j : Fin 5) : ∃ a : Fin 4, largeItem g a ∈ give (g, j) := by
    have nonempty : (give (g, j) ∩ big).Nonempty := by
      by_contra! empty
      exact none j (Finset.disjoint_iff_inter_eq_empty.mpr empty)
    obtain ⟨x, hx⟩ := nonempty
    obtain ⟨hxGive, hxBig⟩ := Finset.mem_inter.mp hx
    rcases Finset.mem_union.mp (legal (g, j) hxGive) with hl | hs
    · obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hl
      exact ⟨a, hxGive⟩
    · exact (Finset.disjoint_left.mp (small_apart (g, j)) hs hxBig).elim
  choose a ha using witness
  have inj : Function.Injective a := by
    intro i j eq
    by_contra ne
    exact Finset.disjoint_left.mp (disjoint (g, i) (g, j) (fun e => ne (congrArg Prod.snd e)))
      (ha i) (eq.symm ▸ ha j)
  have impossible := Fintype.card_le_of_injective a inj
  simp at impossible

theorem no_more_than_three_fifths {T : ℝ} (gt : (3 / 5 : ℝ) < T) :
    ¬ HasAllocation accepts big (1 / 5) T := by
  classical
  rintro ⟨give, legal, disjoint⟩
  obtain ⟨i, hi⟩ := misses_large give (fun p => (legal p).1) disjoint none
  obtain ⟨j, hj⟩ := misses_large give (fun p => (legal p).1) disjoint (some i)
  have four (p : Player) (apart : Disjoint (give p) big) : 4 ≤ (give p).card := by
    have bound := (legal p).2
    unfold value at bound
    rw [Finset.disjoint_iff_inter_eq_empty.mp apart,
      Finset.sdiff_eq_self_iff_disjoint.mpr apart] at bound
    simp only [Finset.card_empty, Nat.cast_zero, zero_add] at bound
    have strict : (3 : ℝ) < (give p).card := by linarith
    exact (show 3 < (give p).card by exact_mod_cast strict)
  have left : give (none, i) ⊆ original i := onlySmall _ (legal _).1 hi
  have right : give (some i, j) ⊆ insert (privateItem i j) (original i) := by
    refine (onlySmall _ (legal _).1 hj).trans ?_
    intro x hx
    change x ∈ insert (privateItem i j) ((original i).erase (originalItem i j)) at hx
    exact Finset.mem_insert.mpr ((Finset.mem_insert.mp hx).imp id Finset.mem_of_mem_erase)
  have bound := Finset.card_le_card (Finset.union_subset
    (left.trans (Finset.subset_insert _ _)) right)
  have ne : (none : Group) ≠ some i := by simp
  have separate := disjoint (none, i) (some i, j) (fun eq => ne (congrArg Prod.fst eq))
  rw [Finset.card_union_of_disjoint separate] at bound
  have six := Finset.card_insert_le (privateItem i j) (original i)
  rw [original_card] at six
  have a := four _ hi
  have b := four _ hj
  omega

theorem attains_three_fifths : HasAllocation accepts big (1 / 5) (3 / 5) :=
  five_value_three_fifths feasible_one

end TightFive

universe u v

/-- 固定小件价值五分之一、配置 LP 最优为一时，最坏比值恰为五比三。 -/
theorem five_exact_gap :
    (∀ {P : Type u} {G : Type v} [Fintype P] [Fintype G] [DecidableEq G]
      {liked : P → Finset G} {big : Finset G} {w : P → Finset G → ℝ},
      Feasible liked big (1 / 5) 1 w → HasAllocation liked big (1 / 5) (3 / 5)) ∧
    Feasible TightFive.accepts TightFive.big (1 / 5) 1 TightFive.weight ∧
    (∀ T : ℝ, 1 < T → ¬ ∃ w, Feasible TightFive.accepts TightFive.big (1 / 5) T w) ∧
    HasAllocation TightFive.accepts TightFive.big (1 / 5) (3 / 5) ∧
    (∀ T : ℝ, (3 / 5 : ℝ) < T → ¬ HasAllocation TightFive.accepts TightFive.big (1 / 5) T) :=
  ⟨fun {_ _} _ _ _ {_ _ _} => five_value_three_fifths, TightFive.feasible_one,
    fun _ => TightFive.no_fractional_above_one, TightFive.attains_three_fifths,
    fun _ => TightFive.no_more_than_three_fifths⟩

#print axioms five_exact_gap

end SixthSanta
