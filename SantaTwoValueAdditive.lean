
import SantaEightHighTarget
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Fintype.Sigma

set_option autoImplicit false

namespace SixthSanta

variable {P G : Type*} [Fintype P] [Fintype G] [DecidableEq G]

omit [Fintype P] in
/-- 同一个玩家的槽编号互异，任意子集的大小不超过编号上界。 -/
private theorem tagged_slot_count [DecidableEq P] (n : P → ℕ)
    (A : Finset (Σ p, Fin (n p))) (p : P) (k : ℕ)
    (bound : ∀ v ∈ A, v.1 = p → v.2.val < k) :
    (A.filter fun v => v.1 = p).card ≤ k := by
  let U := A.filter fun v => v.1 = p
  have inj : Set.InjOn (fun v : Σ p, Fin (n p) => v.2.val) U := by
    rintro ⟨a,i⟩ hs ⟨b,j⟩ ht h
    have ha : a = p := (Finset.mem_filter.mp hs).2
    have hb : b = p := (Finset.mem_filter.mp ht).2
    subst a
    subst b
    exact congrArg (Sigma.mk p) (Fin.ext h)
  have inside : U.image (fun v => v.2.val) ⊆ Finset.range k := by
    intro i hi
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hi
    exact Finset.mem_range.mpr (bound v (Finset.mem_filter.mp hv).1 (Finset.mem_filter.mp hv).2)
  simpa [Finset.card_image_of_injOn inj] using Finset.card_le_card inside

/-- 给每人同时取整总物品负载及大物品负载。大件槽和普通槽共用同一条 Hall 割。 -/
private theorem two_threshold_matching {liked : P → Finset G} {big : Finset G} {ε T : ℝ}
    {w : P → Finset G → ℝ} (h : Feasible liked big ε T w)
    (n b : P → ℕ) (bn : ∀ p, b p ≤ n p)
    (total : ∀ p, (n p : ℝ) ≤ classMass w p Finset.univ)
    (large : ∀ p, (b p : ℝ) ≤ classMass w p big) :
    ∃ give : P → Finset G,
      (∀ p, give p ⊆ liked p ∧ (give p).card = n p ∧ b p ≤ (give p ∩ big).card) ∧
      ∀ p q, p ≠ q → Disjoint (give p) (give q) := by
  classical
  let X := Σ p, Fin (n p)
  let menu (x : X) := if x.2.val < b x.1 then liked x.1 ∩ big else liked x.1
  have hall (A : Finset X) : A.card ≤ (A.biUnion menu).card := by
    let N := A.biUnion menu
    let price (g : G) : ℝ := if g ∈ N then 1 else 0
    let part (p : P) := (A.filter fun x => x.1 = p).card
    have partSum : (∑ p, part p) = A.card := by
      unfold part
      simp only [Finset.card_filter]
      rw [Finset.sum_comm]
      simp
    have col := pricedColumns (fun _ B => B) h.nonneg h.supply Finset.univ price
      (fun g => by unfold price; split <;> norm_num)
    have priceSum : ∑ g, price g = N.card := by
      unfold price
      rw [← Finset.sum_filter]
      simp
    rw [priceSum] at col
    have rowFor (p : P) (L : Finset G) (sub : liked p ∩ L ⊆ N) :
        classMass w p L ≤ ∑ B : Finset G, w p B * (∑ g ∈ B, price g) := by
      unfold classMass
      apply Finset.sum_le_sum
      intro B _
      by_cases hw : 0 < w p B
      · apply mul_le_mul_of_nonneg_left _ hw.le
        have included : B ∩ L ⊆ B.filter (· ∈ N) := by
          intro g hg
          obtain ⟨hgB, hgL⟩ := Finset.mem_inter.mp hg
          exact Finset.mem_filter.mpr ⟨hgB, sub (Finset.mem_inter.mpr
            ⟨(h.allowed p B hw).1 hgB, hgL⟩)⟩
        have calcPrice : (∑ g ∈ B, price g) = (B.filter (· ∈ N)).card := by
          unfold price
          rw [← Finset.sum_filter]
          simp
        rw [calcPrice]
        exact_mod_cast Finset.card_le_card included
      · simp [le_antisymm (le_of_not_gt hw) (h.nonneg p B)]
    have row (p : P) : (part p : ℝ) ≤
        ∑ B : Finset G, w p B * (∑ g ∈ B, price g) := by
      by_cases general : ∃ x ∈ A, x.1 = p ∧ b x.1 ≤ x.2.val
      · obtain ⟨x, hx, hp, bound⟩ := general
        have inside : liked p ∩ Finset.univ ⊆ N := by
          intro g hg
          have hm : g ∈ menu x := by
            unfold menu
            rw [ite_eq_right (not_lt_of_ge bound), hp]
            exact (Finset.mem_inter.mp hg).1
          exact Finset.mem_biUnion.mpr ⟨x, hx, hm⟩
        have count : part p ≤ n p :=
          tagged_slot_count n A p (n p) fun x _ hx => hx ▸ x.2.isLt
        exact (show (part p : ℝ) ≤ n p by exact_mod_cast count).trans
          ((total p).trans (rowFor p Finset.univ inside))
      · by_cases alive : ∃ x ∈ A, x.1 = p
        · obtain ⟨x, hx, hp⟩ := alive
          have must (v : X) (hv : v ∈ A) (hvP : v.1 = p) : v.2.val < b v.1 := by
            exact lt_of_not_ge fun hge => general ⟨v, hv, hvP, hge⟩
          have inside : liked p ∩ big ⊆ N := by
            intro g hg
            have hm : g ∈ menu x := by
              unfold menu
              rw [ite_eq_left (must x hx hp), hp]
              exact hg
            exact Finset.mem_biUnion.mpr ⟨x, hx, hm⟩
          have count : part p ≤ b p :=
            tagged_slot_count n A p (b p) fun v hv hp' => hp' ▸ must v hv hp'
          exact (show (part p : ℝ) ≤ b p by exact_mod_cast count).trans
            ((large p).trans (rowFor p big inside))
        · have empty : A.filter (fun x => x.1 = p) = ∅ := by
            apply Finset.eq_empty_iff_forall_notMem.mpr
            intro v hv
            exact alive ⟨v, (Finset.mem_filter.mp hv).1, (Finset.mem_filter.mp hv).2⟩
          have noPart : part p = 0 := by simp [part, empty]
          rw [noPart, Nat.cast_zero]
          apply Finset.sum_nonneg
          intro B _
          exact mul_nonneg (h.nonneg p B) (Finset.sum_nonneg fun g _ => by
            unfold price
            split <;> norm_num)
    have rows := Finset.sum_le_sum (s := (Finset.univ : Finset P)) fun p _ => row p
    have count : (∑ p, (part p : ℝ)) = A.card := by exact_mod_cast partSum
    rw [count] at rows
    exact_mod_cast rows.trans col
  obtain ⟨m, injective, hm⟩ :=
    (Finset.all_card_le_biUnion_card_iff_existsInjective' menu).mp hall
  let give (p : P) := (Finset.univ : Finset (Fin (n p))).image fun i => m ⟨p, i⟩
  refine ⟨give, ?_, ?_⟩
  · intro p
    have giveInj : Function.Injective (fun i : Fin (n p) => m ⟨p, i⟩) := by
      intro i j eq
      exact Fin.ext (congrArg (fun x : X => x.2.val) (injective eq))
    have exactN : (give p).card = n p := by
      simp [give, Finset.card_image_of_injective _ giveInj]
    refine ⟨?_, exactN, ?_⟩
    · intro g hg
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hg
      have legal := hm ⟨p, i⟩
      unfold menu at legal
      split at legal
      · exact (Finset.mem_inter.mp legal).1
      · exact legal
    · let forced (i : Fin (b p)) := m ⟨p, ⟨i.val, i.isLt.trans_le (bn p)⟩⟩
      have forcedInj : Function.Injective forced := by
        intro i j eq
        exact Fin.ext (congrArg (fun x : X => x.2.val) (injective eq))
      have sub : Finset.univ.image forced ⊆ give p ∩ big := by
        intro g hg
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hg
        have isLarge := hm (⟨p, ⟨i.val, i.isLt.trans_le (bn p)⟩⟩ : X)
        have memBig : forced i ∈ big :=
          (Finset.mem_inter.mp (by simpa [menu, i.isLt, forced] using isLarge :
            forced i ∈ liked p ∩ big)).2
        exact Finset.mem_inter.mpr
          ⟨Finset.mem_image.mpr ⟨⟨i.val, i.isLt.trans_le (bn p)⟩, Finset.mem_univ _, rfl⟩,
            memBig⟩
      simpa [Finset.card_image_of_injective _ forcedInj] using Finset.card_le_card sub
  · intro p q hd
    apply Finset.disjoint_left.mpr
    intro g hp hq
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hp
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hq
    exact hd (congrArg (fun x : X => x.1) (injective (hi.trans hj.symm)))

/-- 两值模型的加法取整，每人的价值至多损失一。 -/
theorem additive_rounding {liked : P → Finset G} {big : Finset G} {ε T : ℝ}
    {w : P → Finset G → ℝ} (εnonneg : 0 ≤ ε) (εle : ε ≤ 1)
    (h : Feasible liked big ε T w) (Tnonneg : 0 ≤ T) :
    HasAllocation liked big ε (T - 1) := by
  classical
  let L := fun p => classMass w p big
  let N := fun p => classMass w p Finset.univ
  let b := fun p => ⌊L p⌋₊
  let n := fun p => ⌊N p⌋₊
  have Lnonneg (p : P) : 0 ≤ L p := Finset.sum_nonneg fun B _ =>
    mul_nonneg (h.nonneg p B) (by positivity)
  have LN (p : P) : L p ≤ N p := by
    apply Finset.sum_le_sum
    intro B _
    apply mul_le_mul_of_nonneg_left _ (h.nonneg p B)
    rw [Finset.inter_univ]
    exact_mod_cast (Finset.card_le_card Finset.inter_subset_left : (B ∩ big).card ≤ B.card)
  obtain ⟨give, legal, distinct⟩ := two_threshold_matching h n b
    (fun p => Nat.floor_mono (LN p))
    (fun p => Nat.floor_le ((Lnonneg p).trans (LN p)))
    (fun p => Nat.floor_le (Lnonneg p))
  refine ⟨give, fun p => ⟨(legal p).1, ?_⟩, distinct⟩
  have valEq (B : Finset G) : value ε big B = ε * B.card + (1 - ε) * (B ∩ big).card := by
    have cnt := Finset.card_sdiff_add_card_inter B big
    have eq : ((B \ big).card : ℝ) + (B ∩ big).card = B.card := by exact_mod_cast cnt
    unfold value
    have eq' := congrArg (fun a : ℝ => ε * a) eq
    nlinarith only [eq']
  have fractional : T ≤ ε * N p + (1 - ε) * L p := by
    calc
      T = 1 * T := by ring
      _ ≤ (∑ B, w p B) * T := mul_le_mul_of_nonneg_right (h.demand p) Tnonneg
      _ ≤ ∑ B, w p B * value ε big B := by
        rw [Finset.sum_mul]
        apply Finset.sum_le_sum
        intro B _
        by_cases pos : 0 < w p B
        · exact mul_le_mul_of_nonneg_left (h.allowed p B pos).2 pos.le
        · simp [le_antisymm (le_of_not_gt pos) (h.nonneg p B)]
      _ = _ := by
        unfold N L classMass
        simp only [valEq, Finset.inter_univ, Finset.mul_sum, mul_add, Finset.sum_add_distrib]
        congr 1 <;> apply Finset.sum_congr rfl <;> intro B _ <;> ring
  have first := mul_le_mul_of_nonneg_left (Nat.lt_floor_add_one (N p)).le εnonneg
  have second := mul_le_mul_of_nonneg_left (Nat.lt_floor_add_one (L p)).le (sub_nonneg.mpr εle)
  have bn : (b p : ℝ) ≤ ((give p) ∩ big).card := by exact_mod_cast (legal p).2.2
  have third := mul_le_mul_of_nonneg_left bn (sub_nonneg.mpr εle)
  change ε * N p ≤ ε * ((n p : ℝ) + 1) at first
  change (1 - ε) * L p ≤ (1 - ε) * ((b p : ℝ) + 1) at second
  rw [valEq, (legal p).2.1]
  nlinarith only [fractional, first, second, third]

#print axioms additive_rounding

end SixthSanta
