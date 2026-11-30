import SixthCharge
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Fintype.Prod

namespace SixthSanta

variable {P G : Type*} [Fintype P] [Fintype G] [DecidableEq G]

/-- 当配置目标超过二时，每份配置至少含三件原物品。
只需给每人匹配任意三件合资格物品，其价值就达到目标的一半。 -/
theorem santaClaus_half_aboveTwo {liked : P → Finset G} {big : Finset G} {ε : ℝ} {w}
    (lessOne : ε ≤ 1) (above : 2 < 6 * ε) (h : Feasible liked big ε (6 * ε) w) :
    HasAllocation liked big ε (3 * ε) := by
  classical
  have sizes (p : P) (B : Finset G) (hw : 0 < w p B) : 3 ≤ B.card := by
    have parts := Finset.card_sdiff_add_card_inter B big
    have eq : ((B \ big).card : ℝ) + (B ∩ big).card = B.card := by exact_mod_cast parts
    have tooLarge := (h.allowed p B hw).2
    unfold value at tooLarge
    have bound := mul_le_mul_of_nonneg_right lessOne (show (0 : ℝ) ≤ (B \ big).card by positivity)
    have more : (2 : ℝ) < B.card := by linarith
    exact (Nat.succ_le_of_lt (by exact_mod_cast more : 2 < B.card))
  have halls (U : Finset P) : 3 * U.card ≤ (U.biUnion liked).card := by
    let S := U.biUnion liked
    let price (g : G) : ℝ := if g ∈ S then 1 else 0
    have priceSum : (∑ g, price g) = S.card := by
      unfold price
      rw [← Finset.sum_filter]
      simp
    have upper := pricedColumns (fun _ B => B) h.nonneg h.supply U price
      (fun g => by unfold price; split <;> norm_num)
    rw [priceSum] at upper
    have rows : (3 : ℝ) * U.card ≤ ∑ p ∈ U, ∑ B : Finset G, w p B * (∑ g ∈ B, price g) := by
      calc
        _ = ∑ _p ∈ U, (3 : ℝ) := by simp [mul_comm]
        _ ≤ _ := Finset.sum_le_sum fun p hp => by
          calc
            (3 : ℝ) = 1 * 3 := by norm_num
            _ ≤ (∑ B, w p B) * 3 := mul_le_mul_of_nonneg_right (h.demand p) (by norm_num)
            _ ≤ _ := by
              rw [Finset.sum_mul]
              apply Finset.sum_le_sum
              intro B _
              by_cases hw : 0 < w p B
              · have included : B ⊆ S := fun x hx => Finset.mem_biUnion.mpr
                  ⟨p, hp, (h.allowed p B hw).1 hx⟩
                have exactPrice : (∑ g ∈ B, price g) = B.card := by
                  calc
                    (∑ g ∈ B, price g) = ∑ _g ∈ B, (1 : ℝ) :=
                      Finset.sum_congr rfl fun _ hg => ite_eq_left (included hg)
                    _ = _ := by simp
                rw [exactPrice]
                exact mul_le_mul_of_nonneg_left (by exact_mod_cast sizes p B hw) hw.le
              · have zero : w p B = 0 := le_antisymm (le_of_not_gt hw) (h.nonneg p B)
                simp [zero]
    have goal : (3 : ℝ) * U.card ≤ S.card := rows.trans upper
    exact_mod_cast goal
  have matching : ∃ f : P × Fin 3 → G, Function.Injective f ∧ ∀ x, f x ∈ liked x.1 := by
    apply (Finset.all_card_le_biUnion_card_iff_existsInjective' (fun x : P × Fin 3 => liked x.1)).mp
    intro A
    let V := A.image Prod.fst
    have sub : A ⊆ V ×ˢ (Finset.univ : Finset (Fin 3)) := by
      intro x hx
      exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hx, Finset.mem_univ _⟩
    have cnt := Finset.card_le_card sub
    simp only [Finset.card_product, Finset.card_univ, Fintype.card_fin] at cnt
    have eq : V.biUnion liked = A.biUnion (fun x => liked x.1) := by
      ext r
      simp [V]
    rw [← eq]
    have bound := halls V
    omega
  obtain ⟨slot, injective, legal⟩ := matching
  let give (p : P) := Finset.univ.image (fun k : Fin 3 => slot (p, k))
  refine ⟨give, ?_, ?_⟩
  · intro p
    have count : (give p).card = 3 := by
      unfold give
      rw [Finset.card_image_of_injective _ (fun a b eq => (Prod.mk.inj (injective eq)).2)]
      simp
    have parts := Finset.card_sdiff_add_card_inter (give p) big
    have sum : ((give p \ big).card : ℝ) + (give p ∩ big).card = 3 := by
      rw [count] at parts
      exact_mod_cast parts
    refine ⟨?_, ?_⟩
    · intro g hg
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hg
      exact legal (p, k)
    · have m := mul_le_mul_of_nonneg_right lessOne (show (0 : ℝ) ≤ (give p ∩ big).card by positivity)
      have weighted := congrArg (ε * ·) sum
      rw [mul_add] at weighted
      unfold value
      linarith only [weighted, m]
  · intro p q different
    apply Finset.disjoint_left.mpr
    intro g hp hq
    obtain ⟨a, _, eqa⟩ := Finset.mem_image.mp hp
    obtain ⟨b, _, eqb⟩ := Finset.mem_image.mp hq
    exact different (congrArg Prod.fst (injective (eqa.trans eqb.symm)))

end SixthSanta
