import SixthCharge
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Fintype.Prod

namespace SixthSanta

variable {P G : Type*} [Fintype P] [Fintype G] [DecidableEq G]

/-- 一个人的分数配置在指定物品集合内的总边际负载。 -/
noncomputable def classMass (w : P → Finset G → ℝ) (p : P) (S : Finset G) : ℝ :=
  ∑ B : Finset G, w p B * ((B ∩ S).card : ℝ)

private theorem classHall {liked : P → Finset G} {big : Finset G} {ε T : ℝ} {w}
    (h : Feasible liked big ε T w) (S : Finset G) (U : Finset P) (k : ℕ)
    (mass : ∀ p ∈ U, (k : ℝ) ≤ classMass w p S) :
    k * U.card ≤ (U.biUnion (fun p => liked p ∩ S)).card := by
  classical
  let N := U.biUnion (fun p => liked p ∩ S)
  let price (g : G) : ℝ := if g ∈ N then 1 else 0
  have eqPrice (p : P) (hp : p ∈ U) (B : Finset G) (hw : 0 < w p B) :
      ∑ g ∈ B, price g = ((B ∩ S).card : ℝ) := by
    have same (g : G) (hg : g ∈ B) : (g ∈ N) ↔ (g ∈ S) := by
      constructor
      · intro hn
        obtain ⟨q, _, hq⟩ := Finset.mem_biUnion.mp hn
        exact (Finset.mem_inter.mp hq).2
      · intro hs
        exact Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_inter.mpr ⟨(h.allowed p B hw).1 hg, hs⟩⟩
    calc
      _ = ∑ g ∈ B, if g ∈ S then (1 : ℝ) else 0 :=
        Finset.sum_congr rfl fun g hg => if_congr (same g hg) rfl rfl
      _ = _ := by rw [← Finset.sum_filter, Finset.filter_mem_eq_inter]; simp
  have row (p : P) (hp : p ∈ U) :
      (∑ B : Finset G, w p B * (∑ g ∈ B, price g)) = classMass w p S := by
    apply Finset.sum_congr rfl
    intro B _
    by_cases hw : 0 < w p B
    · rw [eqPrice p hp B hw]
    · simp [le_antisymm (le_of_not_gt hw) (h.nonneg p B)]
  have cap := pricedColumns (fun _ B => B) h.nonneg h.supply U price
    (fun g => by unfold price; split <;> norm_num)
  have priceTotal : ∑ g, price g = (N.card : ℝ) := by
    unfold price
    rw [← Finset.sum_filter]
    simp
  rw [Finset.sum_congr rfl row, priceTotal] at cap
  have rows : (k : ℝ) * (U.card : ℝ) ≤ ∑ p ∈ U, classMass w p S := by
    simpa [mul_comm] using Finset.sum_le_sum mass
  exact_mod_cast rows.trans cap

omit [Fintype G] in
private theorem slots {Q : Type*} [Fintype Q] (liked : Q → Finset G) (k : ℕ)
    (hall : ∀ U : Finset Q, k * U.card ≤ (U.biUnion liked).card) :
    ∃ f : Q × Fin k → G, Function.Injective f ∧ ∀ x, f x ∈ liked x.1 := by
  classical
  apply (Finset.all_card_le_biUnion_card_iff_existsInjective' (fun x : Q × Fin k => liked x.1)).mp
  intro A
  let U := A.image Prod.fst
  have sub : A ⊆ U ×ˢ (Finset.univ : Finset (Fin k)) := by
    intro x hx
    exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hx, Finset.mem_univ _⟩
  have cnt := Finset.card_le_card sub
  simp only [Finset.card_product, Finset.card_univ, Fintype.card_fin] at cnt
  have imageUnion : U.biUnion liked = A.biUnion (fun x => liked x.1) := by
    ext g
    simp [U]
  rw [← imageUnion]
  exact cnt.trans (by simpa [Nat.mul_comm] using hall U)

/-- 大件分数负载不足一的参与者，若各有至少四单位小件负载，就可以按类型分别匹配。 -/
theorem eight_from_marginal_quotas {liked : P → Finset G} {big : Finset G} {ε T : ℝ} {w}
    (h : Feasible liked big ε T w)
    (quota : ∀ p, classMass w p big < 1 → 4 ≤ classMass w p (Finset.univ \ big))
    (bigValue : T / 2 ≤ 1) (smallValue : T / 2 ≤ 4 * ε) :
    HasAllocation liked big ε (T / 2) := by
  classical
  let small : Finset G := Finset.univ \ big
  let canBig (p : P) : Prop := 1 ≤ classMass w p big
  have matchClass (S : Finset G) (tag : P → Prop) [DecidablePred tag] (k : ℕ)
      (mass : ∀ p, tag p → (k : ℝ) ≤ classMass w p S) :
      ∃ f : {p // tag p} × Fin k → G, Function.Injective f ∧
        ∀ x, f x ∈ liked x.1.val ∩ S := by
    apply slots (fun p : {p // tag p} => liked p.val ∩ S) k
    intro U
    let V : Finset P := U.image Subtype.val
    have sameCount : V.card = U.card := Finset.card_image_of_injective _ Subtype.val_injective
    have sameUnion : V.biUnion (fun p => liked p ∩ S) =
        U.biUnion (fun p => liked p.val ∩ S) := by
      ext g
      simp [V]
    rw [← sameCount, ← sameUnion]
    exact classHall h S V k fun p hp => by
      obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hp
      exact mass q.val q.property
  obtain ⟨large, largeInj, largeLegal⟩ :=
    matchClass big canBig 1 (fun _ hp => by simpa using hp)
  obtain ⟨little, littleInj, littleLegal⟩ :=
    matchClass small (fun p => ¬canBig p) 4 (fun p hp => by simpa using quota p (lt_of_not_ge hp))
  let give (p : P) : Finset G :=
    if hp : canBig p then {large (⟨p, hp⟩, 0)}
    else Finset.univ.image (fun k : Fin 4 => little (⟨p, hp⟩, k))
  have bigMember (p : P) (a : canBig p) (g : G) (hg : g ∈ give p) :
      g = large (⟨p, a⟩, 0) := by
    simpa [give, a] using hg
  have littleMember (p : P) (a : ¬canBig p) (g : G) (hg : g ∈ give p) :
      ∃ k : Fin 4, little (⟨p, a⟩, k) = g := by
    have hg' : g ∈ Finset.univ.image (fun k : Fin 4 => little (⟨p, a⟩, k)) := by
      simpa [give, a] using hg
    obtain ⟨k, _, eq⟩ := Finset.mem_image.mp hg'
    exact ⟨k, eq⟩
  have large_mem (p : P) (a : canBig p) : large (⟨p, a⟩, 0) ∈ big :=
    (Finset.mem_inter.mp (largeLegal (⟨p, a⟩, 0))).2
  have little_not_mem (p : P) (a : ¬canBig p) (k : Fin 4) :
      little (⟨p, a⟩, k) ∉ big :=
    (Finset.mem_sdiff.mp (Finset.mem_inter.mp (littleLegal (⟨p, a⟩, k))).2).2
  have sameClass (p q : P) (g : G) (hp : g ∈ give p) (hq : g ∈ give q) : p = q := by
    by_cases a : canBig p <;> by_cases b : canBig q
    · exact congrArg (fun x => x.1.val)
        (largeInj ((bigMember p a g hp).symm.trans (bigMember q b g hq)))
    · obtain ⟨k, eq⟩ := littleMember q b g hq
      exact False.elim (little_not_mem q b k ((eq.trans (bigMember p a g hp)).symm ▸ large_mem p a))
    · obtain ⟨k, eq⟩ := littleMember p a g hp
      exact False.elim (little_not_mem p a k ((eq.trans (bigMember q b g hq)).symm ▸ large_mem q b))
    · obtain ⟨j, hj⟩ := littleMember p a g hp
      obtain ⟨k, hk⟩ := littleMember q b g hq
      exact congrArg (fun x => x.1.val) (littleInj (hj.trans hk.symm))
  refine ⟨give, ?_, fun p q diff => Finset.disjoint_left.mpr fun {g} hp hq =>
    diff (sameClass p q g hp hq)⟩
  intro p
  by_cases hp : canBig p
  · simp only [give, dite_eq_left hp]
    obtain ⟨legal, isBig⟩ := Finset.mem_inter.mp (largeLegal (⟨p, hp⟩, 0))
    refine ⟨Finset.singleton_subset_iff.mpr legal, ?_⟩
    simpa [value, Finset.singleton_inter_of_mem isBig, Finset.sdiff_eq_empty_iff_subset.mpr
      (Finset.singleton_subset_iff.mpr isBig)] using bigValue
  · let A := Finset.univ.image (fun k : Fin 4 => little (⟨p, hp⟩, k))
    have count : A.card = 4 := by
      unfold A
      rw [Finset.card_image_of_injective _ (fun j k eq => (Prod.mk.inj (littleInj eq)).2)]
      simp
    have sub : A ⊆ liked p ∩ small := by
      intro g hg
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hg
      exact littleLegal (⟨p, hp⟩, k)
    have disjoint : Disjoint A big := Finset.disjoint_left.mpr fun g hg hb =>
      (Finset.mem_sdiff.mp (Finset.mem_inter.mp (sub hg)).2).2 hb
    have eq : give p = A := by simp [give, hp, A]
    refine ⟨eq ▸ sub.trans Finset.inter_subset_left, ?_⟩
    rw [eq, value, Finset.disjoint_iff_inter_eq_empty.mp disjoint,
      Finset.sdiff_eq_self_iff_disjoint.mpr disjoint, count]
    simpa [mul_comm] using smallValue

/-- 若每份分数配置以大件四单位、小件一单位计至少八单位，则可给每人一件大件或四件小件。 -/
theorem eight_from_class_totals {liked : P → Finset G} {big : Finset G} {ε T : ℝ} {w}
    (h : Feasible liked big ε T w)
    (enough : ∀ p B, 0 < w p B → 8 ≤ 4 * (B ∩ big).card + (B \ big).card)
    (bigValue : T / 2 ≤ 1) (smallValue : T / 2 ≤ 4 * ε) :
    HasAllocation liked big ε (T / 2) := by
  classical
  apply eight_from_marginal_quotas h _ bigValue smallValue
  intro p upper
  let small : Finset G := Finset.univ \ big

  have same (B : Finset G) : B ∩ small = B \ big := by
    ext g
    simp [small]
  have budget : (8 : ℝ) ≤ 4 * classMass w p big + classMass w p small := by
    calc
      _ ≤ (∑ B : Finset G, w p B) * 8 :=
        by simpa using mul_le_mul_of_nonneg_right (h.demand p) (by norm_num : (0 : ℝ) ≤ 8)
      _ = ∑ B : Finset G, w p B * 8 := Finset.sum_mul _ _ _
      _ ≤ ∑ B : Finset G, w p B * (4 * ((B ∩ big).card : ℝ) + ((B ∩ small).card : ℝ)) := by
        apply Finset.sum_le_sum
        intro B _
        by_cases hw : 0 < w p B
        · apply mul_le_mul_of_nonneg_left _ hw.le
          rw [same]
          exact_mod_cast enough p B hw
        · simp [le_antisymm (le_of_not_gt hw) (h.nonneg p B)]
      _ = _ := by
        simp only [classMass, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
        congr 1
        apply Finset.sum_congr rfl
        intro B _
        exact mul_left_comm _ _ _
  linarith

/-- 当大件负载不足一时，半单位八件小配置就足以达到所需小件负载。 -/
theorem eight_from_heavy_small_config {liked : P → Finset G} {big : Finset G} {ε T : ℝ} {w}
    (h : Feasible liked big ε T w)
    (support : ∀ p, 1 ≤ classMass w p big ∨
      ∃ B, (1 / 2 : ℝ) ≤ w p B ∧ 8 ≤ (B \ big).card)
    (bigValue : T / 2 ≤ 1) (smallValue : T / 2 ≤ 4 * ε) :
    HasAllocation liked big ε (T / 2) := by
  classical
  apply eight_from_marginal_quotas h _ bigValue smallValue
  intro p low
  obtain ⟨B, wB, enough⟩ := (support p).resolve_left (not_le.mpr low)
  have same : B ∩ (Finset.univ \ big) = B \ big := by ext g; simp
  have cast : (8 : ℝ) ≤ (B ∩ (Finset.univ \ big)).card := by
    rw [same]
    exact_mod_cast enough
  calc
    4 = (1 / 2 : ℝ) * 8 := by norm_num
    _ ≤ w p B * ((B ∩ (Finset.univ \ big)).card : ℝ) :=
      mul_le_mul wB cast (by norm_num) (h.nonneg p B)
    _ ≤ _ := Finset.single_le_sum
      (f := fun A => w p A * ((A ∩ (Finset.univ \ big)).card : ℝ))
      (fun A _ => mul_nonneg (h.nonneg p A) (by positivity)) (Finset.mem_univ B)

/-- 八件区间的高目标分支直接使用原混合配置。 -/
theorem santaClaus_eight_half_high {liked : P → Finset G} {big : Finset G} {ε T : ℝ} {w}
    (positive : 0 < ε) (pure : 7 * ε < T) (mixed : 1 + 3 * ε < T)
    (eight : T ≤ 8 * ε) (upper : T ≤ 2) (h : Feasible liked big ε T w) :
    HasAllocation liked big ε (T / 2) := by
  apply eight_from_class_totals h _ (by linarith) (by linarith)
  intro p B hw
  let b := (B ∩ big).card
  let s := (B \ big).card
  have bundle : T ≤ (b : ℝ) + ε * (s : ℝ) := (h.allowed p B hw).2
  change 8 ≤ 4 * b + s
  by_contra! low
  have bsmall : b ≤ 1 := by omega
  have cases : b = 0 ∨ b = 1 := by omega
  rcases cases with eq | eq
  · have smax : s ≤ 7 := by omega
    have scast : (s : ℝ) ≤ 7 := by exact_mod_cast smax
    have := mul_le_mul_of_nonneg_left scast positive.le
    simp only [eq, Nat.cast_zero, zero_add] at bundle
    linarith
  · have smax : s ≤ 3 := by omega
    have scast : (s : ℝ) ≤ 3 := by exact_mod_cast smax
    have := mul_le_mul_of_nonneg_left scast positive.le
    simp only [eq, Nat.cast_one] at bundle
    linarith

private def eightSmallWeight (_ : Unit) (B : Finset (Fin 8)) : ℝ :=
  if B = Finset.univ then 1 else 0

private theorem eightSmallFeasible (ε T : ℝ) (hT : T ≤ 8 * ε) :
    Feasible (fun _ : Unit => Finset.univ) (∅ : Finset (Fin 8)) ε T eightSmallWeight := by
  constructor
  · intro p B
    unfold eightSmallWeight
    split <;> norm_num
  · intro p B h
    have eq : B = Finset.univ := by
      by_contra n
      simp [eightSmallWeight, n] at h
    subst B
    simpa [value, mul_comm] using hT
  · intro p
    simp [eightSmallWeight]
  · intro g
    rw [Fintype.sum_unique, Finset.sum_eq_single Finset.univ]
    · simp [eightSmallWeight]
    · intro B _ ne
      simp [eightSmallWeight, ne]
    · simp

/-- 从一人八小件的原 LP 到高目标分支的实际分配。 -/
example :
    HasAllocation (fun _ : Unit => Finset.univ) (∅ : Finset (Fin 8)) (21 / 100) (5 / 6) := by
  have h := eightSmallFeasible (21 / 100) (5 / 3) (by norm_num)
  have res := santaClaus_eight_half_high (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) h
  norm_num at res
  exact res

/-- 目标一的紧邻参数同样可经高质量小配置条件处理。 -/
example :
    HasAllocation (fun _ : Unit => Finset.univ) (∅ : Finset (Fin 8)) (1 / 8) (1 / 2) := by
  apply eight_from_heavy_small_config (eightSmallFeasible (1 / 8) 1 (by norm_num))
  · intro p
    exact Or.inr ⟨Finset.univ, by norm_num [eightSmallWeight], by simp⟩
  · norm_num
  · norm_num

end SixthSanta
