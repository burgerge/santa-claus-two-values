import WeightedPairingOptimize

namespace TwoValueSanta

universe u

open scoped BigOperators

private theorem sumOnly {X : Type u} [Fintype X] (P : X → Prop) [Fintype (Subtype P)]
    (f : X → ℝ) (outside : ∀ x, ¬ P x → f x = 0) :
    (∑ x : Subtype P, f x.val) = ∑ x : X, f x := by
  classical
  let set := Finset.univ.filter P
  rw [← Finset.sum_subtype set (fun x => by simp [set])]
  apply Finset.sum_subset (Finset.subset_univ _)
  intro i _ miss
  exact outside i (by simpa [set] using miss)

variable {I L A : Type u} [DecidableEq I] [DecidableEq L] [Fintype L] [Fintype A]

/-- 从合并后的候选类型选取紧约束支撑，再恢复每个真实名单。 -/
theorem fullGroundStep [Fintype I] (ih : FillBelow.{u} m) (size : Fintype.card I = m)
    (rows : L → Finset I) (short : ∀ i, (rows i).card ≤ 3)
    (charge : PairingCharge (A := A) rows) (n : ℕ) (pos : 0 < n)
    (high : 2 * (n : ℝ) < charge.points) : PairingFills rows n := by
  classical
  let valid (s : Finset I) := 2 ≤ s.card ∧ ∃ i, s ⊆ rows i
  let T := Subtype valid
  let sets (s : T) : Finset I := s.val
  let seed (s : T) := combined charge.menu charge.weight s.val
  have seedNonneg (s : T) : 0 ≤ seed s :=
    combined_nonneg _ _ charge.nonneg _
  have seedCapacity (g : I) : load sets seed g ≤ 1 := by
    apply le_trans _ (charge.capacity g)
    rw [← combined_load charge.menu charge.weight]
    let S := Finset.univ.filter valid
    let f (s : Finset I) := if g ∈ s then combined charge.menu charge.weight s else 0
    unfold load
    change (∑ s : Subtype valid, f s.val) ≤ ∑ s : Finset I, f s
    have onS (s : Finset I) : s ∈ S ↔ valid s := by simp [S]
    rw [← Finset.sum_subtype S onS f]
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    intro i _ _
    unfold f
    split_ifs
    · exact combined_nonneg _ _ charge.nonneg _
    · exact le_rfl
  have seedScore : score sets seed = charge.points := by
    rw [PairingCharge.points, ← combined_score charge.menu charge.weight]
    unfold score
    refine sumOnly valid (fun s => ((s.card - 1 : ℕ) : ℝ) * combined charge.menu charge.weight s) ?_
    intro s invalid
    by_cases large : 2 ≤ s.card
    · have absent (i : A) : charge.menu i ≠ s := by
        intro eq
        apply invalid
        exact ⟨large,charge.owner i,eq ▸ charge.fits i⟩
      rw [combined_forbidden _ _ _ absent, mul_zero]
    · have zero : s.card - 1 = 0 := by omega
      simp [zero]
  obtain ⟨w, nonnegative, capacity, maximum, sparse⟩ :=
    optimize_types sets (fun s => Finset.card_pos.mp (by
      change 0 < s.val.card
      have atLeast : 2 ≤ s.val.card := s.property.1
      omega))
      seed seedNonneg seedCapacity
  let Active := {s : T // 0 < w s}
  let activeSets (s : Active) : Finset I := sets s.val
  let activeMass (s : Active) := w s.val
  have activeScore : score activeSets activeMass = score sets w := by
    unfold score
    refine sumOnly (fun s : T => 0 < w s) (fun s => ((sets s).card - 1 : ℕ) * w s) ?_
    intro s zero
    rw [le_antisymm (le_of_not_gt zero) (nonnegative s),mul_zero]
  have activeCap (g : I) : load activeSets activeMass g ≤ 1 := by
    have equal : load activeSets activeMass g = load sets w g := by
      unfold load
      refine sumOnly (fun s : T => 0 < w s) (fun s => if g ∈ sets s then w s else 0) ?_
      intro s zero
      simp [le_antisymm (le_of_not_gt zero) (nonnegative s)]
    rw [equal]
    exact capacity g
  have enough : 2 * (n : ℝ) < score activeSets activeMass := by
    rw [activeScore]
    exact high.trans_le (seedScore ▸ maximum seed seedNonneg seedCapacity)
  have used : Nonempty Active := by
    by_contra no
    have : IsEmpty Active := not_nonempty_iff.mp no
    simp [score] at enough
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have count : Fintype.card Active ≤ Fintype.card I :=
    sparse.trans (Fintype.card_le_of_injective _ Subtype.val_injective)
  have anyOwner (s : Active) : ∃ i, activeSets s ⊆ rows i := s.val.property.2
  choose owner owned using anyOwner
  have many (s : Active) : 2 ≤ (activeSets s).card := s.val.property.1
  have few (s : Active) : (activeSets s).card ≤ 3 :=
    (Finset.card_le_card (owned s)).trans (short (owner s))
  have fill := fillSparseTypes ih size activeSets many few activeMass
    (fun s => le_of_lt s.property) activeCap count n pos enough
  exact recoverMenus ih Finset.univ (by simpa using size) rows (fun _ => Finset.subset_univ _)
    short activeSets owner owned activeMass (fun s => le_of_lt s.property) activeCap n pos enough used fill

/-- 有限配对复形的统一加权归纳，适用于任意计分子项和任意标签。 -/
theorem weightedPairingInduction (m : ℕ) : FillBelow.{u} m := by
  induction m using Nat.strong_induction_on with
  | h m previous =>
    intro I L A _ _ _ _ ground smaller rows onGround short charge n high
    by_cases zero : n = 0
    · subst n
      have atLeast : ∃ a, 2 ≤ (charge.menu a).card := by
        by_contra absent
        push Not at absent
        have zero (a : A) : (charge.menu a).card - 1 = 0 := by specialize absent a; omega
        simp [PairingCharge.points,score,zero] at high
      obtain ⟨a,ha⟩ := atLeast
      obtain ⟨pair, sub, qty⟩ := Finset.exists_subset_card_eq ha
      intro c hc cycle
      apply SantaClausChains.fillCone hc cycle (charge.owner a)
      rintro s ⟨_,card⟩ fresh
      have empty : s = ∅ := Finset.card_eq_zero.mp card
      subst s
      exact ⟨PhysicalLinks.faceInsertPrivate rows ∅ (charge.owner a) fresh pair qty
        (sub.trans (charge.fits a)) (by simp) (PhysicalLinks.faceEmpty rows), by simp⟩
    · have chargeGround (i : A) : charge.menu i ⊆ ground :=
        (charge.fits i).trans (onGround (charge.owner i))
      let smallerRows := restrictGoods ground rows
      let smallerPaid := restrictGoods ground charge.menu
      obtain ⟨sameScore, sameCap⟩ := restrictGoods_charge ground charge.menu charge.weight chargeGround
      have fit (i : A) : smallerPaid i ⊆ smallerRows (charge.owner i) := by
        intro g hg
        exact Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, charge.fits i (Finset.mem_filter.mp hg).2⟩
      let smallCharge : PairingCharge (A := A) smallerRows :=
        ⟨smallerPaid,charge.weight,charge.owner,fit,charge.nonneg,fun g => (sameCap g).trans_le (charge.capacity g.val)⟩
      have short' (i : L) : (smallerRows i).card ≤ 3 := by
        have k := Finset.card_map (Function.Embedding.subtype (· ∈ ground)) (s := smallerRows i)
        rw [restrictGoods_map ground rows onGround] at k
        rw [← k]
        exact short i
      apply (restrictGoods_fill ground rows onGround n).mp
      apply fullGroundStep (previous ground.card smaller) (Fintype.card_coe ground) smallerRows short'
        smallCharge n (Nat.pos_of_ne_zero zero)
      change 2 * (n : ℝ) < score smallerPaid charge.weight
      rw [sameScore]
      exact high

/-- 以任意有限类型表示的普通权重表都满足配对界。 -/
theorem weightedPairingBound {J : Type v} {V : Type w} [DecidableEq J] [Fintype J]
    [DecidableEq V] [Fintype V] : WeightedPairingBound J V := by
  intro rows weights short nonneg capacity n high
  let e : J ↪ ULift.{w} J := Equiv.ulift.symm.toEmbedding
  let names : ULift.{v} V ≃ V := Equiv.ulift
  let lifted (i : ULift.{v} V) := (rows (names i)).map e
  let w' (i : ULift.{v} V) := weights (names i)
  have few (i : ULift.{v} V) : (lifted i).card ≤ 3 := by simpa [lifted] using short (names i)
  have cap (g : ULift.{w} J) : load lifted w' g ≤ 1 := by
    unfold load
    have same (i : ULift.{v} V) :
        (if g ∈ lifted i then w' i else 0) =
        (if g.down ∈ rows (names i) then weights (names i) else 0) := by
      have eq : g ∈ lifted i ↔ g.down ∈ rows (names i) := by
        change g ∈ (rows (names i)).map e ↔ _
        constructor
        · intro h
          obtain ⟨x,hx,eq⟩ := Finset.mem_map.mp h
          have exactX : x = g.down := congrArg ULift.down eq
          exact exactX ▸ hx
        · intro h
          exact Finset.mem_map.mpr ⟨g.down,h,rfl⟩
      simp [eq,w']
    simp_rw [same]
    rw [Equiv.sum_comp names (fun i : V => if g.down ∈ rows i then weights i else 0)]
    exact capacity g.down
  have scoreUp : score lifted w' = score rows weights := by
    unfold score
    simp only [lifted,w',Finset.card_map]
    exact Equiv.sum_comp names (fun i : V => ((rows i).card - 1 : ℕ) * weights i)
  have fill := weightedPairingInduction (Fintype.card (ULift.{w} J) + 1)
    (ULift.{w} J) (ULift.{v} V) (ULift.{v} V) Finset.univ (by simp)
    lifted (fun _ => Finset.subset_univ _) few (ownCharge lifted w' (fun i => nonneg (names i)) cap)
    n (by change 2 * (n : ℝ) < score lifted w'; rwa [scoreUp])
  have onMapped := pairingFillsRetract (fun i => (rows i).map e) lifted names.symm names
    (fun i _ => names.apply_symm_apply i) (fun i => by simp [lifted])
    (fun _ => Finset.Subset.rfl) (fun i => by simpa using short i) n fill
  have same (s : Finset V) : PhysicalLinks.Face (fun i => (rows i).map e) s ↔
      PhysicalLinks.Face rows s := PhysicalLinks.servesMap e (fun i : s => rows i)
  simpa only [PairingFills,same] using onMapped

/-- 原始配置 LP 可行直接推出所有参与者至少收到价值三分之二。 -/
theorem santaClaus_twoThirds {P : Type v} {G : Type w} [Fintype P] [Fintype G]
    [DecidableEq G] {liked : P → Finset G} {big : Finset G} {weights : P → Finset G → ℝ}
    (h : Feasible liked big 3 weights) : HasAllocation liked big 2 := by
  classical
  let _ : Fintype (Label (unitMass weights)) := Fintype.ofFinite _
  exact allocateFromWeightedPairing h weightedPairingBound

end TwoValueSanta

#print axioms TwoValueSanta.weightedPairingInduction
#print axioms TwoValueSanta.santaClaus_twoThirds
