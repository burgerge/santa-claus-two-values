import PairingAttachment
import TwoLayerCharges
import PairingTypes
import RegularPairing

namespace TwoValueSanta

universe u

open SantaClausChains

/-- 每份计分权重附着到一个实际存在的菜单上。不同计分项可以共用标签。 -/
structure PairingCharge {I L A : Type u} [DecidableEq I] [Fintype A]
    (rows : L → Finset I) where
  menu : A → Finset I
  weight : A → ℝ
  owner : A → L
  fits : ∀ i, menu i ⊆ rows (owner i)
  nonneg : ∀ i, 0 ≤ weight i
  capacity : ∀ g, load menu weight g ≤ 1

noncomputable def PairingCharge.points {I L A : Type u} [DecidableEq I] [Fintype A]
    {rows : L → Finset I} (charge : PairingCharge (A := A) rows) : ℝ :=
  score charge.menu charge.weight

/-- 归纳按实际剩余的物品数进行。标签和计分索引可以增减。 -/
def FillBelow (m : ℕ) : Prop :=
  ∀ (I L A : Type u) [DecidableEq I] [DecidableEq L] [Fintype L] [Fintype A]
    (ground : Finset I), ground.card < m →
    ∀ (rows : L → Finset I), (∀ i, rows i ⊆ ground) →
      (∀ i, (rows i).card ≤ 3) → ∀ (charge : PairingCharge (A := A) rows) (n : ℕ),
        2 * (n : ℝ) < charge.points → PairingFills rows n

section

variable {I L A : Type u} [DecidableEq I] [DecidableEq L] [Fintype L] [Fintype A]

private theorem cardSdiffLe (row cut : Finset I) : (row \ cut).card ≤ row.card :=
  Finset.card_le_card Finset.sdiff_subset

/-- 扣除的物品数为两件或四件时，严格评分门槛随链接维数下降。 -/
theorem enoughAfterDeletion (old new : ℝ) (n k : ℕ) (le : k ≤ n)
    (enough : 2 * (n : ℝ) < old) (loss : old ≤ new + 2 * (k : ℝ)) :
    2 * ((n - k : ℕ) : ℝ) < new := by
  rw [Nat.cast_sub le]
  linarith

/-- 统一检查计分投影及物品底集的缩减，然后调用较小底集上的归纳结论。 -/
theorem fillProjected {J : Type u} [DecidableEq J]
    {m : ℕ} (ih : FillBelow.{u} m) {rows : L → Finset I}
    (charge : PairingCharge (A := A) rows)
    (newRows : L → Finset J) (ground : Finset J) (smaller : ground.card < m)
    (onGround : ∀ i, newRows i ⊆ ground) (short : ∀ i, (newRows i).card ≤ 3)
    (newPaid : A → Finset J) (fit : ∀ i, newPaid i ⊆ newRows (charge.owner i))
    (cap : ∀ g, load newPaid charge.weight g ≤ 1) (n k : ℕ) (le : k ≤ n)
    (enough : 2 * (n : ℝ) < charge.points)
    (loss : charge.points ≤ score newPaid charge.weight + 2 * (k : ℝ)) :
    PairingFills newRows (n - k) :=
  ih J L A ground smaller newRows onGround short
    ⟨newPaid, charge.weight, charge.owner, fit, charge.nonneg, cap⟩ (n - k)
    (enoughAfterDeletion _ _ n k le enough loss)

/-- 真实链接中添加的固定标签是 Option.none，原计分项仍指向原来的 some 标签。 -/
def PairingCharge.addLabel {rows : L → Finset I} (charge : PairingCharge (A := A) rows)
    (X : Finset I) : PairingCharge (A := A) (PhysicalLinks.add X rows) :=
  ⟨charge.menu, charge.weight, some ∘ charge.owner, charge.fits, charge.nonneg, charge.capacity⟩

private theorem linkPairGround {ground X : Finset I} (subset : X ⊆ ground) (size : X.card = 2) :
    (ground \ X).card + 2 = ground.card := by
  simpa [size] using Finset.card_sdiff_add_card_eq_card subset

/-- 相对于显式底集，三元收缩恰好减少两个可用物品。 -/
theorem linkTripleGround {ground X : Finset I} (subset : X ⊆ ground) (size : X.card = 3) :
    ∃ next : Finset (Option I), next.card + 2 = ground.card ∧
      ∀ T ⊆ ground, T.image (PhysicalLinks.shrink X) ⊆ next := by
  let outside := (ground \ X).image Option.some
  have fresh : (none : Option I) ∉ outside := by simp [outside]
  refine ⟨insert none outside, ?_, ?_⟩
  · rw [Finset.card_insert_of_notMem fresh]
    have e := Finset.card_sdiff_add_card_eq_card subset
    have k := Finset.card_image_of_injective (ground \ X) (Option.some_injective I)
    change outside.card = (ground \ X).card at k
    omega
  · intro T sub g hg
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hg
    by_cases inX : y ∈ X
    · simp [PhysicalLinks.shrink, inX]
    · have available : y ∈ ground \ X := Finset.mem_sdiff.mpr ⟨sub hy,inX⟩
      simp only [PhysicalLinks.shrink, ite_eq_right inX]
      exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ available)

/-- 恢复标签的链接有两件物品预算。在链接中原先已有的标签必须仍容纳原计分项扣费后的投影。 -/
theorem fillOrdinaryLink (ih : FillBelow.{u} m) (ground : Finset I) (size : ground.card = m)
    (original current : L → Finset I) (X : Finset I) (inGround : X ⊆ ground)
    (rowsGround : ∀ i, current i ⊆ ground) (short : ∀ i, (current i).card ≤ 3)
    (charge : PairingCharge (A := A) original) (n : ℕ) (positive : 0 < n)
    (high : 2 * (n : ℝ) < charge.points)
    (controlled : ∃ a ∈ X, ∀ i, (original i).erase a ⊆ current i) :
    (X.card = 2 → PairingFills
      (hide (fun i => (PhysicalLinks.add X current i) \ X) none) (n - 1)) ∧
    (X.card = 3 → PairingFills
      (hide (fun i => (PhysicalLinks.add X current i).image (PhysicalLinks.shrink X)) none) (n - 1)) := by
  obtain ⟨a, ha, control⟩ := controlled
  let extended := charge.addLabel X
  constructor
  · intro two
    let nextRows := hide (fun i => (PhysicalLinks.add X current i) \ X) none
    let paid (i : A) := charge.menu i \ X
    have atSome (i : L) : nextRows (some i) = current i \ X := by simp [nextRows, hide, PhysicalLinks.add]
    have atNone : nextRows none = ∅ := by simp [nextRows, hide]
    have fits (i : A) : paid i ⊆ nextRows (extended.owner i) := by
      change paid i ⊆ nextRows (some (charge.owner i))
      rw [atSome]
      intro g hg
      obtain ⟨hpaid, outside⟩ := Finset.mem_sdiff.mp hg
      exact Finset.mem_sdiff.mpr ⟨control _ (Finset.mem_erase.mpr
        ⟨fun eq => outside (eq ▸ ha), charge.fits i hpaid⟩), outside⟩
    obtain ⟨cap, loss⟩ := projectedCharge charge.menu charge.weight charge.nonneg charge.capacity
      X id (fun _ _ _ _ eq => eq)
    have used : ∀ i, nextRows i ⊆ ground \ X := by
      intro i
      cases i with
      | none => simp [atNone]
      | some i =>
        rw [atSome]
        exact fun _ h => Finset.mem_sdiff.mpr
          ⟨rowsGround i (Finset.mem_sdiff.mp h).1, (Finset.mem_sdiff.mp h).2⟩
    have few : ∀ i, (nextRows i).card ≤ 3 := by
      intro i
      cases i with
      | none => simp [atNone]
      | some i => rw [atSome]; exact (cardSdiffLe _ _).trans (short i)
    exact fillProjected ih extended nextRows (ground \ X) (by have := linkPairGround inGround two; omega)
      used few paid fits (by simpa [paid, extended, PairingCharge.addLabel] using cap) n 1 (by omega) high
      (by simpa [paid, two, extended, PairingCharge.addLabel, PairingCharge.points] using loss)
  · intro three
    have rootExists : ∃ r ∈ X, a ≠ r := by
      have card : (X.erase a).card = 2 := by rw [Finset.card_erase_of_mem ha, three]
      obtain ⟨r, hr⟩ := Finset.card_pos.mp (by omega : 0 < (X.erase a).card)
      exact ⟨r, Finset.mem_of_mem_erase hr, Ne.symm (Finset.mem_erase.mp hr).1⟩
    obtain ⟨r, hr, ar⟩ := rootExists
    obtain ⟨paid, fitsPaid, cap, loss⟩ :=
      restoreTripleCharge X three a r hr (Finset.mem_erase.mpr ⟨ar, ha⟩)
        (original ∘ charge.owner) charge.menu charge.weight charge.fits charge.nonneg charge.capacity
    obtain ⟨next, nextSize, contains⟩ := linkTripleGround inGround three
    let nextRows := hide (fun i => (PhysicalLinks.add X current i).image (PhysicalLinks.shrink X)) none
    have atSome (i : L) : nextRows (some i) = (current i).image (PhysicalLinks.shrink X) := by
      simp [nextRows, hide, PhysicalLinks.add]
    have atNone : nextRows none = ∅ := by simp [nextRows, hide]
    have fits (i : A) : paid i ⊆ nextRows (extended.owner i) := by
      change paid i ⊆ nextRows (some (charge.owner i))
      rw [atSome]
      exact (fitsPaid i).trans (Finset.image_subset_image (control _))
    have used : ∀ i, nextRows i ⊆ next := by
      intro i
      cases i with
      | none => simp [atNone]
      | some i => rw [atSome]; exact contains _ (rowsGround i)
    have few : ∀ i, (nextRows i).card ≤ 3 := by
      intro i
      cases i with
      | none => simp [atNone]
      | some i => rw [atSome]; exact Finset.card_image_le.trans (short i)
    exact fillProjected ih extended nextRows next (by omega)
      used few paid fits cap n 1 (by omega) high
      (by simpa [extended, PairingCharge.addLabel, PairingCharge.points] using loss)

omit [Fintype L] in
/-- 依次恢复每张临时扣去同一物品的名单。每个链接可以由不同的计分表给出。 -/
theorem restoreDeletedWith (full : L → Finset I) (short : ∀ i, (full i).card ≤ 3)
    (n : ℕ) (positive : 0 < n) (a : I) (permitted : L → Prop)
    (links : ∀ (current : L → Finset I) (v : L), permitted v → a ∈ full v →
      (∀ i, (full i).erase a ⊆ current i) → (∀ i, current i ⊆ full i) →
      ((full v).card = 2 → PairingFills
        (hide (fun i => (PhysicalLinks.add (full v) current i) \ full v) none) (n - 1)) ∧
      ((full v).card = 3 → PairingFills
        (hide (fun i => (PhysicalLinks.add (full v) current i).image
          (PhysicalLinks.shrink (full v))) none) (n - 1)))
    (remaining : Finset L) (allowed : ∀ i ∈ remaining, permitted i)
    (old : PairingFills (fun i => if i ∈ remaining then (full i).erase a else full i) n) :
    PairingFills full n := by
  classical
  induction remaining using Finset.induction_on with
  | empty => simpa using old
  | @insert v pending fresh ihPending =>
    apply ihPending (fun i hi => allowed i (Finset.mem_insert_of_mem hi))
    let current (i : L) := if i ∈ insert v pending then (full i).erase a else full i
    let next (i : L) := if i ∈ pending then (full i).erase a else full i
    change PairingFills current n at old
    change PairingFills next n
    have X : next v = full v := by simp [next, fresh]
    have drop : current v = (full v).erase a := by simp [current]
    have control (i : L) : (full i).erase a ⊆ current i := by
      unfold current
      split_ifs
      · exact Finset.Subset.rfl
      · exact Finset.erase_subset _ _
    have currentSub (i : L) : current i ⊆ full i := by
      unfold current
      split_ifs
      · exact Finset.erase_subset _ _
      · exact Finset.Subset.rfl
    have nextSub (i : L) : next i ⊆ full i := by
      unfold next
      split_ifs
      · exact Finset.erase_subset _ _
      · exact Finset.Subset.rfl
    have unchanged (i : L) (ne : i ≠ v) : current i = next i := by simp [current, next, ne]
    by_cases useful : a ∈ full v ∧ 2 ≤ (full v).card
    · have possible := links current v (allowed v (Finset.mem_insert_self _ _)) useful.1 control currentSub
      by_cases two : (full v).card = 2
      · have attached := restoreMenu current next v n positive
          (by rw [drop, X]; exact Finset.erase_subset _ _) unchanged
          (fun i => (Finset.card_le_card (nextSub i)).trans (short i))
          (fun i => (PhysicalLinks.add (next v) current i) \ next v)
          (fun s absent => PhysicalLinks.faceLinkPair _ s none absent (by change (next v).card = 2; rw [X, two]))
          old
        exact attached (by rw [X]; exact possible.1 two)
      · have three : (full v).card = 3 := by have := short v; have := useful.2; omega
        have attached := restoreMenu current next v n positive
          (by rw [drop, X]; exact Finset.erase_subset _ _) unchanged
          (fun i => (Finset.card_le_card (nextSub i)).trans (short i))
          (fun i => (PhysicalLinks.add (next v) current i).image (PhysicalLinks.shrink (next v)))
          (fun s absent => PhysicalLinks.faceLinkTriple _ s none absent (by change (next v).card = 3; rw [X, three]))
          old
        exact attached (by rw [X]; exact possible.2 three)
    · by_cases missing : a ∉ full v
      · have equal : current = next := by
          funext i
          by_cases eq : i = v
          · subst i
            rw [drop, X, Finset.erase_eq_of_notMem missing]
          · exact unchanged i eq
        exact equal ▸ old
      · have tooShort : (next v).card < 2 := by
          rw [X]
          exact Nat.lt_of_not_ge (fun ge => useful ⟨not_not.mp missing, ge⟩)
        have less : (current v).card < 2 := (Finset.card_le_card (currentSub v)).trans_lt (by rwa [X] at tooShort)
        have same (s : Finset L) : PhysicalLinks.Face current s ↔ PhysicalLinks.Face next s := by
          have equal (absent : v ∉ s) : (fun i : s => current i) = fun i : s => next i := by
            funext i
            exact unchanged i (fun eq => absent (eq ▸ i.property))
          constructor
          · intro f
            have absent : v ∉ s := fun h => (Nat.not_le_of_lt less) (PhysicalLinks.facePointCapacity f h)
            unfold PhysicalLinks.Face at f ⊢
            rwa [equal absent] at f
          · intro f
            have absent : v ∉ s := fun h => (Nat.not_le_of_lt tooShort) (PhysicalLinks.facePointCapacity f h)
            unfold PhysicalLinks.Face at f ⊢
            rwa [equal absent]
        simpa only [PairingFills, same] using old

/-- 按原计分表逐项恢复临时删去的同一件实物。 -/
theorem restoreDeletedGood (ih : FillBelow.{u} m) (ground : Finset I) (size : ground.card = m)
    (full : L → Finset I) (grounded : ∀ i, full i ⊆ ground)
    (short : ∀ i, (full i).card ≤ 3)
    (charge : PairingCharge (A := A) full) (n : ℕ) (positive : 0 < n)
    (high : 2 * (n : ℝ) < charge.points) (a : I) (remaining : Finset L)
    (old : PairingFills (fun i => if i ∈ remaining then (full i).erase a else full i) n) :
    PairingFills full n := by
  refine restoreDeletedWith full short n positive a (fun _ => True) ?_ remaining (fun _ _ => trivial) old
  intro current v _ source control subset
  exact fillOrdinaryLink ih ground size full current (full v) (grounded v)
    (fun i => (subset i).trans (grounded i)) (fun i => (Finset.card_le_card (subset i)).trans (short i))
    charge n positive high ⟨a, source, control⟩

/-- 把计分表经过任意一次合法的删物和改名送入更小链接。 -/
theorem fillByCut {J : Type u} [DecidableEq J]
    (ih : FillBelow.{u} m) {base : L → Finset I}
    (charge : PairingCharge (A := A) base) (newRows : L → Finset J)
    (ground : Finset J) (smaller : ground.card < m)
    (onGround : ∀ i, newRows i ⊆ ground) (short : ∀ i, (newRows i).card ≤ 3)
    (remove : Finset I) (f : I → J) (injective : Set.InjOn f {g | g ∉ remove})
    (fit : ∀ i, 2 ≤ ((charge.menu i \ remove).image f).card →
      ((charge.menu i \ remove).image f) ⊆ newRows (charge.owner i))
    (n k : ℕ) (le : k ≤ n) (enough : 2 * (n : ℝ) < charge.points)
    (count : remove.card ≤ 2 * k) : PairingFills newRows (n - k) := by
  obtain ⟨paid, fits, cap, budget⟩ := projectedChargeOfPairs charge.menu charge.weight
    charge.nonneg charge.capacity remove f injective (newRows ∘ charge.owner) fit
  refine fillProjected ih charge newRows ground smaller onGround short paid fits cap n k le enough ?_
  refine budget.trans ?_
  have cost : (remove.card : ℝ) ≤ 2 * (k : ℝ) := by exact_mod_cast count
  linarith

/-- 两件物品的固定菜单，直接用投影后的计分表完成加星。 -/
theorem attachPairByCut (ih : FillBelow.{u} m) {base : L → Finset I}
    (charge : PairingCharge (A := A) base) (ground : Finset I) (size : ground.card = m)
    (rows : L → Finset I) (onGround : ∀ i, rows i ⊆ ground) (short : ∀ i, (rows i).card ≤ 3)
    (v : L) (two : (rows v).card = 2) (n : ℕ) (positive : 0 < n)
    (high : 2 * (n : ℝ) < charge.points) (before : PairingFills (hide rows v) n)
    (remove : Finset I) (f : I → I) (injective : Set.InjOn f {g | g ∉ remove})
    (count : remove.card ≤ 2)
    (fit : ∀ i, 2 ≤ ((charge.menu i \ remove).image f).card →
       ((charge.menu i \ remove).image f) ⊆ hide (fun j => rows j \ rows v) v (charge.owner i)) :
    PairingFills rows n := by
  apply pairingAttachPair rows v n positive two before
  let next := hide (fun j => rows j \ rows v) v
  have used (i : L) : next i ⊆ ground \ rows v := by
    by_cases eq : i = v
    · simp [next, hide, eq]
    · simp only [next, hide, ite_eq_right eq]
      exact fun _ h => Finset.mem_sdiff.mpr
        ⟨onGround i (Finset.mem_sdiff.mp h).1, (Finset.mem_sdiff.mp h).2⟩
  have few (i : L) : (next i).card ≤ 3 := by
    by_cases eq : i = v
    · simp [next, hide, eq]
    · simpa [next, hide, eq] using (cardSdiffLe (rows i) (rows v)).trans (short i)
  exact fillByCut ih charge next _ (by have := linkPairGround (onGround v) two; omega)
    used few remove f injective fit n 1 (by omega) high (by simpa using count)

/-- 三元固定名单的根保留其原实物身份，进入链接后再统一为公共符号。 -/
theorem attachTripleByRoot (ih : FillBelow.{u} m) {base : L → Finset I}
    (charge : PairingCharge (A := A) base) (ground : Finset I) (size : ground.card = m)
    (rows : L → Finset I) (onGround : ∀ i, rows i ⊆ ground) (short : ∀ i, (rows i).card ≤ 3)
    (v : L) (three : (rows v).card = 3) (n : ℕ) (positive : 0 < n)
    (high : 2 * (n : ℝ) < charge.points) (before : PairingFills (hide rows v) n)
    (root : I) (inRoot : root ∈ rows v)
    (fit : ∀ i, 2 ≤ ((charge.menu i \ (rows v).erase root).image
        (PhysicalLinks.shrink (rows v))).card →
      ((charge.menu i \ (rows v).erase root).image (PhysicalLinks.shrink (rows v))) ⊆
        hide (fun j => (rows j).image (PhysicalLinks.shrink (rows v))) v (charge.owner i)) :
    PairingFills rows n := by
  apply pairingAttachTriple rows v n positive three before
  obtain ⟨nextGround, cardinal, contains⟩ := linkTripleGround (onGround v) three
  let next := hide (fun j => (rows j).image (PhysicalLinks.shrink (rows v))) v
  have used (i : L) : next i ⊆ nextGround := by
    by_cases eq : i = v
    · simp [next, hide, eq]
    · simpa [next, hide, eq] using contains _ (onGround i)
  have few (i : L) : (next i).card ≤ 3 := by
    by_cases eq : i = v
    · simp [next, hide, eq]
    · simpa [next, hide, eq] using (Finset.card_image_le (s := rows i)
        (f := PhysicalLinks.shrink (rows v))).trans (short i)
  have injective : Set.InjOn (PhysicalLinks.shrink (rows v)) {g | g ∉ (rows v).erase root} := by
    intro x hx y hy eq
    by_cases inX : x ∈ rows v <;> by_cases inY : y ∈ rows v
    · have xr : x = root := by by_contra ne; exact hx (Finset.mem_erase.mpr ⟨ne, inX⟩)
      have yr : y = root := by by_contra ne; exact hy (Finset.mem_erase.mpr ⟨ne, inY⟩)
      exact xr.trans yr.symm
    · simp [PhysicalLinks.shrink, inX, inY] at eq
    · simp [PhysicalLinks.shrink, inX, inY] at eq
    · simpa [PhysicalLinks.shrink, inX, inY] using eq
  exact fillByCut ih charge next nextGround (by omega) used few ((rows v).erase root) _
    injective fit n 1 (by omega) high (by rw [Finset.card_erase_of_mem inRoot, three])

end

end TwoValueSanta
