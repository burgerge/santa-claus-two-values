import WeightedPairingDouble

namespace TwoValueSanta

universe u

open scoped BigOperators

variable {I L T : Type u} [DecidableEq I] [DecidableEq L] [Fintype L]
  [DecidableEq T] [Fintype T]

omit [DecidableEq T] in
/-- 添加此前没有计分的新标签。原权重保留在已有标签上。 -/
private theorem addUnpaidLabel (ih : FillBelow.{u} m) (ground : Finset I) (size : ground.card = m)
    (rows : L → Finset I) (onGround : ∀ i, rows i ⊆ ground)
    (short : ∀ i, (rows i).card ≤ 3) (v : L)
    (charge : PairingCharge (A := T) (hide rows v)) (n : ℕ) (positive : 0 < n)
    (high : 2 * (n : ℝ) < charge.points) (before : PairingFills (hide rows v) n) :
    PairingFills rows n := by
  by_cases small : (rows v).card < 2
  · have same (s : Finset L) : PhysicalLinks.Face (hide rows v) s ↔ PhysicalLinks.Face rows s := by
      rw [faceHide]
      exact ⟨And.left, fun f => ⟨f, fun present =>
        (Nat.not_le_of_lt small) (PhysicalLinks.facePointCapacity f present)⟩⟩
    simpa only [PairingFills, same] using before
  · have aExists : (rows v).Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨a,ha⟩ := aExists
    have sub (i : L) : hide rows v i ⊆ rows i := by
      unfold hide
      split_ifs
      · exact Finset.empty_subset _
      · exact Finset.Subset.rfl
    have links := fillOrdinaryLink ih ground size (hide rows v) (hide rows v) (rows v)
      (onGround v) (fun i => (sub i).trans (onGround i))
      (fun i => (Finset.card_le_card (sub i)).trans (short i)) charge n positive high
      ⟨a,ha,fun i => Finset.erase_subset _ _⟩
    by_cases two : (rows v).card = 2
    · exact restoreMenu (hide rows v) rows v n positive (sub v)
        (fun i neq => by simp [hide,neq]) short
        (fun i => PhysicalLinks.add (rows v) (hide rows v) i \ rows v)
        (fun s absent => PhysicalLinks.faceLinkPair _ s none absent two) before (links.1 two)
    · have three : (rows v).card = 3 := by have := short v; omega
      exact restoreMenu (hide rows v) rows v n positive (sub v)
        (fun i neq => by simp [hide,neq]) short
        (fun i => (PhysicalLinks.add (rows v) (hide rows v) i).image (PhysicalLinks.shrink (rows v)))
        (fun s absent => PhysicalLinks.faceLinkTriple _ s none absent three) before (links.2 three)

/-- 计分子项复形填充之后，恢复所有原标签，再投影回原配对复形。 -/
theorem recoverMenus (ih : FillBelow.{u} m) (ground : Finset I) (size : ground.card = m)
    (rows : L → Finset I) (onGround : ∀ i, rows i ⊆ ground)
    (short : ∀ i, (rows i).card ≤ 3)
    (sets : T → Finset I) (owner : T → L) (fits : ∀ s, sets s ⊆ rows (owner s))
    (w : T → ℝ) (nonneg : ∀ i, 0 ≤ w i) (cap : ∀ g, load sets w g ≤ 1) (n : ℕ)
    (positive : 0 < n) (high : 2 * (n : ℝ) < score sets w) (nonempty : Nonempty T)
    (initial : PairingFills sets n) : PairingFills rows n := by
  classical
  let build (added : Finset L) (i : T ⊕ L) : Finset I :=
    match i with
    | .inl s => sets s
    | .inr l => if l ∈ added then rows l else ∅
  have subset (s : T) : sets s ⊆ ground := (fits s).trans (onGround (owner s))
  have shortTypes (s : T) : (sets s).card ≤ 3 := (Finset.card_le_card (fits s)).trans (short (owner s))
  have derived (added : Finset L) : PairingFills (build added) n := by
    induction added using Finset.induction_on with
    | empty =>
      let back : T ⊕ L → T := Sum.elim id (fun _ => Classical.choice nonempty)
      apply pairingFillsRetract (build ∅) sets back Sum.inl _ _ _ _ n initial
      · intro i pair
        cases i with
        | inl i => rfl
        | inr i => simp [build] at pair
      · intro i
        cases i <;> simp [build,back]
      · intro i
        exact Finset.Subset.rfl
      · intro i
        cases i with
        | inl i => exact shortTypes i
        | inr i => simp [build]
    | @insert i active fresh old =>
      let output := build (insert i active)
      have previous : hide output (Sum.inr i) = build active := by
        funext x
        cases x with
        | inl s => simp [output,build,hide]
        | inr j =>
          by_cases eq : j = i
          · subst j; simp [output,build,hide,fresh]
          · simp [output,build,hide,Finset.mem_insert,eq]
      let ledger : PairingCharge (A := T) (hide output (Sum.inr i)) :=
        ⟨sets,w,Sum.inl,fun s => by simp [hide,output,build],nonneg,cap⟩
      apply addUnpaidLabel ih ground size output _ _ (.inr i) ledger n positive high (previous.symm ▸ old)
      · intro x
        cases x with
        | inl s => exact subset s
        | inr j =>
          change (if j ∈ insert i active then rows j else ∅) ⊆ ground
          split_ifs
          · exact onGround j
          · exact Finset.empty_subset _
      · intro x
        cases x with
        | inl s => exact shortTypes s
        | inr j =>
          change (if j ∈ insert i active then rows j else ∅).card ≤ 3
          split_ifs
          · exact short j
          · simp
  apply pairingFillsRetract rows (build Finset.univ) Sum.inr (Sum.elim owner id)
    (fun _ _ => rfl) _ _ short n (derived _)
  · intro i
    simp [build]
  · intro i
    cases i with
    | inl i => exact fits i
    | inr i => simp [build]

omit [DecidableEq T] [Fintype T] in
/-- 穷尽有一件实物出现在一个或两个正权子项中的情形。 -/
theorem fillLowDegree (ih : FillBelow.{u} m) (ground : Finset I) (size : ground.card = m)
    (rows : L → Finset I) (onGround : ∀ i, rows i ⊆ ground)
    (many : ∀ i, 2 ≤ (rows i).card) (short : ∀ i, (rows i).card ≤ 3)
    (w : L → ℝ) (nonneg : ∀ i, 0 ≤ w i) (cap : ∀ g, load rows w g ≤ 1)
    (n : ℕ) (positive : 0 < n) (high : 2 * (n : ℝ) < score rows w)
    (p : I) (used : 0 < degree rows p) (low : degree rows p ≤ 2) : PairingFills rows n := by
  let labels := Finset.univ.filter fun i : L => p ∈ rows i
  have count : labels.card = degree rows p := rfl
  have mem (i : L) : i ∈ labels ↔ p ∈ rows i := by simp [labels]
  have other (i : L) (hit : p ∈ rows i) : ∃ a ∈ rows i, p ≠ a := by
    have h : 0 < ((rows i).erase p).card := by
      rw [Finset.card_erase_of_mem hit]
      have := many i
      omega
    obtain ⟨a,ha⟩ := Finset.card_pos.mp h
    exact ⟨a,Finset.mem_of_mem_erase ha,Ne.symm (Finset.mem_erase.mp ha).1⟩
  by_cases one : labels.card = 1
  · obtain ⟨t,sole⟩ := Finset.card_eq_one.mp one
    have hp := (mem t).mp (by simp [sole])
    obtain ⟨a,ha,ne⟩ := other t hp
    apply lowOne ih ground size rows onGround short w nonneg cap n positive high t p a ne hp ha
    intro i different hi
    have listed := (mem i).mpr hi
    exact different (by simpa [sole] using listed)
  · have twolabels : labels.card = 2 := by omega
    obtain ⟨t,v,tv,shape⟩ := Finset.card_eq_two.mp twolabels
    have hp := (mem t).mp (by simp [shape])
    have vp := (mem v).mp (by simp [shape])
    have unique (i : L) (it : i ≠ t) (iv : i ≠ v) : p ∉ rows i := by
      intro inside
      have listed := (mem i).mpr inside
      simp [shape,it,iv] at listed
    obtain ⟨a,ha,pa⟩ := other t hp
    by_cases pair : (rows v).card = 2
    · have remainder : ((rows v).erase p).card = 1 := by rw [Finset.card_erase_of_mem vp, pair]
      obtain ⟨c,hc⟩ := Finset.card_eq_one.mp remainder
      have pc : p ≠ c := by
        have cm : c ∈ (rows v).erase p := by simp [hc]
        exact Ne.symm (Finset.mem_erase.mp cm).1
      have V : rows v = {p,c} := by rw [← Finset.insert_erase vp, hc]
      exact lowTwoPair ih ground size rows onGround short w nonneg cap n positive high
        t v tv p a c pa pc hp ha V unique
    · have three : (rows v).card = 3 := by have := short v; have := many v; omega
      by_cases av : a ∈ rows v
      · exact lowTwoTripleShared ih ground size rows onGround short w nonneg cap n positive high
          t v tv p a pa hp ha vp av three unique
      · have part : ((rows v).erase p).card = 2 := by rw [Finset.card_erase_of_mem vp, three]
        obtain ⟨c,d,_,rem⟩ := Finset.card_eq_two.mp part
        have V : rows v = {p,c,d} := by rw [← Finset.insert_erase vp, rem]
        exact lowTwoTripleSingle ih ground size rows onGround short w nonneg cap n positive high
          t v tv p a c d pa hp ha av V three unique

omit [DecidableEq T] [Fintype T] in
/-- 低度分支无法应用时，最优支撑三正则。只裁掉一次出现后即可调用已经完成的低度分支。 -/
theorem fillSparseTypes [Fintype I] (ih : FillBelow.{u} m) (size : (Fintype.card I) = m)
    (rows : L → Finset I) (many : ∀ i, 2 ≤ (rows i).card) (short : ∀ i, (rows i).card ≤ 3)
    (w : L → ℝ) (nonneg : ∀ i, 0 ≤ w i) (cap : ∀ g, load rows w g ≤ 1)
    (sparse : Fintype.card L ≤ Fintype.card I) (n : ℕ) (positive : 0 < n)
    (high : 2 * (n : ℝ) < score rows w) : PairingFills rows n := by
  by_cases unused : ∃ p, degree rows p = 0
  · obtain ⟨p,unused⟩ := unused
    have onGround (i : L) : rows i ⊆ Finset.univ.erase p := by
      intro x hx
      apply Finset.mem_erase.mpr
      refine ⟨?_,Finset.mem_univ _⟩
      intro eq
      subst x
      have hit : i ∈ Finset.univ.filter (fun j : L => p ∈ rows j) := by simp [hx]
      have pos := Finset.card_pos.mpr ⟨i,hit⟩
      change 0 < degree rows p at pos
      omega
    exact ih I L L (Finset.univ.erase p)
      (by rw [Finset.card_erase_of_mem (Finset.mem_univ p), Finset.card_univ, size]
          have := Fintype.card_pos_iff.mpr ⟨p⟩; omega)
      rows onGround short (ownCharge rows w nonneg cap) n high
  have used (g : I) : 0 < degree rows g := by
    apply Nat.pos_of_ne_zero
    exact fun e => unused ⟨g,e⟩
  by_cases low : ∃ p, degree rows p ≤ 2
  · obtain ⟨p,low⟩ := low
    exact fillLowDegree ih Finset.univ (by simpa using size) rows (fun _ => Finset.subset_univ _)
      many short w nonneg cap n positive high p (used p) low
  have highDegree (g : I) : 3 ≤ degree rows g := by
    by_contra contra
    exact low ⟨g,by omega⟩
  obtain ⟨equal,three,regular⟩ := regular_of_all_high rows sparse short highDegree
  let constant : L → ℝ := fun _ => 1 / 3
  have constCap (g : I) : load rows constant g ≤ 1 := le_of_eq (regular_load rows regular g)
  have enough : 2 * (n : ℝ) < score rows constant :=
    high.trans_le (regular_optimal rows equal three w cap)
  have uniform : score rows constant = 2 * (Fintype.card L : ℝ) / 3 := by
    unfold score constant
    simp [three,nsmul_eq_mul,div_eq_mul_inv]
    ring
  have tExists : Nonempty L := by
    by_contra empty
    have : IsEmpty L := not_nonempty_iff.mp empty
    simp [score] at high
    linarith [Nat.cast_nonneg (α := ℝ) n]
  obtain ⟨t⟩ := tExists
  obtain ⟨p,hp⟩ := Finset.card_pos.mp (show 0 < (rows t).card by simp [three])
  let trimmed (i : L) := if i = t then (rows i).erase p else rows i
  have sub (i : L) : trimmed i ⊆ rows i := by
    unfold trimmed
    split_ifs
    · exact Finset.erase_subset _ _
    · exact Finset.Subset.rfl
  have stillMany (i : L) : 2 ≤ (trimmed i).card := by
    by_cases eq : i = t
    · subst i; simp [trimmed,Finset.card_erase_of_mem hp,three]
    · simp [trimmed,eq,three]
  have trimBudget : score trimmed constant = score rows constant - 1 / 3 :=
    regular_trim_score rows three t p hp
  have trimEnough : 2 * (n : ℝ) < score trimmed constant := by
    rw [uniform] at enough
    have key : (6 : ℝ) * n < 2 * (Fintype.card L : ℝ) := by linarith
    have keyNat : 6 * n < 2 * Fintype.card L := by exact_mod_cast key
    have stronger : 6 * n + 1 < 2 * Fintype.card L := by omega
    have real : 6 * (n : ℝ) + 1 < 2 * (Fintype.card L : ℝ) := by exact_mod_cast stronger
    rw [trimBudget,uniform]
    linarith
  have trimCap (g : I) : load trimmed constant g ≤ 1 := by
    apply le_trans _ (constCap g)
    unfold load
    apply Finset.sum_le_sum
    intro i _
    by_cases has : g ∈ trimmed i
    · simp [has,sub i has]
    · simp only [ite_eq_right has]
      split_ifs <;> norm_num [constant]
  have changed : degree trimmed p = 2 := by
    unfold degree
    have e : Finset.univ.filter (fun i : L => p ∈ trimmed i) =
        (Finset.univ.filter (fun i : L => p ∈ rows i)).erase t := by
      ext i
      by_cases it : i = t <;> simp [trimmed,it]
    rw [e,Finset.card_erase_of_mem (by simp [hp])]
    have old : (Finset.univ.filter (fun i : L => p ∈ rows i)).card = 3 := regular p
    rw [old]
  have fill : PairingFills trimmed n := fillLowDegree ih Finset.univ (by simpa using size)
    trimmed (fun _ => Finset.subset_univ _) stillMany
    (fun i => (Finset.card_le_card (sub i)).trans (short i)) constant
    (fun _ => by norm_num [constant]) trimCap n positive trimEnough p
    (by rw [changed]; decide) (by rw [changed])
  apply restoreDeletedGood ih Finset.univ (by simpa using size) rows
    (fun _ => Finset.subset_univ _) short (ownCharge rows constant (fun _ => by norm_num [constant]) constCap)
    n positive enough p {t}
  simpa only [Finset.mem_singleton] using fill

end TwoValueSanta
