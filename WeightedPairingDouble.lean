import WeightedPairingLow

namespace TwoValueSanta

universe u

variable {I L : Type u} [DecidableEq I] [DecidableEq L] [Fintype L]

private def firstLink (rows : L → Finset I) (t v : L) (a : I) (i : L) : Finset (Option I) :=
  hide (fun j => (twoReduced rows t v a j).image (PhysicalLinks.shrink (rows v))) v i

private theorem absentSome (fixed X : Finset I) (a : I) :
    some a ∉ (X.erase a).image (PhysicalLinks.shrink fixed) := by
  intro h
  obtain ⟨g, hg, eq⟩ := Finset.mem_image.mp h
  by_cases fixedHere : g ∈ fixed
  · simp [PhysicalLinks.shrink, fixedHere] at eq
  · have same : g = a := by simpa [PhysicalLinks.shrink, fixedHere] using eq
    subst g
    exact Finset.notMem_erase _ _ hg

private theorem imageSome {fixed X : Finset I} {g : I}
    (h : some g ∈ X.image (PhysicalLinks.shrink fixed)) : g ∈ X ∧ g ∉ fixed := by
  obtain ⟨x,hx,eq⟩ := Finset.mem_image.mp h
  by_cases inside : x ∈ fixed
  · simp [PhysicalLinks.shrink, inside] at eq
  · have eq' : x = g := by simpa [PhysicalLinks.shrink, inside] using eq
    subst x
    exact ⟨hx,inside⟩

private theorem cutSingleton {S cut : Finset I} {p : I}
    (h : ∀ g ∈ S, g ≠ p → g ∈ cut) : (S \ cut).card ≤ 1 := by
  have sub : S \ cut ⊆ {p} := by
    intro g hg
    obtain ⟨inS, out⟩ := Finset.mem_sdiff.mp hg
    apply Finset.mem_singleton.mpr
    by_contra ne
    exact out (h g inS ne)
  simpa using Finset.card_le_card sub

/-- 第二层链接的共同计分投影。已经固定的两个标签均被清空。 -/
private theorem doubleLinkCut
    (ih : FillBelow.{u} m) (midGround : Finset (Option I)) (oldSize : midGround.card + 2 = m)
    (rows : L → Finset I) (t v j : L) (tv : t ≠ v) (jt : j ≠ t) (jv : j ≠ v)
    (p a c d : I) (av : a ∉ rows v) (hat : a ∈ rows t)
    (V : rows v = {p,c,d}) (unique : ∀ i, i ≠ t → i ≠ v → p ∉ rows i)
    (current : L → Finset (Option I))
    (inside : ∀ i, (firstLink rows t v a i).erase none ⊆ current i)
    (bounded : ∀ i, current i ⊆ firstLink rows t v a i)
    (onGround : ∀ i, firstLink rows t v a i ⊆ midGround)
    (short : ∀ i, (firstLink rows t v a i).card ≤ 3)
    (noneIn : none ∈ firstLink rows t v a j)
    (w : L → ℝ) (nonneg : ∀ i, 0 ≤ w i) (cap : ∀ x, load rows w x ≤ 1)
    (n : ℕ) (two : 2 ≤ n) (high : 2 * (n : ℝ) < score rows w) :
    let X := firstLink rows t v a j
    (X.card = 2 → PairingFills
      (hide (fun i => PhysicalLinks.add X current i \ X) none) (n - 1 - 1)) ∧
    (X.card = 3 → PairingFills
      (hide (fun i => (PhysicalLinks.add X current i).image (PhysicalLinks.shrink X)) none)
        (n - 1 - 1)) := by
  let X := firstLink rows t v a j
  have hn : none ∈ X := noneIn
  have step : 2 ≤ X.card → ∃ z : I, some z ∈ X := by
    intro numerous
    have available : (X.erase none).Nonempty := by
      apply Finset.card_pos.mp
      rw [Finset.card_erase_of_mem hn]
      omega
    obtain ⟨key, hit⟩ := available
    cases key with
    | none => exact (Finset.notMem_erase _ _ hit).elim
    | some z => exact ⟨z, Finset.mem_of_mem_erase hit⟩
  have jFormula : X = ((rows j).erase a).image (PhysicalLinks.shrink (rows v)) := by
    simp [X, firstLink, hide, twoReduced, jt, jv]
  let cert := ownCharge rows w nonneg cap
  let extended := cert.addLabel (∅ : Finset I)
  have data (z : I) (hz : some z ∈ X) :
      let cut : Finset I := {a,c,d,z}
      let move (g : I) := some (TwoValueLinks.reroute p a g)
      Set.InjOn move {x | x ∉ cut} ∧ cut.card ≤ 4 ∧
      (∀ i, i = v ∨ i = j → ((rows i \ cut).image move).card ≤ 1) ∧
      (∀ i, i ≠ v → i ≠ j → (rows i \ cut).image move ⊆ current i \ {none, some z}) := by
    dsimp only
    let cut : Finset I := {a,c,d,z}
    let move (g : I) := some (TwoValueLinks.reroute p a g)
    have zj := imageSome (jFormula ▸ hz)
    have za := (Finset.mem_erase.mp zj.1).1
    have cardCut : cut.card ≤ 4 := by
      have h1 := Finset.card_insert_le a ({c,d,z} : Finset I)
      have h2 := Finset.card_insert_le c ({d,z} : Finset I)
      have h3 := Finset.card_insert_le d ({z} : Finset I)
      simp only [Finset.card_singleton] at h3
      dsimp [cut]
      omega
    have inj : Set.InjOn move {x | x ∉ cut} := by
      intro x hx y hy eq
      exact TwoValueLinks.reroute_injective p a x y
        (fun e => hx (e ▸ Finset.mem_insert_self a _))
        (fun e => hy (e ▸ Finset.mem_insert_self a _)) (Option.some.inj eq)
    have rowV : ((rows v \ cut).image move).card ≤ 1 := by
      apply Finset.card_image_le.trans
      apply cutSingleton (p := p)
      intro g hg neq
      rw [V] at hg
      simp only [Finset.mem_insert, Finset.mem_singleton] at hg
      simp only [cut, Finset.mem_insert, Finset.mem_singleton]
      rcases hg with e | e | e
      · exact (neq e).elim
      · exact Or.inr (Or.inl e)
      · exact Or.inr (Or.inr (Or.inl e))
    have hitsOutside {g : I} (outside : g ∉ cut) (notP : g ≠ p) :
        g ∉ rows v ∧ g ≠ a ∧ g ≠ z := by
      have z1 : g ≠ z := fun eq => outside (by simp [cut, eq])
      have a1 : g ≠ a := fun eq => outside (by simp [cut, eq])
      have c1 : g ≠ c := fun eq => outside (by simp [cut, eq])
      have d1 : g ≠ d := fun eq => outside (by simp [cut, eq])
      exact ⟨by simp [V, notP, c1, d1],a1,z1⟩
    have rowJ : (rows j \ cut).image move ⊆ X \ {none,some z} := by
      intro g hg
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hg
      obtain ⟨row, outside⟩ := Finset.mem_sdiff.mp hx
      have xp : x ≠ p := fun e => unique j jt jv (e ▸ row)
      obtain ⟨nV,xa,xz⟩ := hitsOutside outside xp
      have inX : some x ∈ X := by
        rw [jFormula]
        exact Finset.mem_image.mpr ⟨x, Finset.mem_erase.mpr ⟨xa,row⟩, by simp [PhysicalLinks.shrink,nV]⟩
      simp [move, TwoValueLinks.reroute, xp, inX, xz]
    refine ⟨inj,cardCut,?_,?_⟩
    · intro i fixed
      rcases fixed with eq | eq
      · simpa only [eq] using rowV
      · have both : ({none,some z} : Finset (Option I)) ⊆ X := by
          exact Finset.insert_subset_iff.mpr ⟨hn,Finset.singleton_subset_iff.mpr hz⟩
        have counted := Finset.card_sdiff_add_card_eq_card both
        simp only [Finset.card_insert_of_notMem (by simp : (none : Option I) ∉ {some z}),
          Finset.card_singleton] at counted
        rw [eq]
        exact (Finset.card_le_card rowJ).trans (by have bound : X.card ≤ 3 := short j; omega)
    · intro i iv ij item hi
      obtain ⟨g,hg,rfl⟩ := Finset.mem_image.mp hi
      obtain ⟨row, outside⟩ := Finset.mem_sdiff.mp hg
      by_cases gp : g = p
      · have it : i = t := by
          by_contra away
          exact unique i away iv (gp ▸ row)
        subst i
        have share : some a ∈ firstLink rows t v a t := by
          simp only [firstLink, hide, ite_eq_right tv, twoReduced, true_or, ite_true]
          exact Finset.mem_image.mpr ⟨a,hat,by simp [PhysicalLinks.shrink,av]⟩
        have allowed := inside t (Finset.mem_erase.mpr ⟨by simp,share⟩)
        simp [TwoValueLinks.reroute, gp, allowed, Ne.symm za]
      · obtain ⟨nV,ga,gz⟩ := hitsOutside outside gp
        have row' : g ∈ twoReduced rows t v a i := by
          unfold twoReduced
          split_ifs
          · exact row
          · exact Finset.mem_erase.mpr ⟨ga,row⟩
        have share : some g ∈ firstLink rows t v a i := by
          simp only [firstLink, hide, ite_eq_right iv]
          exact Finset.mem_image.mpr ⟨g,row',by simp [PhysicalLinks.shrink,nV]⟩
        have allowed := inside i (Finset.mem_erase.mpr ⟨by simp,share⟩)
        simp [TwoValueLinks.reroute, gp, allowed, gz]
  change (_ → PairingFills (hide (fun i => PhysicalLinks.add X current i \ X) none) _) ∧
    (_ → PairingFills (hide (fun i => (PhysicalLinks.add X current i).image (PhysicalLinks.shrink X)) none) _)
  constructor
  · intro k
    change X.card = 2 at k
    obtain ⟨z,hz⟩ := step (by omega)
    let cut : Finset I := {a,c,d,z}
    let move (g : I) := some (TwoValueLinks.reroute p a g)
    obtain ⟨inj,count,small,fit⟩ := data z hz
    have eqX : X = {none,some z} :=
      (Finset.eq_of_subset_of_card_le (show {none,some z} ⊆ X by
        exact Finset.insert_subset_iff.mpr ⟨hn,Finset.singleton_subset_iff.mpr hz⟩) (by simp [k])).symm
    let next := hide (fun i => PhysicalLinks.add X current i \ X) none
    have atSome (i : L) : next (some i) = current i \ X := by simp [next, hide, PhysicalLinks.add]
    have atNone : next none = ∅ := by simp [next, hide]
    have grounded (i : Option L) : next i ⊆ midGround \ X := by
      cases i with
      | none => simp [atNone]
      | some i =>
        intro g hg
        rw [atSome] at hg
        exact Finset.mem_sdiff.mpr ⟨onGround i (bounded i (Finset.mem_sdiff.mp hg).1),
          (Finset.mem_sdiff.mp hg).2⟩
    have few (i : Option L) : (next i).card ≤ 3 := by
      cases i with
      | none => simp [atNone]
      | some i =>
        rw [atSome]
        exact (Finset.card_le_card (Finset.sdiff_subset.trans (bounded i))).trans (short i)
    have smaller : (midGround \ X).card < m :=
      (Finset.card_le_card Finset.sdiff_subset).trans_lt (by omega)
    rw [show n - 1 - 1 = n - 2 by omega]
    apply fillByCut ih extended next _ smaller grounded few cut move inj _ n 2 two high count
    intro i enough
    by_cases fixed : i = v ∨ i = j
    · have bad := small i fixed
      change 2 ≤ ((rows i \ cut).image move).card at enough
      change ((rows i \ cut).image move).card ≤ 1 at bad
      omega
    · have h := fit i (fun e => fixed (Or.inl e)) (fun e => fixed (Or.inr e))
      change ((rows i \ cut).image move) ⊆ next (some i)
      simpa only [atSome, eqX] using h
  · intro k
    change X.card = 3 at k
    obtain ⟨z,hz⟩ := step (by omega)
    let cut : Finset I := {a,c,d,z}
    let move (g : I) := some (TwoValueLinks.reroute p a g)
    obtain ⟨inj,count,small,fit⟩ := data z hz
    have noZ {g : I} (hg : g ∉ cut) : move g ∉ ({none,some z} : Finset (Option I)) := by
      have notZ : g ≠ z := fun e => hg (by simp [cut,e])
      have za : z ≠ a := (Finset.mem_erase.mp (imageSome (jFormula ▸ hz)).1).1
      by_cases e : g = p
      · simp [move, TwoValueLinks.reroute, e,Ne.symm za]
      · simp [move, TwoValueLinks.reroute, e,notZ]
    let f := PhysicalLinks.shrink X ∘ move
    have injective : Set.InjOn f {g | g ∉ cut} := by
      intro x hx y hy eq
      apply inj hx hy
      by_cases inX : move x ∈ X <;> by_cases inY : move y ∈ X
      · have safeX := noZ hx
        have safeY := noZ hy
        have cutOne : (X \ {none,some z}).card = 1 := by
          have h := Finset.card_sdiff_add_card_eq_card
            (show ({none,some z} : Finset (Option I)) ⊆ X from
              Finset.insert_subset_iff.mpr ⟨hn,Finset.singleton_subset_iff.mpr hz⟩)
          have bcard : ({none,some z} : Finset (Option I)).card = 2 := by simp
          omega
        obtain ⟨item,same⟩ := Finset.card_eq_one.mp cutOne
        have h1 := Finset.mem_sdiff.mpr ⟨inX,safeX⟩
        have h2 := Finset.mem_sdiff.mpr ⟨inY,safeY⟩
        rw [same, Finset.mem_singleton] at h1 h2
        exact h1.trans h2.symm
      · simp [f,PhysicalLinks.shrink,inX,inY] at eq
      · simp [f,PhysicalLinks.shrink,inX,inY] at eq
      · change PhysicalLinks.shrink X (move x) = PhysicalLinks.shrink X (move y) at eq
        unfold PhysicalLinks.shrink at eq
        rw [ite_eq_right inX, ite_eq_right inY] at eq
        exact Option.some.inj eq
    obtain ⟨g2,card2,contained⟩ := linkTripleGround (onGround j) k
    let next := hide (fun i => (PhysicalLinks.add X current i).image (PhysicalLinks.shrink X)) none
    have atSome (i : L) : next (some i) = (current i).image (PhysicalLinks.shrink X) := by
      simp [next,hide,PhysicalLinks.add]
    have atNone : next none = ∅ := by simp [next,hide]
    have used (i : Option L) : next i ⊆ g2 := by
      cases i with
      | none => simp [atNone]
      | some i => rw [atSome]; exact contained _ ((bounded i).trans (onGround i))
    have few (i : Option L) : (next i).card ≤ 3 := by
      cases i with
      | none => simp [atNone]
      | some i =>
        rw [atSome]
        exact Finset.card_image_le.trans ((Finset.card_le_card (bounded i)).trans (short i))
    rw [show n - 1 - 1 = n - 2 by omega]
    apply fillByCut ih extended next g2 (by omega) used few cut f injective _ n 2 two high count
    intro i enough
    change ((rows i \ cut).image f) ⊆ next (some i)
    have images : (rows i \ cut).image f = ((rows i \ cut).image move).image (PhysicalLinks.shrink X) :=
      (Finset.image_image ..).symm
    rw [images, atSome]
    by_cases fixed : i = v ∨ i = j
    · have bad := (Finset.card_image_le (s := (rows i \ cut).image move)
        (f := PhysicalLinks.shrink X)).trans (small i fixed)
      change 2 ≤ ((rows i \ cut).image f).card at enough
      rw [images] at enough
      omega
    · exact Finset.image_subset_image ((fit i (fun e => fixed (Or.inl e)) (fun e => fixed (Or.inr e))).trans
        Finset.sdiff_subset)

/-- 两张名单只共享一件实物时，从两层锥依次恢复链接中的公共符号。 -/
theorem lowTwoTripleSingle (ih : FillBelow.{u} m) (ground : Finset I) (size : ground.card = m)
    (rows : L → Finset I) (onGround : ∀ i, rows i ⊆ ground)
    (short : ∀ i, (rows i).card ≤ 3) (w : L → ℝ) (nonneg : ∀ i, 0 ≤ w i)
    (cap : ∀ g, load rows w g ≤ 1) (n : ℕ) (pos : 0 < n)
    (high : 2 * (n : ℝ) < score rows w)
    (t v : L) (tv : t ≠ v) (p a c d : I) (pa : p ≠ a)
    (hp : p ∈ rows t) (ha : a ∈ rows t) (av : a ∉ rows v)
    (V : rows v = {p,c,d}) (three : (rows v).card = 3)
    (unique : ∀ i, i ≠ t → i ≠ v → p ∉ rows i) : PairingFills rows n := by
  let reduced := twoReduced rows t v a
  have atV : reduced v = rows v := by simp [reduced, twoReduced]
  let mid := firstLink rows t v a
  have atMidV : mid v = ∅ := by simp [mid,firstLink,hide]
  have share : {none,some a} ⊆ mid t := by
    have pv : p ∈ rows v := by simp [V]
    have ht : mid t = (rows t).image (PhysicalLinks.shrink (rows v)) := by
      simp [mid, firstLink, hide, twoReduced,tv]
    rw [ht]
    refine Finset.insert_subset_iff.mpr ⟨?_, Finset.singleton_subset_iff.mpr ?_⟩
    · exact Finset.mem_image.mpr ⟨p,hp,by simp [PhysicalLinks.shrink,pv]⟩
    · exact Finset.mem_image.mpr ⟨a,ha,by simp [PhysicalLinks.shrink,av]⟩
  have pairCount : ({none,some a} : Finset (Option I)).card = 2 := by simp
  have deriveMiddle : PairingFills mid (n - 1) := by
    by_cases zero : n = 1
    · rw [zero]
      intro chain hchain cycle
      apply SantaClausChains.fillCone hchain cycle t
      rintro s ⟨_,card⟩ fresh
      have empty : s = ∅ := Finset.card_eq_zero.mp card
      subst s
      refine ⟨PhysicalLinks.faceInsertPrivate mid ∅ t fresh {none,some a} pairCount share
        (by simp) (PhysicalLinks.faceEmpty mid), by simp⟩
    · have two : 2 ≤ n := by omega
      obtain ⟨g,gCount,contained⟩ := linkTripleGround (onGround v) three
      have counted : g.card + 2 = m := gCount.trans size
      have midSub (i : L) : mid i ⊆ g := by
        by_cases iv : i = v
        · subst i; simp [atMidV]
        · simpa [mid,firstLink,hide,iv] using
            contained _ ((twoReduced_sub rows t v a i).trans (onGround i))
      have few (i : L) : (mid i).card ≤ 3 := by
        by_cases iv : i = v
        · subst i; simp [atMidV]
        · simpa [mid,firstLink,hide,iv] using (Finset.card_image_le
            (s := reduced i) (f := PhysicalLinks.shrink (rows v))).trans
              ((Finset.card_le_card (twoReduced_sub rows t v a i)).trans (short i))
      refine restoreDeletedWith mid few (n - 1) (by omega) none (fun i => i ≠ t)
        ?_ (Finset.univ.erase t) (fun _ hi => (Finset.mem_erase.mp hi).1) ?_
      · intro current j jt hj controlled bounded
        have jv : j ≠ v := by intro e; subst j; simp [atMidV] at hj
        exact doubleLinkCut ih g counted rows t v j tv jt jv p a c d av ha V unique
          current controlled bounded midSub few hj w nonneg cap n two high
      · let start (i : L) := if i ∈ Finset.univ.erase t then (mid i).erase none else mid i
        have atT : start t = mid t := by simp [start]
        apply fillOfPrivatePair start (n - 1) t {none,some a} pairCount (by rw [atT]; exact share)
        intro i it
        apply Finset.disjoint_left.mpr
        intro x hx pair
        have h : x ∈ (mid i).erase none := by simpa [start,it] using hx
        rcases Finset.mem_insert.mp pair with rfl | rest
        · exact Finset.notMem_erase _ _ h
        · obtain rfl := Finset.mem_singleton.mp rest
          have iv : i ≠ v := by intro e; subst i; simp [atMidV] at h
          have other : mid i = ((rows i).erase a).image (PhysicalLinks.shrink (rows v)) := by
            simp [mid,firstLink,hide,twoReduced,it,iv]
          rw [other] at h
          exact absentSome _ _ _ (Finset.mem_of_mem_erase h)
  apply finishTwoReduced ih ground size rows onGround short w nonneg cap n pos high t v a
  apply pairingAttachTriple reduced v n pos (atV ▸ three)
    (twoReduced_fillBefore rows t v tv p a pa hp ha unique n)
  rw [atV]
  exact deriveMiddle

end TwoValueSanta
