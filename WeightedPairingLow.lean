import WeightedPairingInduction

namespace TwoValueSanta

universe u

variable {I L : Type u} [DecidableEq I] [DecidableEq L] [Fintype L]

def ownCharge (rows : L → Finset I) (w : L → ℝ) (nonneg : ∀ i, 0 ≤ w i)
    (cap : ∀ g, load rows w g ≤ 1) : PairingCharge (A := L) rows :=
  ⟨rows, w, id, fun _ => Finset.Subset.rfl, nonneg, cap⟩

private theorem pairCard {p a : I} (ne : p ≠ a) : ({p,a} : Finset I).card = 2 := by
  simp [ne]

private theorem availablePair {X : Finset I} {p a : I} (hp : p ∈ X) (ha : a ∈ X) :
    ({p,a} : Finset I) ⊆ X := by
  simp [Finset.insert_subset_iff, hp, ha]

/-- 实物仅在一个选项中出现时，暂时留出另一件实物得到锥。 -/
theorem lowOne (ih : FillBelow.{u} m) (ground : Finset I) (size : ground.card = m)
    (rows : L → Finset I) (onGround : ∀ i, rows i ⊆ ground)
    (short : ∀ i, (rows i).card ≤ 3) (w : L → ℝ) (nonneg : ∀ i, 0 ≤ w i)
    (cap : ∀ g, load rows w g ≤ 1) (n : ℕ) (pos : 0 < n)
    (high : 2 * (n : ℝ) < score rows w)
    (v : L) (p a : I) (ne : p ≠ a) (hp : p ∈ rows v) (ha : a ∈ rows v)
    (unique : ∀ i, i ≠ v → p ∉ rows i) : PairingFills rows n := by
  let pending := Finset.univ.erase v
  let reduced (i : L) := if i ∈ pending then (rows i).erase a else rows i
  have atV : reduced v = rows v := by simp [reduced, pending]
  have fill : PairingFills reduced n := by
    apply fillOfPrivatePair reduced n v {p,a} (pairCard ne) (by rw [atV]; exact availablePair hp ha)
    intro i other
    apply Finset.disjoint_left.mpr
    intro g present pair
    have kept : g ∈ (rows i).erase a := by simpa [reduced, pending, other] using present
    rcases Finset.mem_insert.mp pair with rfl | only
    · exact unique i other (Finset.mem_of_mem_erase kept)
    · obtain rfl := Finset.mem_singleton.mp only
      exact Finset.notMem_erase _ _ kept
  exact restoreDeletedGood ih ground size rows onGround short
    (ownCharge rows w nonneg cap) n pos (by exact high) a pending fill

/-- 只让两个含 p 的真实标签暂时保留另一件物品，而后恢复其余标签。 -/
def twoReduced (rows : L → Finset I) (t v : L) (a : I) (i : L) :=
  if i = t ∨ i = v then rows i else (rows i).erase a

omit [Fintype L] in
theorem twoReduced_sub (rows : L → Finset I) (t v : L) (a : I) (i : L) :
    twoReduced rows t v a i ⊆ rows i := by
  unfold twoReduced
  split_ifs
  · exact Finset.Subset.rfl
  · exact Finset.erase_subset _ _

omit [Fintype L] in
theorem twoReduced_fillBefore (rows : L → Finset I) (t v : L) (ne : t ≠ v)
    (p a : I) (different : p ≠ a) (hp : p ∈ rows t) (ha : a ∈ rows t)
    (unique : ∀ i, i ≠ t → i ≠ v → p ∉ rows i) (n : ℕ) :
    PairingFills (hide (twoReduced rows t v a) v) n := by
  let current := hide (twoReduced rows t v a) v
  have atT : current t = rows t := by simp [current, hide, twoReduced, ne]
  apply fillOfPrivatePair current n t {p,a} (pairCard different) (by rw [atT]; exact availablePair hp ha)
  intro i notT
  by_cases eq : i = v
  · simp [current, hide, eq]
  · apply Finset.disjoint_left.mpr
    intro g present pair
    have kept : g ∈ (rows i).erase a := by simpa [current, hide, twoReduced, notT, eq] using present
    rcases Finset.mem_insert.mp pair with rfl | only
    · exact unique i notT eq (Finset.mem_of_mem_erase kept)
    · obtain rfl := Finset.mem_singleton.mp only
      exact Finset.notMem_erase _ _ kept

theorem finishTwoReduced (ih : FillBelow.{u} m) (ground : Finset I) (size : ground.card = m)
    (rows : L → Finset I) (onGround : ∀ i, rows i ⊆ ground)
    (short : ∀ i, (rows i).card ≤ 3) (w : L → ℝ) (nonneg : ∀ i, 0 ≤ w i)
    (cap : ∀ g, load rows w g ≤ 1) (n : ℕ) (pos : 0 < n)
    (high : 2 * (n : ℝ) < score rows w) (t v : L) (a : I)
    (reduced : PairingFills (twoReduced rows t v a) n) : PairingFills rows n := by
  apply restoreDeletedGood ih ground size rows onGround short (ownCharge rows w nonneg cap)
    n pos (by exact high) a (Finset.univ \ {t,v})
  have same : (fun i => if i ∈ (Finset.univ \ ({t,v} : Finset L)) then (rows i).erase a else rows i) =
      twoReduced rows t v a := by
    funext i
    by_cases eq : i = t ∨ i = v <;> simp [twoReduced, Finset.mem_insert, eq]
  rwa [same]

/-- 低度两标签，第二张只有两件。交于 p 时用 p 向 a 的单射换名。 -/
theorem lowTwoPair (ih : FillBelow.{u} m) (ground : Finset I) (size : ground.card = m)
    (rows : L → Finset I) (onGround : ∀ i, rows i ⊆ ground)
    (short : ∀ i, (rows i).card ≤ 3) (w : L → ℝ) (nonneg : ∀ i, 0 ≤ w i)
    (cap : ∀ g, load rows w g ≤ 1) (n : ℕ) (pos : 0 < n)
    (high : 2 * (n : ℝ) < score rows w)
    (t v : L) (ne : t ≠ v) (p a c : I) (pa : p ≠ a) (pc : p ≠ c)
    (hp : p ∈ rows t) (ha : a ∈ rows t) (hv : rows v = {p,c})
    (unique : ∀ i, i ≠ t → i ≠ v → p ∉ rows i) : PairingFills rows n := by
  let reduced := twoReduced rows t v a
  have sub (i : L) := twoReduced_sub rows t v a i
  have atT : reduced t = rows t := by simp [reduced, twoReduced]
  have atV : reduced v = {p,c} := by simp [reduced, twoReduced, hv]
  have before := twoReduced_fillBefore rows t v ne p a pa hp ha unique n
  apply finishTwoReduced ih ground size rows onGround short w nonneg cap n pos high t v a
  by_cases ac : a = c
  · subst c
    apply attachPairByCut ih (ownCharge rows w nonneg cap) ground size reduced
      (fun i => (sub i).trans (onGround i)) (fun i => (Finset.card_le_card (sub i)).trans (short i)) v
      (by rw [atV]; exact pairCard pa) n pos high before {p,a} id (fun _ _ _ _ h => h) (by rw [pairCard pa])
    change ∀ i, 2 ≤ ((rows i \ {p,a}).image id).card →
      ((rows i \ {p,a}).image id) ⊆ hide (fun j => reduced j \ reduced v) v i
    simp only [Finset.image_id]
    intro i count g hg
    by_cases iv : i = v
    · subst i
      rw [hv, Finset.sdiff_self, Finset.card_empty] at count
      omega
    rw [hide, ite_eq_right iv, atV]
    have h := Finset.mem_sdiff.mp hg
    refine Finset.mem_sdiff.mpr ⟨?_, h.2⟩
    by_cases it : i = t
    · rw [it, atT]
      exact it ▸ h.1
    · have neq : g ≠ a := fun e => h.2 (by simp [e])
      simp [reduced, twoReduced, it, iv, neq, h.1]
  let cut : Finset I := {a,c}
  let f := TwoValueLinks.reroute p a
  have inj : Set.InjOn f {g | g ∉ cut} := by
    intro x hx y hy
    exact TwoValueLinks.reroute_injective p a x y
      (fun eq => hx (eq ▸ Finset.mem_insert_self a _))
      (fun eq => hy (eq ▸ Finset.mem_insert_self a _))
  apply attachPairByCut ih (ownCharge rows w nonneg cap) ground size reduced
    (fun i => (sub i).trans (onGround i)) (fun i => (Finset.card_le_card (sub i)).trans (short i)) v
    (by rw [atV]; exact pairCard pc) n pos high before cut f inj
    (Finset.card_insert_le _ _ |>.trans (by simp))
  change ∀ i, 2 ≤ ((rows i \ cut).image f).card →
    ((rows i \ cut).image f) ⊆ hide (fun j => reduced j \ reduced v) v i
  intro i count g hg
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hg
  obtain ⟨xRow, xCut⟩ := Finset.mem_sdiff.mp hx
  have xa : x ≠ a := fun eq => xCut (eq ▸ Finset.mem_insert_self a _)
  have xc : x ≠ c := fun eq => xCut (eq ▸ (by simp [cut] : c ∈ cut))
  by_cases iv : i = v
  · subst i
    have only : rows v \ cut ⊆ {p} := by
      intro y hy
      obtain ⟨hy, outside⟩ := Finset.mem_sdiff.mp hy
      rw [hv] at hy
      rcases Finset.mem_insert.mp hy with rfl | hy
      · simp
      · obtain rfl := Finset.mem_singleton.mp hy
        exact (outside (by simp [cut])).elim
    have small := (Finset.card_image_le (s := rows v \ cut) (f := f)).trans (Finset.card_le_card only)
    simp only [Finset.card_singleton] at small
    omega
  rw [hide, ite_eq_right iv, atV]
  by_cases it : i = t
  · subst i
    rw [atT]
    by_cases xp : x = p
    · simp [f, TwoValueLinks.reroute, xp, ha, Ne.symm pa, ac]
    · simp [f, TwoValueLinks.reroute, xp, xc, xRow]
  · have xp : x ≠ p := fun eq => unique i it iv (eq ▸ xRow)
    simp [reduced, twoReduced, f, TwoValueLinks.reroute, it, iv, xp, xa, xc, xRow]

/-- 共有两件物品时，直接隐藏第二个标签，再取第一个公共物品为链接收缩的根。 -/
theorem lowTwoTripleShared (ih : FillBelow.{u} m) (ground : Finset I) (size : ground.card = m)
    (rows : L → Finset I) (onGround : ∀ i, rows i ⊆ ground)
    (short : ∀ i, (rows i).card ≤ 3) (w : L → ℝ) (nonneg : ∀ i, 0 ≤ w i)
    (cap : ∀ g, load rows w g ≤ 1) (n : ℕ) (pos : 0 < n)
    (high : 2 * (n : ℝ) < score rows w)
    (t v : L) (ne : t ≠ v) (p a : I) (pa : p ≠ a)
    (hp : p ∈ rows t) (ha : a ∈ rows t) (hv : p ∈ rows v) (av : a ∈ rows v)
    (three : (rows v).card = 3)
    (unique : ∀ i, i ≠ t → i ≠ v → p ∉ rows i) : PairingFills rows n := by
  let reduced := twoReduced rows t v a
  have sub (i : L) := twoReduced_sub rows t v a i
  have atV : reduced v = rows v := by simp [reduced, twoReduced]
  apply finishTwoReduced ih ground size rows onGround short w nonneg cap n pos high t v a
  apply attachTripleByRoot ih (ownCharge rows w nonneg cap) ground size reduced
    (fun i => (sub i).trans (onGround i)) (fun i => (Finset.card_le_card (sub i)).trans (short i))
    v (atV ▸ three) n pos high (twoReduced_fillBefore rows t v ne p a pa hp ha unique n)
    p (atV ▸ hv)
  change ∀ i, 2 ≤ ((rows i \ (reduced v).erase p).image (PhysicalLinks.shrink (reduced v))).card →
    ((rows i \ (reduced v).erase p).image (PhysicalLinks.shrink (reduced v))) ⊆
      hide (fun j => (reduced j).image (PhysicalLinks.shrink (reduced v))) v i
  rw [atV]
  intro i count g hg
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hg
  obtain ⟨xRow, xCut⟩ := Finset.mem_sdiff.mp hx
  by_cases iv : i = v
  · subst i
    have only : rows v \ (rows v).erase p ⊆ {p} := by
      intro y hy
      obtain ⟨hin, hout⟩ := Finset.mem_sdiff.mp hy
      apply Finset.mem_singleton.mpr
      by_contra neq
      exact hout (Finset.mem_erase.mpr ⟨neq, hin⟩)
    have small := (Finset.card_image_le (s := rows v \ (rows v).erase p)
      (f := PhysicalLinks.shrink (rows v))).trans (Finset.card_le_card only)
    simp only [Finset.card_singleton] at small
    omega
  rw [hide, ite_eq_right iv]
  apply Finset.mem_image_of_mem
  by_cases it : i = t
  · subst i
    simpa [reduced, twoReduced] using xRow
  · have xa : x ≠ a := fun eq => xCut (eq ▸ Finset.mem_erase.mpr ⟨Ne.symm pa,av⟩)
    simp [reduced, twoReduced, it, iv, xa, xRow]

end TwoValueSanta
