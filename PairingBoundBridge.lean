import ColorAllocation
import PairingScores

namespace TwoValueSanta

open SantaClausChains
open scoped BigOperators

variable {I L : Type*} [DecidableEq L]

/-- 配对复形在面大小这一维度上的增广链填充。 -/
def PairingFills (rows : L → Finset I) (n : ℕ) : Prop :=
  ∀ c ∈ supported {s | PhysicalLinks.Face rows s ∧ s.card = n}, boundary c = 0 →
    ∃ b ∈ supported {s | PhysicalLinks.Face rows s ∧ s.card = n + 1}, boundary b = c

/-- 真正的可行配对复形中的锥判据。 -/
theorem fillOfPrivatePair [DecidableEq I] (rows : L → Finset I) (n : ℕ) (v : L)
    (pair : Finset I) (qty : pair.card = 2) (inside : pair ⊆ rows v)
    (exclusive : ∀ w, w ≠ v → Disjoint (rows w) pair) : PairingFills rows n := by
  intro c hc closed
  apply fillCone hc closed v
  rintro s ⟨valid, card⟩ fresh
  refine ⟨PhysicalLinks.faceInsertPrivate rows s v fresh pair qty inside ?_ valid, ?_⟩
  · intro w hw
    exact exclusive w (fun eq => fresh (eq ▸ hw))
  · rw [Finset.card_insert_of_notMem fresh, card]

/-- 加入缩小副本后恢复原标签。任一真实面上，同源副本不会改变链的维度。 -/
theorem pairingFillsRetract [DecidableEq I] {L' : Type*} [DecidableEq L']
    (oldMenu : L → Finset I) (expandedMenu : L' → Finset I)
    (incl : L → L') (back : L' → L) (identity : ∀ i, 2 ≤ (oldMenu i).card → back (incl i) = i)
    (kept : ∀ i, oldMenu i ⊆ expandedMenu (incl i))
    (fits : ∀ j, expandedMenu j ⊆ oldMenu (back j)) (short : ∀ i, (oldMenu i).card ≤ 3)
    (n : ℕ) (fill : PairingFills expandedMenu n) : PairingFills oldMenu n := by
  intro c hc cycle
  have forward (s : Finset L) (hs : s ∈ {s | PhysicalLinks.Face oldMenu s ∧ s.card = n}) :
      s.image incl ∈ {s | PhysicalLinks.Face expandedMenu s ∧ s.card = n} := by
    have injective : Set.InjOn incl s := by
      intro a ha b hb eq
      exact (identity a (PhysicalLinks.facePointCapacity hs.1 ha)).symm.trans
        ((congrArg back eq).trans (identity b (PhysicalLinks.facePointCapacity hs.1 hb)))
    exact ⟨PhysicalLinks.faceImage oldMenu expandedMenu incl kept s hs.1,
      (Finset.card_image_of_injOn injective).trans hs.2⟩
  have reverse (s : Finset L') (hs : s ∈ {s | PhysicalLinks.Face expandedMenu s ∧ s.card = n + 1}) :
      s.image back ∈ {s | PhysicalLinks.Face oldMenu s ∧ s.card = n + 1} :=
    ⟨PhysicalLinks.faceImage expandedMenu oldMenu back fits s hs.1,
      (Finset.card_image_of_injOn
        (PhysicalLinks.noRepeatedCopies expandedMenu oldMenu back fits short hs.1)).trans hs.2⟩
  exact fillRetract incl back forward reverse
    (fun _ hs i hi => identity i (PhysicalLinks.facePointCapacity hs.1 hi)) fill hc cycle

/-- 评分为正就至少有一个可行顶点，因而可以填充空面上的任意系数。 -/
theorem fillZeroOfPositiveScore [DecidableEq I] [Fintype L]
    (rows : L → Finset I) (w : L → ℝ) (positive : 0 < score rows w) :
    PairingFills rows 0 := by
  classical
  have somePair : ∃ v, 2 ≤ (rows v).card := by
    by_contra h
    push Not at h
    have zero (i : L) : (rows i).card - 1 = 0 := by specialize h i; omega
    simp [score, zero] at positive
  obtain ⟨v, size⟩ := somePair
  obtain ⟨pair, sub, qty⟩ := Finset.exists_subset_card_eq size
  intro c hc cycle
  apply fillCone hc cycle v
  rintro s ⟨_, card⟩ fresh
  have empty := Finset.card_eq_zero.mp card
  subst s
  refine ⟨?_, by simp⟩
  apply PhysicalLinks.faceInsertPrivate rows ∅ v fresh pair qty sub
  · simp
  · exact PhysicalLinks.faceEmpty rows

/-- 归纳只计算仍会出现的实物。类型可以缩到实际幸存的有限底集。 -/
def restrictGoods [DecidableEq I] (available : Finset I) (rows : L → Finset I)
    (v : L) : Finset (↥available) :=
  available.attach.filter (fun item => item.val ∈ rows v)

omit [DecidableEq L] in
theorem restrictGoods_map [DecidableEq I] (available : Finset I) (rows : L → Finset I)
    (present : ∀ v, rows v ⊆ available) (v : L) :
    (restrictGoods available rows v).map (Function.Embedding.subtype _) = rows v := by
  ext x
  constructor
  · intro hx
    obtain ⟨item, selected, rfl⟩ := Finset.mem_map.mp hx
    exact (Finset.mem_filter.mp selected).2
  · intro hx
    exact Finset.mem_map.mpr ⟨⟨x, present v hx⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hx⟩, rfl⟩

theorem restrictGoods_fill [DecidableEq I] (available : Finset I) (rows : L → Finset I)
    (present : ∀ v, rows v ⊆ available) (n : ℕ) :
    PairingFills (restrictGoods available rows) n ↔ PairingFills rows n := by
  have same (s : Finset L) : PhysicalLinks.Face (restrictGoods available rows) s ↔
      PhysicalLinks.Face rows s := by
    unfold PhysicalLinks.Face
    have maps : (fun i : s =>
        (restrictGoods available rows i).map (Function.Embedding.subtype _)) = fun i : s => rows i :=
      funext fun i => restrictGoods_map available rows present i
    rw [← maps]
    exact (PhysicalLinks.servesMap _ _).symm
  simp only [PairingFills, same]

omit [DecidableEq L] in
/-- 把计分表也限制到底集类型后，评分原样保留，每个幸存物品沿用原负载。 -/
theorem restrictGoods_charge [DecidableEq I] [Fintype L]
    (available : Finset I) (rows : L → Finset I) (w : L → ℝ)
    (present : ∀ v, rows v ⊆ available) :
    score (restrictGoods available rows) w = score rows w ∧
      ∀ g : available, load (restrictGoods available rows) w g = load rows w g.val := by
  constructor
  · unfold score
    apply Finset.sum_congr rfl
    intro i _
    have card : (restrictGoods available rows i).card = (rows i).card := by
      rw [← Finset.card_map (Function.Embedding.subtype _), restrictGoods_map _ _ present]
    simp only [card]
  · intro g
    unfold load
    apply Finset.sum_congr rfl
    intro i _
    simp [restrictGoods]

variable {P G : Type*} [Fintype P] [Fintype G] [DecidableEq P] [DecidableEq G]

section Normalize

variable {liked : P → Finset G} {big : Finset G} {w : P → Finset G → ℝ}
variable [DecidableEq (Label w)] [Fintype (Label w)]

/-- 没有颜色资格的标签给空名单。它不能出现在任何可行面中。 -/
def colorRows (cert : TripleCertificate liked big w) (s : Finset P)
    (i : Label w) : Finset (Symbol G) := if i.val.1 ∈ s then rows cert i else ∅

omit [DecidableEq (Label w)] [Fintype (Label w)] in
/-- 对该复形作颜色限制，等同于去掉相应标签的可选物品。 -/
theorem faceColorRows (cert : TripleCertificate liked big w) (s : Finset P) (t : Finset (Label w)) :
    PhysicalLinks.Face (colorRows cert s) t ↔
      PhysicalLinks.Face (rows cert) t ∧ t.image (fun i => i.val.1) ⊆ s := by
  classical
  have same (colors : t.image (fun i => i.val.1) ⊆ s) :
      (fun i : t => colorRows cert s i) = (fun i : t => rows cert i) := by
    funext i
    simp [colorRows, colors (Finset.mem_image_of_mem _ i.property)]
  constructor
  · intro h
    have colors : t.image (fun i => i.val.1) ⊆ s := by
      intro p hp
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp
      by_contra outside
      obtain ⟨give, bound, _⟩ := h
      obtain ⟨sub, two⟩ := bound ⟨i, hi⟩
      have none : give ⟨i, hi⟩ ⊆ ∅ := by
        simpa only [colorRows, ite_eq_right outside] using sub
      rw [Finset.subset_empty.mp none, Finset.card_empty] at two
      omega
    refine ⟨?_, colors⟩
    change PhysicalLinks.Serves (fun i : t => rows cert i)
    rw [← same colors]
    exact h
  · rintro ⟨h, colors⟩
    rw [PhysicalLinks.Face, same colors]
    exact h

omit [DecidableEq P] [DecidableEq (Label w)] in
private theorem sumPositive (cert : TripleCertificate liked big w)
    (f : P × Finset G → ℝ) (vanish : ∀ i, w i.1 i.2 = 0 → f i = 0) :
    (∑ i : Label w, f i.val) = ∑ i : P × Finset G, f i := by
  classical
  let pos := Finset.univ.filter (fun i : P × Finset G => 0 < w i.1 i.2)
  rw [← Finset.sum_subtype pos (fun i => by simp [pos])]
  apply Finset.sum_subset (Finset.subset_univ _)
  intro i _ outside
  have no : ¬ 0 < w i.1 i.2 := by simpa [pos] using outside
  exact vanish i (le_antisymm (le_of_not_gt no) (cert.nonneg _ _))

omit [DecidableEq (Label w)] in
theorem colorRowsScore (cert : TripleCertificate liked big w) (s : Finset P) :
    score (colorRows cert s) (fun i => w i.val.1 i.val.2) = 2 * (s.card : ℝ) := by
  classical
  unfold score
  let expression (i : P × Finset G) :=
    (((cert.triple i.1 i.2).card - 1 : ℕ) : ℝ) * restrictedWeight w s i
  calc
    _ = ∑ i : Label w, expression i.val := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases selected : i.val.1 ∈ s <;> simp [expression, rows, colorRows, restrictedWeight, selected]
    _ = ∑ i : P × Finset G, expression i := sumPositive cert expression (by
      intro i zero
      simp [expression, restrictedWeight, zero])
    _ = 2 * (s.card : ℝ) := certificateScore cert s

omit [DecidableEq (Label w)] in
theorem colorRowsLoad (cert : TripleCertificate liked big w) (s : Finset P) (g : Symbol G) :
    load (colorRows cert s) (fun i => w i.val.1 i.val.2) g ≤ 1 := by
  classical
  unfold load
  let expr (i : P × Finset G) :=
    if g ∈ cert.triple i.1 i.2 then w i.1 i.2 else 0
  apply le_trans (b := ∑ i : Label w, expr i.val)
  · apply Finset.sum_le_sum
    intro i _
    by_cases selected : i.val.1 ∈ s
    · simp [expr, rows, colorRows, selected]
    · simp only [colorRows, ite_eq_right selected, Finset.notMem_empty, ite_false]
      unfold expr
      split_ifs
      · exact cert.nonneg _ _
      · exact le_rfl
  rw [sumPositive cert expr (by intro i zero; simp [expr, zero]), Fintype.sum_prod_type]
  exact cert.supply g

omit [Fintype (Label w)] in
/-- 将加权配对定理在各颜色子集上的实例，转化成彩色 Hall 的确切假设。 -/
theorem fillingOfPairing (cert : TripleCertificate liked big w)
    (fill : ∀ s : Finset P, s.Nonempty → PairingFills (colorRows cert s) (s.card - 1)) :
    ColorFilling {t | PhysicalLinks.Face (rows cert) t} (fun i : Label w => i.val.1) := by
  intro s nonempty c hc cycle
  have degree : s.card - 1 + 1 = s.card := by
    have pos := Finset.card_pos.mpr nonempty
    omega
  have sets (n : ℕ) :
      {t | PhysicalLinks.Face (colorRows cert s) t ∧ t.card = n} =
      colorFaces {t | PhysicalLinks.Face (rows cert) t} (fun i : Label w => i.val.1) s n := by
    ext t
    simp only [Set.mem_ofPred_eq, colorFaces, faceColorRows]
    tauto
  have hc' : c ∈ supported {t | PhysicalLinks.Face (colorRows cert s) t ∧ t.card = s.card - 1} :=
    (sets _).symm ▸ hc
  obtain ⟨b, hb, bd⟩ := fill s nonempty c hc' cycle
  rw [sets, degree] at hb
  exact ⟨b, hb, bd⟩

end Normalize

/-- 主归纳需要证明的界，使用面的基数表示维度。更一般的纸笔定理允许对子项单独赋权。 -/
def WeightedPairingBound (I L : Type*) [DecidableEq L] [DecidableEq I] [Fintype L] : Prop :=
  ∀ (menu : L → Finset I) (weight : L → ℝ),
    (∀ v, (menu v).card ≤ 3) → (∀ v, 0 ≤ weight v) →
    (∀ g, load menu weight g ≤ 1) → ∀ n : ℕ, 2 * (n : ℝ) < score menu weight →
      PairingFills menu n

/-- 验证统一配对界足以推出原配置 LP 的结论。链填充界是本定理的显式假设。 -/
theorem allocateFromWeightedPairing {liked : P → Finset G} {big : Finset G} {w}
    [DecidableEq (Label (unitMass w))] [Fintype (Label (unitMass w))]
    (h : Feasible liked big 3 w)
    (bound : WeightedPairingBound (Symbol G) (Label (unitMass w))) :
    HasAllocation liked big 2 := by
  apply allocateFromFilling h
  apply fillingOfPairing (normalize h)
  intro s nonempty
  let cert := normalize h
  have size (i : Label (unitMass w)) : (colorRows cert s i).card ≤ 3 := by
    by_cases selected : i.val.1 ∈ s
    · simp [colorRows, rows, selected, cert.size _ _ i.property]
    · simp [colorRows, selected]
  refine bound (colorRows cert s) _ size (fun i => cert.nonneg _ _)
    (colorRowsLoad cert s) (s.card - 1) ?_
  rw [colorRowsScore cert s]
  have hcard : s.card - 1 < s.card := by
    have pos := Finset.card_pos.mpr nonempty
    omega
  exact mul_lt_mul_of_pos_left (by exact_mod_cast hcard) (by norm_num)

end TwoValueSanta

#print axioms TwoValueSanta.colorRowsScore
#print axioms TwoValueSanta.colorRowsLoad
#print axioms TwoValueSanta.fillingOfPairing
#print axioms TwoValueSanta.allocateFromWeightedPairing
#print axioms TwoValueSanta.fillOfPrivatePair
#print axioms TwoValueSanta.pairingFillsRetract
#print axioms TwoValueSanta.fillZeroOfPositiveScore
#print axioms TwoValueSanta.restrictGoods_fill
#print axioms TwoValueSanta.restrictGoods_charge
