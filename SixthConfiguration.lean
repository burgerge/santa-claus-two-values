import SantaClausConfiguration

namespace SixthSanta

variable {P G : Type*} [Fintype P] [Fintype G] [DecidableEq G]

/-- 原问题的实数价值，所有正价值大物品记一，小物品记 `ε`。 -/
def value (ε : ℝ) (big bundle : Finset G) : ℝ :=
  (bundle ∩ big).card + ε * (bundle \ big).card

/-- 原始配置 LP，采用原物品、原资格及实数配置权重。 -/
structure Feasible (liked : P → Finset G) (big : Finset G) (ε target : ℝ)
    (w : P → Finset G → ℝ) : Prop where
  nonneg : ∀ p B, 0 ≤ w p B
  allowed : ∀ p B, 0 < w p B → B ⊆ liked p ∧ target ≤ value ε big B
  demand : ∀ p, 1 ≤ ∑ B : Finset G, w p B
  supply : ∀ g, (∑ p, ∑ B : Finset G, if g ∈ B then w p B else 0) ≤ 1

/-- 缩小的配置仍使用真实物品。保留原配置编号，以免合并同名配置时改变负载。 -/
structure Menus (liked : P → Finset G) (big : Finset G)
    (w : P → Finset G → ℝ) where
  items : P → Finset G → Finset G
  legal : ∀ p B, 0 < w p B →
    (∃ g ∈ liked p ∩ big, items p B = {g}) ∨
      (items p B ⊆ liked p \ big ∧ (items p B).card = 6)
  nonneg : ∀ p B, 0 ≤ w p B
  demand : ∀ p, 1 ≤ ∑ B : Finset G, w p B
  supply : ∀ g, (∑ p, ∑ B : Finset G, if g ∈ items p B then w p B else 0) ≤ 1

omit [Fintype P] [Fintype G] in
private theorem trim {liked : P → Finset G} {p : P} {big B : Finset G} {ε : ℝ}
    (positive : 0 < ε) (legal : B ⊆ liked p) (enough : 6 * ε ≤ value ε big B) :
    ∃ S ⊆ B, (∃ g ∈ liked p ∩ big, S = {g}) ∨
      (S ⊆ liked p \ big ∧ S.card = 6) := by
  classical
  by_cases hasBig : (B ∩ big).Nonempty
  · obtain ⟨g, hg⟩ := hasBig
    have mem := Finset.mem_inter.mp hg
    exact ⟨{g}, Finset.singleton_subset_iff.mpr mem.1,
      Or.inl ⟨g, Finset.mem_inter.mpr ⟨legal mem.1, mem.2⟩, rfl⟩⟩
  · have empty : B ∩ big = ∅ := Finset.not_nonempty_iff_eq_empty.mp hasBig
    have h : ε * 6 ≤ ε * (B \ big).card := by
      simpa [value, empty, mul_comm] using enough
    have count : 6 ≤ (B \ big).card := by
      exact_mod_cast (le_of_mul_le_mul_left h positive : (6 : ℝ) ≤ (B \ big).card)
    obtain ⟨S, sub, card⟩ := Finset.exists_subset_card_eq count
    refine ⟨S, sub.trans Finset.sdiff_subset, Or.inr ⟨?_, card⟩⟩
    intro g hg
    have mem := Finset.mem_sdiff.mp (sub hg)
    exact Finset.mem_sdiff.mpr ⟨legal mem.1, mem.2⟩

/-- 六分之一参数的原配置可缩成一个大件或六个小件。 -/
noncomputable def normalize {liked : P → Finset G} {big : Finset G} {ε : ℝ} {w}
    (positive : 0 < ε) (h : Feasible liked big ε (6 * ε) w) : Menus liked big w := by
  classical
  let witness (p : P) (B : Finset G) (hw : 0 < w p B) :=
    trim positive (h.allowed p B hw).1 (h.allowed p B hw).2
  let items (p : P) (B : Finset G) :=
    if hw : 0 < w p B then Classical.choose (witness p B hw) else ∅
  have sub (p : P) (B : Finset G) : items p B ⊆ B := by
    by_cases hw : 0 < w p B
    · simpa [items, hw] using (Classical.choose_spec (witness p B hw)).1
    · simp [items, hw]
  refine ⟨items, ?_, h.nonneg, h.demand, ?_⟩
  · intro p B hw
    simpa [items, hw] using (Classical.choose_spec (witness p B hw)).2
  · intro g
    apply le_trans _ (h.supply g)
    apply Finset.sum_le_sum
    intro p _
    apply Finset.sum_le_sum
    intro B _
    by_cases reaches : g ∈ items p B
    · simp [reaches, sub p B reaches]
    · simp [reaches, apply_ite (LE.le (0 : ℝ)), h.nonneg p B]

/-- 整数解中各人领取不同的原物品，并满足原价值阈值。 -/
def HasAllocation (liked : P → Finset G) (big : Finset G) (ε target : ℝ) : Prop :=
  ∃ give : P → Finset G,
    (∀ p, give p ⊆ liked p ∧ target ≤ value ε big (give p)) ∧
    ∀ p q, p ≠ q → Disjoint (give p) (give q)

omit [Fintype P] [Fintype G] in
theorem restore {liked : P → Finset G} {big : Finset G} {ε : ℝ}
    (bigEnough : 3 * ε ≤ 1) (give : P → Finset G)
    (items : ∀ p, (∃ g ∈ liked p ∩ big, give p = {g}) ∨
      (give p ⊆ liked p \ big ∧ (give p).card = 3))
    (disjoint : ∀ p q, p ≠ q → Disjoint (give p) (give q)) :
    HasAllocation liked big ε (3 * ε) := by
  refine ⟨give, ?_, disjoint⟩
  intro p
  rcases items p with ⟨g, hg, equals⟩ | ⟨small, count⟩
  · have mem := Finset.mem_inter.mp hg
    have inter : ({g} : Finset G) ∩ big = {g} :=
      Finset.inter_eq_left.mpr (Finset.singleton_subset_iff.mpr mem.2)
    have empty : ({g} : Finset G) \ big = ∅ :=
      Finset.sdiff_eq_empty_iff_subset.mpr (Finset.singleton_subset_iff.mpr mem.2)
    rw [equals]
    refine ⟨Finset.singleton_subset_iff.mpr mem.1, ?_⟩
    simpa [value, inter, empty] using bigEnough
  · have sep : Disjoint (give p) big :=
      Finset.disjoint_left.mpr fun _ hg => (Finset.mem_sdiff.mp (small hg)).2
    refine ⟨small.trans Finset.sdiff_subset, ?_⟩
    rw [value, Finset.disjoint_iff_inter_eq_empty.mp sep,
      Finset.sdiff_eq_self_iff_disjoint.mpr sep, count]
    simp [mul_comm]

end SixthSanta
