import SixthThin
import RealColorfulHall
import SixthHighTarget

namespace SixthSanta

open RealFaceChains

section

variable {P G : Type*} [Fintype P] [Fintype G] [DecidableEq G] [LinearOrder P]

def LargeLabel (big : Finset G) (v : Vertex P G) : Prop :=
  ∃ g ∈ big, bundle v = {g}

def ThinLabel (big : Finset G) (v : Vertex P G) : Prop :=
  (bundle v).card = 3 ∧ Disjoint (bundle v) big

def allowed (liked : P → Finset G) (big : Finset G) (U : Finset P)
    (v : Vertex P G) : Prop :=
  person v ∈ U ∧ bundle v ⊆ liked (person v) ∧ (LargeLabel big v ∨ ThinLabel big v)

def conflict (big : Finset G) (a b : Vertex P G) : Prop :=
  person a ≠ person b ∧ (bundle a ∩ bundle b).Nonempty ∧
    (LargeLabel big a ∨ ThinLabel big a) ∧ (LargeLabel big b ∨ ThinLabel big b)

private noncomputable def full (liked : P → Finset G) (big : Finset G) (U : Finset P) :
    ConflictState (Vertex P G) := by
  classical
  refine ⟨Finset.univ.filter (allowed liked big U),
    Finset.univ.filter (fun pair => conflict big pair.1 pair.2), ?_, ?_⟩
  · intro a b h
    have c := (Finset.mem_filter.mp h).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      ⟨c.1.symm, by simpa only [Finset.inter_comm] using c.2.1, c.2.2.2, c.2.2.1⟩⟩
  · intro a h
    exact (Finset.mem_filter.mp h).2.1 rfl

omit [LinearOrder P] in
private theorem full_mem (liked : P → Finset G) (big : Finset G) (U : Finset P)
    (v : Vertex P G) : v ∈ (full liked big U).active ↔ allowed liked big U v := by
  classical
  simp [full]

omit [LinearOrder P] in
private theorem full_adj (liked : P → Finset G) (big : Finset G) (U : Finset P)
    (a b : Vertex P G) : (full liked big U).adj a b ↔ conflict big a b := by
  classical
  simp [full, ConflictState.adj]

omit [Fintype P] [Fintype G] [LinearOrder P] in
private theorem legalThinAllowed {liked : P → Finset G} {big : Finset G} {U : Finset P}
    {v : Vertex P G} (h : LegalThin liked big U v) : allowed liked big U v :=
  ⟨h.1, h.2.2.trans Finset.sdiff_subset, Or.inr ⟨h.2.1,
    Finset.disjoint_left.mpr fun _ x hx => (Finset.mem_sdiff.mp (h.2.2 x)).2 hx⟩⟩

private noncomputable def bucket (big : Finset G) (v : Vertex P G) : Option G := by
  classical
  exact if h : ∃ g, g ∈ bundle v ∩ big then some (Classical.choose h) else none

omit [Fintype P] [LinearOrder P] in
private theorem bucket_large (big : Finset G) (v : Vertex P G) {g : G}
    (hg : g ∈ big) (single : bundle v = {g}) : bucket big v = some g := by
  classical
  have inside : ∃ x, x ∈ bundle v ∩ big := ⟨g, Finset.mem_inter.mpr ⟨by simp [single], hg⟩⟩
  rw [bucket, dite_eq_left inside]
  have member : Classical.choose inside ∈ bundle v :=
    (Finset.mem_inter.mp (Classical.choose_spec inside)).1
  have incl : bundle v ⊆ ({g} : Finset G) := le_of_eq single
  exact congrArg some (Finset.mem_singleton.mp (incl member))

omit [Fintype P] [LinearOrder P] in
private theorem bucket_thin (big : Finset G) (v : Vertex P G) (thin : ThinLabel big v) :
    bucket big v = none := by
  classical
  have empty : ¬∃ g, g ∈ bundle v ∩ big := by
    intro bad
    obtain ⟨g, hg⟩ := bad
    exact Finset.disjoint_left.mp thin.2 (Finset.mem_inter.mp hg).1 (Finset.mem_inter.mp hg).2
  rw [bucket, dite_eq_right empty]

omit [Fintype P] [LinearOrder P] in
private theorem bucket_edge {big : Finset G} {a b : Vertex P G} (e : conflict big a b)
    (notNone : bucket big a ≠ none) : bucket big a = bucket big b := by
  rcases e.2.2.1 with ⟨g, hg, eq⟩ | thin
  · rw [bucket_large big a hg eq]
    obtain ⟨common, h⟩ := e.2.1
    have same : common = g := by simpa [eq] using (Finset.mem_inter.mp h).1
    have gb : g ∈ bundle b := same ▸ (Finset.mem_inter.mp h).2
    rcases e.2.2.2 with ⟨g', hg', eq'⟩ | thin'
    · have same' : g = g' := by simpa [eq'] using gb
      rw [bucket_large big b hg' eq', same']
    · exact (Finset.disjoint_left.mp thin'.2 gb hg).elim
  · exact (notNone (bucket_thin big a thin)).elim

omit [LinearOrder P] in
private theorem physical (liked : P → Finset G) (big : Finset G) (U : Finset P) :
    PhysicalEdges (full liked big U) := by
  intro a b e
  have c := (full_adj liked big U a b).mp e
  refine ⟨c.1, c.2.1, ?_, ?_⟩
  · rcases c.2.2.1 with ⟨_, _, equal⟩ | small
    · simp [equal]
    · simp [small.1]
  · rcases c.2.2.2 with ⟨_, _, equal⟩ | small
    · simp [equal]
    · simp [small.1]

omit [LinearOrder P] in
private theorem big_count (liked : P → Finset G) (big : Finset G) (U : Finset P) :
    (availableBig liked big U).card ≤ ((full liked big U).visibleBuckets (bucket big)).card := by
  classical
  have included : (availableBig liked big U).image some ⊆ (full liked big U).visibleBuckets (bucket big) := by
    intro opt ho
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp ho
    obtain ⟨gBig, p, hp, eligible⟩ := Finset.mem_filter.mp hg
    let v := vertex p {g}
    have hkey : bucket big v = some g := bucket_large big v gBig rfl
    apply (ConflictState.mem_visibleBuckets _ _ _).mpr
    refine ⟨v, ?_, by simp [hkey], hkey⟩
    apply (full_mem liked big U v).mpr
    exact ⟨hp, Finset.singleton_subset_iff.mpr eligible, Or.inl ⟨g, gBig, rfl⟩⟩
  simpa only [Finset.card_image_of_injective _ (Option.some_injective G)] using Finset.card_le_card included

private theorem fullFills {liked : P → Finset G} {big : Finset G} {w}
    (m : Menus liked big w) (U : Finset P) (ne : U.Nonempty) :
    (full liked big U).Fills (U.card - 1) := by
  classical
  by_contra failure
  obtain ⟨T, k, failT, edgeSub, activeSub, onlyThin, keep, bound⟩ :=
    (full liked big U).clearBuckets (bucket big) (U.card - 1)
      (fun u v e h => bucket_edge ((full_adj liked big U u v).mp e) h) failure
  have count : (availableBig liked big U).card + k < U.card := by
    have other := big_count liked big U
    have pos := Finset.card_pos.mpr ne
    omega
  have countR : ((availableBig liked big U).card : ℝ) + k < U.card := by exact_mod_cast count
  have allowedT (v) (hv : v ∈ T.active) : LegalThin liked big U v := by
    have h := (full_mem liked big U v).mp (activeSub hv)
    rcases h.2.2 with ⟨g, hg, eq⟩ | good
    · have equal : bucket big v = some g := bucket_large big v hg eq
      rw [onlyThin v hv] at equal
      cases equal
    · exact ⟨h.1, good.1, fun g hg =>
        Finset.mem_sdiff.mpr ⟨h.2.1 hg, fun bad => Finset.disjoint_left.mp good.2 hg bad⟩⟩
  have survives : Survives liked big U T ∅ := by
    intro v valid _
    have good := legalThinAllowed valid
    have key : bucket big v = none := bucket_thin big v
      ⟨valid.2.1, Finset.disjoint_left.mpr fun _ x hx => (Finset.mem_sdiff.mp (valid.2.2 x)).2 hx⟩
    exact keep v ((full_mem liked big U v).mpr good) key
  exact failT (thinFills m U k T ∅ (fun {_ _} h => physical liked big U (edgeSub h))
    allowedT survives (by simp; linarith))

omit [Fintype P] in
private theorem mono_person : Monotone (@person P G) := by
  intro a b le
  exact (Prod.Lex.le_iff.mp le).elim (fun h => h.le) (fun h => h.1.le)

private theorem faces_agree (liked : P → Finset G) (big : Finset G) (U : Finset P) (n : ℕ) :
    colorFaces {s | independent (↑(full liked big Finset.univ).active : Set _) (full liked big Finset.univ).adj s}
      person U n =
      degreeFaces (↑(full liked big U).active : Set _) (full liked big U).adj n := by
  ext s
  constructor
  · rintro ⟨ctx, size, colors⟩
    refine ⟨size, ?_, ?_⟩
    · intro v hv
      have h := (full_mem liked big Finset.univ v).mp (ctx.1 v hv)
      exact (full_mem liked big U v).mpr ⟨colors (Finset.mem_image_of_mem _ hv), h.2⟩
    · intro a ha b hb e
      exact ctx.2 a ha b hb ((full_adj liked big Finset.univ a b).mpr ((full_adj liked big U a b).mp e))
  · rintro ⟨size, people, independent'⟩
    refine ⟨⟨?_, ?_⟩, size, ?_⟩
    · intro v hv
      have h := (full_mem liked big U v).mp (people v hv)
      exact (full_mem liked big Finset.univ v).mpr ⟨Finset.mem_univ _, h.2⟩
    · intro a ha b hb e
      exact independent' a ha b hb ((full_adj liked big U a b).mpr ((full_adj liked big Finset.univ a b).mp e))
    · intro p hp
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hp
      exact ((full_mem liked big U v).mp (people v hv)).1

private theorem allocationOrdered {liked : P → Finset G} {big : Finset G} {w}
    (m : Menus liked big w) :
    ∃ give : P → Finset G,
      (∀ p, (∃ g ∈ liked p ∩ big, give p = {g}) ∨
        (give p ⊆ liked p \ big ∧ (give p).card = 3)) ∧
      ∀ p q, p ≠ q → Disjoint (give p) (give q) := by
  classical
  let K := {s | independent (↑(full liked big Finset.univ).active : Set _) (full liked big Finset.univ).adj s}
  have empty : ∅ ∈ K := ⟨by simp, by simp⟩
  have fill : ColorFilling K (@person P G) := by
    intro U hU c hc cycle
    have h := fullFills m U hU
    have degrees : U.card - 1 + 1 = U.card := Nat.sub_add_cancel (Finset.card_pos.mpr hU)
    rw [faces_agree] at hc
    obtain ⟨filler, supp, eq⟩ := h c hc cycle
    refine ⟨filler, ?_, eq⟩
    unfold K
    rw [faces_agree]
    simpa only [degrees] using supp
  obtain ⟨face, independent', all⟩ := colorfulHall empty mono_person fill Finset.univ
  have nodes (p : P) : ∃ v ∈ face, person v = p :=
    Finset.mem_image.mp (all.symm ▸ Finset.mem_univ p)
  choose f hf fc using nodes
  have open' (p) : allowed liked big Finset.univ (f p) :=
    (full_mem liked big Finset.univ _).mp (independent'.1 _ (hf p))
  refine ⟨fun p => bundle (f p), ?_, ?_⟩
  · intro p
    have eligible := (open' p).2.1
    rw [fc] at eligible
    rcases (open' p).2.2 with ⟨g, hg, eq⟩ | small
    · left
      exact ⟨g, Finset.mem_inter.mpr ⟨eligible (eq.symm ▸ Finset.mem_singleton_self _), hg⟩, eq⟩
    · right
      exact ⟨fun _ x => Finset.mem_sdiff.mpr ⟨eligible x,
        fun shared => Finset.disjoint_left.mp small.2 x shared⟩, small.1⟩
  · intro p q different
    apply Finset.disjoint_left.mpr
    intro g hp hq
    apply independent'.2 _ (hf p) _ (hf q)
    apply (full_adj liked big Finset.univ _ _).mpr
    exact ⟨by simpa only [fc] using different,
      ⟨g, Finset.mem_inter.mpr ⟨hp, hq⟩⟩, (open' p).2.2, (open' q).2.2⟩

end

/-- 原配置 LP 可行时，每人获得一个大件或三个小件。 -/
theorem allocationFromMenus {P G : Type*} [Fintype P] [Fintype G] [DecidableEq G]
    {liked : P → Finset G} {big : Finset G} {w} (m : Menus liked big w) :
    ∃ give : P → Finset G,
      (∀ p, (∃ g ∈ liked p ∩ big, give p = {g}) ∨
        (give p ⊆ liked p \ big ∧ (give p).card = 3)) ∧
      ∀ p q, p ≠ q → Disjoint (give p) (give q) := by
  classical
  let _ : LinearOrder P := LinearOrder.lift' (Fintype.equivFin P) (Fintype.equivFin P).injective
  exact allocationOrdered m

theorem santaClaus_half_atMostTwo {P G : Type*} [Fintype P] [Fintype G] [DecidableEq G]
    {liked : P → Finset G} {big : Finset G} {ε : ℝ} {w} (pos : 0 < ε) (range : 6 * ε ≤ 2)
    (h : Feasible liked big ε (6 * ε) w) : HasAllocation liked big ε (3 * ε) := by
  obtain ⟨give, eligible, separate⟩ := allocationFromMenus (normalize pos h)
  exact restore (by linarith) give eligible separate

/-- 在任意有限原实例中，若配置目标正好是六倍小件价值，则所有人能获得目标的一半。 -/
theorem santaClaus_half {P G : Type*} [Fintype P] [Fintype G] [DecidableEq G]
    {liked : P → Finset G} {big : Finset G} {ε T : ℝ} {w}
    (pos : 0 < ε) (small : ε ≤ 1) (ratio : T = 6 * ε)
    (h : Feasible liked big ε T w) : HasAllocation liked big ε (T / 2) := by
  subst T
  rw [show 6 * ε / 2 = 3 * ε by ring]
  by_cases sides : 6 * ε ≤ 2
  · exact santaClaus_half_atMostTwo pos sides h
  · exact santaClaus_half_aboveTwo small (lt_of_not_ge sides) h

end SixthSanta
