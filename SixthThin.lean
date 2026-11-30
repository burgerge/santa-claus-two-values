import SixthCharge
import SixthFourItems
import RealConflictState
import RealWeightedFilling
import Mathlib.Data.Prod.Lex

namespace SixthSanta

open RealFaceChains

structure BundleKey (G : Type*) where
  items : Finset G

private def keys (G : Type*) : Finset G ≃ BundleKey G where
  toFun := BundleKey.mk
  invFun := BundleKey.items
  left_inv := fun _ => rfl
  right_inv := fun ⟨_⟩ => rfl

instance {G : Type*} [Fintype G] [DecidableEq G] : Fintype (BundleKey G) :=
  Fintype.ofEquiv _ (keys G)

noncomputable instance {G : Type*} [Fintype G] [DecidableEq G] : LinearOrder (BundleKey G) :=
  LinearOrder.lift' (Fintype.equivFin (BundleKey G)) (Fintype.equivFin (BundleKey G)).injective

abbrev Vertex (P G : Type*) := P ×ₗ BundleKey G

def person {P G : Type*} (v : Vertex P G) : P := (ofLex v).1

def bundle {P G : Type*} (v : Vertex P G) : Finset G := (ofLex v).2.items

def vertices (P G : Type*) : P × Finset G ≃ Vertex P G :=
  ((Equiv.refl P).prodCongr (keys G)).trans toLex

abbrev vertex {P G : Type*} (p : P) (A : Finset G) : Vertex P G := vertices P G (p, A)

variable {P G : Type*} [Fintype P] [Fintype G] [DecidableEq G] [LinearOrder P]

def LegalThin (liked : P → Finset G) (big : Finset G) (U : Finset P)
    (v : Vertex P G) : Prop :=
  person v ∈ U ∧ (bundle v).card = 3 ∧ bundle v ⊆ liked (person v) \ big

def PhysicalEdges (S : ConflictState (Vertex P G)) : Prop :=
  ∀ ⦃a b⦄, S.adj a b → person a ≠ person b ∧ (bundle a ∩ bundle b).Nonempty ∧
    (bundle a).card ≤ 3 ∧ (bundle b).card ≤ 3

def Survives (liked : P → Finset G) (big : Finset G) (U : Finset P)
    (S : ConflictState (Vertex P G)) (W : Finset G) : Prop :=
  ∀ v, LegalThin liked big U v → Disjoint (bundle v) W → v ∈ S.active

omit [Fintype P] in
private theorem remains {S : ConflictState (Vertex P G)} (h : PhysicalEdges S)
    {a b v : Vertex P G} (hv : v ∈ S.active) (ha : (bundle a).Nonempty)
    (hb : (bundle b).Nonempty) {W : Finset G}
    (aSub : bundle a ⊆ W) (bSub : bundle b ⊆ W) (fresh : Disjoint (bundle v) W) :
    v ∈ (S.explode a b).active := by
  refine (S.mem_explode _ _ _).mpr ⟨hv, ?_, ?_, ?_, ?_⟩
  · intro eq
    subst v
    obtain ⟨x, hx⟩ := ha
    exact Finset.disjoint_left.mp fresh hx (aSub hx)
  · intro eq
    subst v
    obtain ⟨x, hx⟩ := hb
    exact Finset.disjoint_left.mp fresh hx (bSub hx)
  · intro born
    obtain ⟨x, hx⟩ := (h born).2.1
    exact Finset.disjoint_left.mp fresh (Finset.mem_inter.mp hx).2
      (aSub (Finset.mem_inter.mp hx).1)
  · intro born
    obtain ⟨x, hx⟩ := (h born).2.1
    exact Finset.disjoint_left.mp fresh (Finset.mem_inter.mp hx).2
      (bSub (Finset.mem_inter.mp hx).1)

omit [Fintype G] in
private theorem charge_one {W X : Finset G} {n : ℕ} (positive : 0 < n) (cheap : X.card ≤ 4) :
    ((W ∪ X).card : ℝ) + 4 * ((n - 1 : ℕ) : ℝ) ≤ W.card + 4 * n := by
  have cover : (W ∪ X).card ≤ W.card + 4 :=
    (Finset.card_union_le W X).trans (Nat.add_le_add_left cheap _)
  have coverR : ((W ∪ X).card : ℝ) ≤ W.card + 4 := by exact_mod_cast cover
  rw [Nat.cast_sub (by omega)]
  push_cast
  linarith

omit [Fintype G] in
private theorem charge_two {W X : Finset G} {n : ℕ} (positive : 2 ≤ n) (cheap : X.card ≤ 8) :
    ((W ∪ X).card : ℝ) + 4 * ((n - 1 - 1 : ℕ) : ℝ) ≤ W.card + 4 * n := by
  have cover : (W ∪ X).card ≤ W.card + 8 :=
    (Finset.card_union_le W X).trans (Nat.add_le_add_left cheap _)
  have coverR : ((W ∪ X).card : ℝ) ≤ W.card + 8 := by exact_mod_cast cover
  rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
  push_cast
  linarith

/-- 当每份六件配置至多剩三件时，剩余质量直接排除填充失败。 -/
private theorem terminalFills {liked : P → Finset G} {big : Finset G} {w}
    (m : Menus liked big w) (U : Finset P) (S : ConflictState (Vertex P G))
    (W : Finset G) (n : ℕ) (physical : PhysicalEdges S) (alive : Survives liked big U S W)
    (budget : 4 * (availableBig liked big U).card + W.card + 4 * n < 4 * (U.card : ℝ))
    (stop : ∀ p ∈ U, ∀ B, 0 < w p B → Disjoint (m.items p B) big →
      (m.items p B \ W).card ≤ 3) : S.Fills n := by
  classical
  let weight (v : Vertex P G) := remainingWeight m U W (person v) (bundle v)
  let items (v : Vertex P G) := if (bundle v).card ≤ 3 then bundle v else ∅
  have weightPos (v : Vertex P G) (pos : 0 < weight v) :
      LegalThin liked big U v ∧ Disjoint (bundle v) W := by
    obtain ⟨hp, card, subset, disj⟩ := remainingWeight_legal m U W pos
    exact ⟨⟨hp, card, subset⟩, disj⟩
  have nonneg (v : Vertex P G) : 0 ≤ weight v := remainingWeight_nonneg _ _ _ _ _
  have total : (∑ v, weight v) = remainingMass m U W := by
    rw [← Fintype.sum_equiv (vertices P G)
      (fun t => remainingWeight m U W t.1 t.2) weight (fun _ => rfl),
      Fintype.sum_prod_type, remainingWeight_total]
  have load (g : G) : (∑ v, if g ∈ items v then weight v else 0) ≤ 1 := by
    have comp : (∑ v, if g ∈ items v then weight v else 0) ≤
        ∑ v, if g ∈ bundle v then weight v else 0 := by
      apply Finset.sum_le_sum
      intro v _
      by_cases h : (bundle v).card ≤ 3
      · simp [items, h]
      · simp [items, h, apply_ite (LE.le (0 : ℝ)), nonneg]
    apply comp.trans
    rw [← Fintype.sum_equiv (vertices P G)
      (fun t => if g ∈ t.2 then remainingWeight m U W t.1 t.2 else 0)
      (fun v => if g ∈ bundle v then weight v else 0) (fun _ => rfl),
      Fintype.sum_prod_type]
    exact remainingWeight_capacity _ _ _ _
  have outsideZero (v : Vertex P G) (outside : v ∉ (↑S.active : Set _)) : weight v = 0 := by
    apply le_antisymm _ (nonneg v)
    exact le_of_not_gt fun pos => outside (alive v (weightPos v pos).1 (weightPos v pos).2)
  have enough : (4 : ℝ) * n < ∑ v, weight v := by
    rw [total]
    have lower := terminalCharge m U W stop
    linarith
  cases n with
  | zero =>
    apply fillsZeroFromPositiveMass _ _ S.loopless weight _ _
    · simpa using enough
    · intro v pos
      exact alive v (weightPos v pos).1 (weightPos v pos).2
  | succ k =>
    apply fillsFromPackingOn (↑S.active : Set _) items weight k 3 S.adj
      (fun {_ _} h => S.sym h) S.loopless ?_ ?_ nonneg outsideZero load ?_
    · intro u v edge
      obtain ⟨_, shared, sizeU, sizeV⟩ := physical edge
      simpa [items, sizeU, sizeV] using shared
    · intro v
      by_cases h : (bundle v).card ≤ 3 <;> simp [items, h]
    · push_cast at enough
      have nonnegative : 0 ≤ (k : ℝ) := by positivity
      norm_num
      linarith

/-- 从四件局部爆破反复降低失败次数，直到用剩余配置质量导出矛盾。 -/
theorem thinFills {liked : P → Finset G} {big : Finset G} {w}
    (m : Menus liked big w) (U : Finset P) (n : ℕ) (S : ConflictState (Vertex P G))
    (W : Finset G) (physical : PhysicalEdges S)
    (legal : ∀ v ∈ S.active, LegalThin liked big U v)
    (alive : Survives liked big U S W)
    (budget : 4 * (availableBig liked big U).card + W.card + 4 * n < 4 * (U.card : ℝ)) :
    S.Fills n := by
  classical
  induction n using Nat.strong_induction_on generalizing S W with
  | h n ih =>
    by_contra fail
    by_cases stop : ∀ p ∈ U, ∀ B, 0 < w p B → Disjoint (m.items p B) big →
        (m.items p B \ W).card ≤ 3
    · exact fail (terminalFills m U S W n physical alive budget stop)
    push Not at stop
    obtain ⟨p, hp, B, pos, _, many⟩ := stop
    have small : m.items p B ⊆ liked p \ big := by
      rcases m.legal p B pos with ⟨g, _, singleton⟩ | ⟨sub, _⟩
      · have below := Finset.card_le_card (Finset.sdiff_subset (s := m.items p B) (t := W))
        rw [singleton, Finset.card_singleton] at below
        rw [singleton] at many
        omega
      · exact sub
    obtain ⟨D, dSub, four⟩ := Finset.exists_subset_card_eq (show 4 ≤ (m.items p B \ W).card by omega)
    obtain ⟨Q, sameActive, edgeSub, failQ, ready⟩ := S.trim n (fun _ _ => True) fail
    have physQ : PhysicalEdges Q := fun {_ _} h => physical (edgeSub h)
    have legalQ (v) (hv : v ∈ Q.active) := legal v (sameActive ▸ hv)
    have aliveQ : Survives liked big U Q W := fun v ok fresh => sameActive.symm ▸ alive v ok fresh
    let adj (a b : P × Finset G) := Q.adj (vertices P G a) (vertices P G b) ∧
      vertices P G a ∈ Q.active ∧ vertices P G b ∈ Q.active
    have Dlive (A : Finset G) (sub : A ⊆ D) (three : A.card = 3) :
        vertex p A ∈ Q.active := by
      apply aliveQ (vertex p A)
      · exact ⟨hp, three, sub.trans (dSub.trans (Finset.sdiff_subset.trans small))⟩
      · exact Finset.disjoint_left.mpr fun _ hx hw =>
          (Finset.mem_sdiff.mp (dSub (sub hx))).2 hw
    have clash : ThinConflict adj := fun {_ _} edge' => ⟨(physQ edge'.1).1, (physQ edge'.1).2.1⟩
    have neigh (A : Finset G) (sub : A ⊆ D) (three : A.card = 3) :
        ∃ b : P × Finset G, b.2.card = 3 ∧ adj (p, A) b := by
      obtain ⟨b, hb, edge⟩ := Q.hasNeighbor failQ (Dlive A sub three)
      refine ⟨(vertices P G).symm b, (legalQ b hb).2.1, ?_⟩
      simp only [adj, Equiv.apply_symm_apply]
      exact ⟨edge, Dlive A sub three, hb⟩
    rcases fourItems clash p four neigh with
      ⟨A, asub, b, three, bThree, edge, cheap⟩ |
      ⟨A, asub, b, three, bThree, edge, A', sub', three', distinct, missing⟩
    · let a := vertex p A
      let bv := vertices P G b
      have ha : a ∈ Q.active := Dlive _ asub three
      have hb : bv ∈ Q.active := edge.2.2
      have ab : Q.adj a bv := edge.1
      have exploded := Q.explode_failure failQ ha hb ab (ready a ha bv hb ab trivial)
      let X := A ∪ b.2
      have keep : Survives liked big U (Q.explode a bv) (W ∪ X) := by
        intro v ok fresh
        exact remains physQ
          (aliveQ v ok (fresh.mono_right Finset.subset_union_left))
          (Finset.card_pos.mp (by change 0 < A.card; omega))
          (Finset.card_pos.mp (by change 0 < b.2.card; omega))
          Finset.subset_union_left Finset.subset_union_right
          (fresh.mono_right Finset.subset_union_right)
      have after : 4 * (availableBig liked big U).card + ((W ∪ X).card : ℝ) +
          4 * ((n - 1 : ℕ) : ℝ) < 4 * (U.card : ℝ) := by
        have bound := charge_one (W := W) (X := X) exploded.1 cheap
        linarith
      exact exploded.2 (ih (n - 1) (by omega) _ _ physQ
        (fun v hv => legalQ v ((Q.mem_explode _ _ _).mp hv).1) keep after)
    · let a := vertex p A
      let bv := vertices P G b
      let av := vertex p A'
      have ha : a ∈ Q.active := Dlive _ asub three
      have hb : bv ∈ Q.active := by exact edge.2.2
      have ab : Q.adj a bv := edge.1
      have exploded := Q.explode_failure failQ ha hb ab (ready a ha bv hb ab trivial)
      have avLive : av ∈ (Q.explode a bv).active := by
        refine (Q.mem_explode _ _ _).mpr ⟨Dlive _ sub' three', ?_, ?_, ?_, ?_⟩
        · exact fun equal => distinct (congrArg bundle equal)
        · intro equal
          have pEq : person av = person bv := congrArg person equal
          exact (physQ ab).1 pEq
        · exact fun edge' => (physQ edge').1 rfl
        · exact fun edge' => missing ⟨Q.sym edge', Dlive _ sub' three', hb⟩
      obtain ⟨R, sameR, subR, failR, readyR⟩ :=
        (Q.explode a bv).trim (n - 1) (fun _ _ => True) exploded.2
      have avR : av ∈ R.active := sameR.symm ▸ avLive
      obtain ⟨z, hz, az⟩ := R.hasNeighbor failR avR
      have physR : PhysicalEdges R := fun {_ _} h => physQ (subR h)
      have qLive (v) (hv : v ∈ R.active) : v ∈ Q.active :=
        ((Q.mem_explode _ _ _).mp (sameR ▸ hv)).1
      have zThree := (legalQ z (qLive z hz)).2.1
      have second := R.explode_failure failR avR hz az (readyR av avR z hz az trivial)
      let X := (D ∪ b.2) ∪ bundle z
      have meet {S T : Finset G} (h : (S ∩ T).Nonempty) (sub : S ⊆ D) :
          (T ∩ D).Nonempty := by
        obtain ⟨x, hx⟩ := h
        exact ⟨x, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx).2, sub (Finset.mem_inter.mp hx).1⟩⟩
      have cheap : X.card ≤ 8 := twoExplosionCover four bThree zThree
        (meet (physQ ab).2.1 asub) (meet (physR az).2.1 sub')
      have af : (bundle a).Nonempty := Finset.card_pos.mp (by change 0 < A.card; omega)
      have bf : (bundle bv).Nonempty := Finset.card_pos.mp (by change 0 < b.2.card; omega)
      have avf : (bundle av).Nonempty := Finset.card_pos.mp (by change 0 < A'.card; omega)
      have zf : (bundle z).Nonempty := Finset.card_pos.mp (by omega)
      have inclD : D ⊆ X := Finset.subset_union_left.trans Finset.subset_union_left
      have inclB : b.2 ⊆ X := Finset.subset_union_right.trans Finset.subset_union_left
      have keep : Survives liked big U (R.explode av z) (W ∪ X) := by
        intro v ok fresh
        have xFresh := fresh.mono_right Finset.subset_union_right
        have qmem := aliveQ v ok (fresh.mono_right Finset.subset_union_left)
        have memNext := remains physQ qmem af bf (asub.trans inclD) inclB xFresh
        exact remains physR (sameR.symm ▸ memNext) avf zf
          (sub'.trans inclD) Finset.subset_union_right xFresh
      have after : 4 * (availableBig liked big U).card + ((W ∪ X).card : ℝ) +
          4 * ((n - 1 - 1 : ℕ) : ℝ) < 4 * (U.card : ℝ) := by
        have bound := charge_two (W := W) (X := X) (by omega : 2 ≤ n) cheap
        linarith
      exact second.2 (ih (n - 1 - 1) (by omega) _ _ physR
        (fun v hv => legalQ v (qLive v ((R.mem_explode _ _ _).mp hv).1)) keep after)

end SixthSanta
