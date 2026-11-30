import PairingScores
import TwoValueLinks
import TripleContraction

namespace TwoValueSanta

variable {L I : Type*} [Fintype L] [DecidableEq I] [DecidableEq L]

/-- 两层链接的计分承载名单。根继续使用原实物名，被收缩的另外两个别名不用计分。 -/
def twoLayerMenus (p a c d z : I) (anchor : L) (cleared : Finset L)
    (actual : L → Finset I) (i : L) :=
  if i ∈ cleared then ∅
  else if i = anchor then (actual i).image (TwoValueLinks.collapse p c d) \ {p,z}
  else (((actual i).erase a).image (TwoValueLinks.collapse p c d)).erase p \ {p,z}

/-- 从同一张原计分表只扣四件并统一改名。已经固定的标签若只剩一件则自动不收费。 -/
theorem twoLayerCharge (p a c d z : I) (anchor : L) (cleared : Finset L)
    (actual paid : L → Finset I) (weights : L → ℝ)
    (ap : a ≠ p) (ac : a ≠ c) (ad : a ≠ d) (az : a ≠ z)
    (inAnchor : a ∈ actual anchor)
    (contains : ∀ i, paid i ⊆ actual i)
    (outside : ∀ i, i ≠ anchor → i ∉ cleared → p ∉ paid i)
    (clears : ∀ i ∈ cleared, (paid i \ {a,c,d,z}).card ≤ 1)
    (nonneg : ∀ i, 0 ≤ weights i) (cap : ∀ g, load paid weights g ≤ 1) :
    ∃ projected : L → Finset I, (∀ i, projected i ⊆ twoLayerMenus p a c d z anchor cleared actual i) ∧
      (∀ g, load projected weights g ≤ 1) ∧ score paid weights ≤ score projected weights + 4 := by
  let removed : Finset I := {a,c,d,z}
  let move := TwoValueLinks.reroute p a
  have injective : Set.InjOn move {g | g ∉ removed} := by
    intro x hx y hy
    exact TwoValueLinks.reroute_injective p a x y
      (fun eq => hx (eq ▸ Finset.mem_insert_self a _))
      (fun eq => hy (eq ▸ Finset.mem_insert_self a _))
  have fits (i : L) (pair : 2 ≤ ((paid i \ removed).image move).card) :
      ((paid i \ removed).image move) ⊆ twoLayerMenus p a c d z anchor cleared actual i := by
    intro item hi
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨inPaid, notDel⟩ := Finset.mem_sdiff.mp hg
    by_cases already : i ∈ cleared
    · have tooSmall := (Finset.card_image_le (s := paid i \ removed) (f := move)).trans (clears i already)
      omega
    have notA : g ≠ a := fun eq => notDel (eq ▸ Finset.mem_insert_self a _)
    have notC : g ≠ c := fun eq => notDel (eq ▸ (by simp [removed] : c ∈ removed))
    have notD : g ≠ d := fun eq => notDel (eq ▸ (by simp [removed] : d ∈ removed))
    have notZ : g ≠ z := fun eq => notDel (eq ▸ (by simp [removed] : z ∈ removed))
    by_cases isAnchor : i = anchor
    · subst i
      simpa [twoLayerMenus, already, move] using
        TwoValueLinks.anchor_survives (actual anchor) p a c d z g inAnchor
          (contains _ inPaid) ap ac ad az notC notD notZ
    · have notP : g ≠ p := fun eq => outside i isAnchor already (eq ▸ inPaid)
      simpa [twoLayerMenus, already, isAnchor, move] using
        TwoValueLinks.outside_survives (actual i) p a c d z g notP
          (contains _ inPaid) notA notC notD notZ
  obtain ⟨projected, contained, loads, bound⟩ :=
    projectedChargeOfPairs paid weights nonneg cap removed move injective _ fits
  have nCard : removed.card ≤ 4 := by
    dsimp [removed]
    have c1 := Finset.card_insert_le a ({c,d,z} : Finset I)
    have c2 := Finset.card_insert_le c ({d,z} : Finset I)
    have c3 := Finset.card_insert_le d ({z} : Finset I)
    simp only [Finset.card_singleton] at c3
    omega
  refine ⟨projected, contained, loads, bound.trans ?_⟩
  exact add_le_add_right (by exact_mod_cast nCard) _

omit [DecidableEq L] in
/-- 恢复某件物品时，三元名单选一个未受限的根，链接只扣两件。 -/
theorem restoreTripleCharge (fixed : Finset I) (three : fixed.card = 3) (a r : I)
    (root : r ∈ fixed) (deleted : a ∈ fixed.erase r)
    (actual paid : L → Finset I) (weights : L → ℝ)
    (contains : ∀ i, paid i ⊆ actual i)
    (nonneg : ∀ i, 0 ≤ weights i) (cap : ∀ g, load paid weights g ≤ 1) :
    ∃ projected : L → Finset (Option I),
      (∀ i, projected i ⊆ ((actual i).erase a).image (PhysicalLinks.shrink fixed)) ∧
      (∀ g, load projected weights g ≤ 1) ∧ score paid weights ≤ score projected weights + 2 := by
  let cut := fixed.erase r
  let move := PhysicalLinks.shrink fixed
  have survives {x : I} (kept : x ∉ cut) (inFixed : x ∈ fixed) : x = r := by
    by_contra differs
    exact kept (Finset.mem_erase.mpr ⟨differs, inFixed⟩)
  have injective : Set.InjOn move {x | x ∉ cut} := by
    intro x hx y hy eq
    by_cases inX : x ∈ fixed <;> by_cases inY : y ∈ fixed
    · exact (survives hx inX).trans (survives hy inY).symm
    · simp [move, PhysicalLinks.shrink, inX, inY] at eq
    · simp [move, PhysicalLinks.shrink, inX, inY] at eq
    · simpa [move, PhysicalLinks.shrink, inX, inY] using eq
  let projected (i : L) := (paid i \ cut).image move
  obtain ⟨loads, lower⟩ := projectedCharge paid weights nonneg cap cut move injective
  refine ⟨projected, ?_, loads, ?_⟩
  · intro i x hx
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨paidHere, kept⟩ := Finset.mem_sdiff.mp hg
    have notA : g ≠ a := fun eq => kept (eq ▸ deleted)
    exact Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨notA, contains i paidHere⟩)
  · have qty : cut.card = 2 := by rw [Finset.card_erase_of_mem root, three]
    simpa only [qty, Nat.cast_ofNat] using lower

end TwoValueSanta

#print axioms TwoValueSanta.twoLayerCharge
#print axioms TwoValueSanta.restoreTripleCharge
