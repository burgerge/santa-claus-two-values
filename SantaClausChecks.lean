import ColorAllocation
import PairingScores
import FiniteFaceChains
import AugmentedChainExactness
import PackingOptimum
import FaceChainAttachment
import PairingAttachment
import RegularPairing
import PairingTypes
import TwoLayerCharges
import WeightedPairingTheorem

open TwoValueSanta
open SantaClausChains
open scoped BigOperators

private noncomputable def singleWeight (_ : Unit) (B : Finset Unit) : ℝ :=
  if B = {()} then 1 else 0

private theorem singleFeasible :
    Feasible (fun _ : Unit => {()}) {()} 3 singleWeight := by
  constructor
  · intro p B
    simp only [singleWeight]
    split_ifs <;> norm_num
  · intro p B h
    have eq : B = {()} := by by_contra ne; simp [singleWeight, ne] at h
    subst B
    simp [units]
  · intro p
    simp [singleWeight]
  · intro g
    cases g
    simp [singleWeight, ← Finset.sum_filter]

/-- 从原配置权重出发，以一个实际可行的彩色面检验正规化和还原接口。 -/
example : HasAllocation (fun _ : Unit => {()}) {()} 2 := by
  classical
  let cert := normalize singleFeasible
  have pos : 0 < unitMass singleWeight () {()} := by norm_num [unitMass, singleWeight]
  let i : Label (unitMass singleWeight) := ⟨((), {()}), pos⟩
  have size : (rows cert i).card = 3 := cert.size _ _ pos
  obtain ⟨pair, sub, two⟩ := Finset.exists_subset_card_eq (show 2 ≤ (rows cert i).card by omega)
  apply ofColorfulFace cert {i}
  · refine ⟨fun _ => pair, ?_, ?_⟩
    · intro j
      have same : j.val = i := Finset.mem_singleton.mp j.property
      exact ⟨by simpa only [same] using sub, two⟩
    · intro j k ne
      have same : j.val = k.val :=
        (Finset.mem_singleton.mp j.property).trans (Finset.mem_singleton.mp k.property).symm
      exact (ne (Subtype.ext same)).elim
  · intro p
    cases p
    exact ⟨i, Finset.mem_singleton_self i, rfl⟩

/-- 空面经单点填充，且空面本身的边界为零。 -/
example : boundary (simplex ({0} : Finset ℕ)) = simplex ∅ := by simp

example : boundary (boundary (simplex ({0, 1, 2} : Finset ℕ))) = 0 := boundary_squared _

/-- 两种颜色都可用时，用具体的锥填充接到一般的彩色 Hall 定理。 -/
example : ∃ t : Finset Bool, t.image id = ({false, true} : Finset Bool) := by
  have h : ColorFilling (Set.univ : Set (Finset Bool)) (id : Bool → Bool) := by
    intro s nonempty c inside cycle
    obtain ⟨v, hv⟩ := nonempty
    apply fillCone inside cycle v
    intro t ht fresh
    rcases ht with ⟨_, size, sub⟩
    refine ⟨Set.mem_univ _, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem fresh, size]
      have pos := Finset.card_pos.mpr (show s.Nonempty from ⟨v, hv⟩)
      omega
    · simp only [Finset.image_id] at sub ⊢
      exact Finset.insert_subset_iff.mpr ⟨hv, sub⟩
  obtain ⟨t, _, cover⟩ := colorfulHall (Set.mem_univ _) h {false, true}
  exact ⟨t, cover⟩

/-- 从两单位的有理化计分直接得到真实配对复形在空面处的填充。 -/
example : PairingFills (fun _ : Unit => ({0, 1, 2} : Finset ℕ)) 0 := by
  exact fillZeroOfPositiveScore _ (fun _ => 1) (by norm_num [score])

/-- 无需传入配对界或彩色面，直接由原配置解得到原物品分配。 -/
example : HasAllocation (fun _ : Unit => {()}) {()} 2 :=
  santaClaus_twoThirds singleFeasible
