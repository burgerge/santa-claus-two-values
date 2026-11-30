import PairingComplex
import SantaClausConfiguration
import ColorfulChainHall

namespace TwoValueSanta

variable {P G : Type*} [Fintype P] [Fintype G] [DecidableEq G]

/-- 将人的颜色附在每一项实际有正权的配置上。 -/
abbrev Label (w : P → Finset G → ℝ) := {x : P × Finset G // 0 < w x.1 x.2}

def rows {liked : P → Finset G} {big : Finset G} {w}
    (cert : TripleCertificate liked big w) (x : Label w) : Finset (Symbol G) :=
  cert.triple x.val.1 x.val.2

/-- 彩色面选出每人一个原分数配置，再逐件把所得符号还原成真实物品。 -/
theorem ofColorfulFace {liked : P → Finset G} {big : Finset G} {w}
    (cert : TripleCertificate liked big w) (s : Finset (Label w))
    (feasible : PhysicalLinks.Face (rows cert) s)
    (complete : ∀ p : P, ∃ i ∈ s, i.val.1 = p) : HasAllocation liked big 2 := by
  classical
  choose pick inside color using complete
  let selected (p : P) : s := ⟨pick p, inside p⟩
  have inj : Function.Injective selected := by
    intro p q same
    have e := congrArg (fun i : s => i.val.val.1) same
    exact (color p).symm.trans (e.trans (color q))
  apply realize cert
  let config (p : P) : Finset G := (pick p).val.2
  have positive (p : P) : 0 < w p (config p) := by
    have witness := (pick p).property
    change 0 < w (pick p).val.1 (config p) at witness
    rwa [color p] at witness
  refine ⟨config, positive, ?_⟩
  have served := PhysicalLinks.restrictLabels selected inj (fun i : s => rows cert i) feasible
  have eq : (fun p => rows cert (selected p)) = fun p => cert.triple p (config p) := by
    funext p
    change cert.triple (pick p).val.1 (config p) = _
    rw [color p]
  exact eq ▸ served

/-- 组合研究目标在原配置变量上的接线。输入的面与颜色均来自该份正规化证书。 -/
theorem allocateFromNormalizedFace {liked : P → Finset G} {big : Finset G} {w}
    (h : Feasible liked big 3 w)
    (round : ∃ s : Finset (Label (unitMass w)),
      PhysicalLinks.Face (rows (normalize h)) s ∧ ∀ p : P, ∃ i ∈ s, i.val.1 = p) :
    HasAllocation liked big 2 := by
  obtain ⟨s, feasible, complete⟩ := round
  exact ofColorfulFace (normalize h) s feasible complete

open SantaClausChains

/-- 主定理的最后一步。把配对复形的链填充送入彩色 Hall 并回到原物品。 -/
theorem allocateFromFilling {liked : P → Finset G} {big : Finset G} {w}
    [DecidableEq P] [DecidableEq (Label (unitMass w))]
    (h : Feasible liked big 3 w)
    (fill : ColorFilling {s | PhysicalLinks.Face (rows (normalize h)) s}
      (fun i : Label (unitMass w) => i.val.1)) :
    HasAllocation liked big 2 := by
  let cert := normalize h
  obtain ⟨s, feasible, colors⟩ :=
    colorfulHall (PhysicalLinks.faceEmpty (rows cert)) fill (Finset.univ : Finset P)
  apply ofColorfulFace cert s feasible
  intro p
  have hp : p ∈ s.image (fun i => i.val.1) := by rw [colors]; exact Finset.mem_univ p
  exact Finset.mem_image.mp hp

end TwoValueSanta

#print axioms TwoValueSanta.ofColorfulFace
#print axioms TwoValueSanta.allocateFromNormalizedFace
#print axioms TwoValueSanta.allocateFromFilling
