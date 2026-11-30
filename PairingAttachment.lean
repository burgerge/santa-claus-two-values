import PairingBoundBridge
import FaceChainAttachment

namespace TwoValueSanta

open SantaClausChains

variable {L I : Type*} [DecidableEq L]

/-- 复形的一般删点。对这个标签赋空名单使其无法入面。 -/
def hide (menu : L → Finset I) (v : L) (i : L) :=
  if i = v then ∅ else menu i

theorem faceHide (menu : L → Finset I) (v : L) (s : Finset L) :
    PhysicalLinks.Face (hide menu v) s ↔ PhysicalLinks.Face menu s ∧ v ∉ s := by
  have same (fresh : v ∉ s) : (fun i : s => hide menu v i) = (fun i : s => menu i) := by
    funext i
    have ne : i.val ≠ v := fun h => fresh (h ▸ i.property)
    simp [hide, ne]
  constructor
  · intro h
    have fresh : v ∉ s := by
      intro present
      obtain ⟨give, legal, _⟩ := h
      have two := (legal ⟨v,present⟩).2
      have impossible : give ⟨v,present⟩ ⊆ ∅ := by
        simpa [hide] using (legal ⟨v,present⟩).1
      rw [Finset.subset_empty.mp impossible, Finset.card_empty] at two
      omega
    refine ⟨?_, fresh⟩
    unfold PhysicalLinks.Face at h ⊢
    rwa [same fresh] at h
  · rintro ⟨h, fresh⟩
    unfold PhysicalLinks.Face at h ⊢
    rwa [same fresh]

/-- 从旧复形和实际链接的相邻维度恢复一层配对填充。 -/
theorem pairingAttachVertex {J : Type*}
    (menu : L → Finset I) (link : L → Finset J) (v : L) (n : ℕ)
    (positive : 0 < n)
    (exactLink : ∀ s : Finset L, v ∉ s →
      (PhysicalLinks.Face menu (insert v s) ↔ PhysicalLinks.Face link s))
    (old : PairingFills (hide menu v) n)
    (linked : PairingFills (hide link v) (n - 1)) : PairingFills menu n := by
  intro c hc bc
  have extra : n - 1 + 1 = n := by omega
  refine fillAttachment v
    {s | PhysicalLinks.Face menu s ∧ s.card = n}
    {s | PhysicalLinks.Face (hide menu v) s ∧ s.card = n + 1}
    {s | PhysicalLinks.Face (hide link v) s ∧ s.card = n - 1}
    {s | PhysicalLinks.Face (hide link v) s ∧ s.card = n - 1 + 1}
    {s | PhysicalLinks.Face menu s ∧ s.card = n + 1}
    ?_ ?_ ?_ ?_ ?_ ?_ linked hc bc
  · rintro s ⟨feasible, card⟩ inside
    have absent := Finset.notMem_erase v s
    have linkFace : PhysicalLinks.Face link (s.erase v) := by
      apply (exactLink _ absent).mp
      rwa [Finset.insert_erase inside]
    exact ⟨(faceHide ..).mpr ⟨linkFace, absent⟩, (Finset.card_erase_of_mem inside).trans (by rw [card])⟩
  · intro s hs
    exact ((faceHide ..).mp hs.1).2
  · intro s hs
    obtain ⟨inLink, outside⟩ := (faceHide ..).mp hs.1
    refine ⟨(exactLink s outside).mpr inLink, ?_⟩
    rw [Finset.card_insert_of_notMem outside, hs.2, extra]
  · intro s hs
    exact ⟨((faceHide ..).mp hs.1).1, hs.2⟩
  · intro s hs a ha
    exact ⟨PhysicalLinks.faceSubset (Finset.erase_subset _ _) hs.1, by
      rw [Finset.card_erase_of_mem ha, hs.2]
      omega⟩
  · intro chain inside cycle
    apply old chain _ cycle
    apply supportAlong LinearMap.id _ inside
    rintro s ⟨hs, outside⟩
    exact simplex_supported ⟨(faceHide ..).mpr ⟨hs.1, outside⟩, hs.2⟩

/-- 固定一个三元菜单，其余真实菜单用同一新符号，链填充随之提升一维。 -/
theorem pairingAttachTriple [DecidableEq I] (menu : L → Finset I) (v : L) (n : ℕ)
    (positive : 0 < n) (size : (menu v).card = 3)
    (old : PairingFills (hide menu v) n)
    (linked : PairingFills (hide (fun i => (menu i).image (PhysicalLinks.shrink (menu v))) v) (n - 1)) :
    PairingFills menu n :=
  pairingAttachVertex menu _ v n positive
    (fun s outside => PhysicalLinks.faceLinkTriple menu s v outside size) old linked

/-- 固定一个二元菜单，删除两件物品后所得的链接填充也提升一维。 -/
theorem pairingAttachPair [DecidableEq I] (menu : L → Finset I) (v : L) (n : ℕ)
    (positive : 0 < n) (size : (menu v).card = 2)
    (old : PairingFills (hide menu v) n)
    (linked : PairingFills (hide (fun i => menu i \ menu v) v) (n - 1)) :
    PairingFills menu n :=
  pairingAttachVertex menu _ v n positive
    (fun s outside => PhysicalLinks.faceLinkPair menu s v outside size) old linked

/-- 恢复单张名单。先把完整版作为新标签加入，再把缩短的旧标签映回原位。 -/
theorem restoreMenu [DecidableEq I] {J : Type*}
    (oldMenu newMenu : L → Finset I) (v : L) (n : ℕ) (positive : 0 < n)
    (contained : oldMenu v ⊆ newMenu v)
    (unchanged : ∀ i, i ≠ v → oldMenu i = newMenu i)
    (short : ∀ i, (newMenu i).card ≤ 3)
    (link : Option L → Finset J)
    (exactLink : ∀ s : Finset (Option L), none ∉ s →
      (PhysicalLinks.Face (PhysicalLinks.add (newMenu v) oldMenu) (insert none s) ↔
        PhysicalLinks.Face link s))
    (old : PairingFills oldMenu n) (linked : PairingFills (hide link none) (n - 1)) :
    PairingFills newMenu n := by
  let expanded := PhysicalLinks.add (newMenu v) oldMenu
  let forget (i : Option L) : L := i.getD v
  have allContained (i : L) : oldMenu i ⊆ newMenu i := by
    by_cases eq : i = v
    · subst i
      exact contained
    · rw [unchanged i eq]
  have before : PairingFills (hide expanded none) n := by
    refine pairingFillsRetract (hide expanded none) oldMenu forget some ?_ ?_ ?_ ?_ n old
    · intro i hi
      cases i with
      | none => simp [hide] at hi
      | some i => rfl
    · intro i
      cases i <;> simp [hide, expanded, PhysicalLinks.add, forget]
    · intro i
      simp [hide, expanded, PhysicalLinks.add]
    · intro i
      cases i with
      | none => simp [hide]
      | some i =>
        simpa [hide, expanded, PhysicalLinks.add] using
          (Finset.card_le_card (allContained i)).trans (short i)
  have expandedFill := pairingAttachVertex expanded link none n positive exactLink before linked
  let represent (i : L) : Option L := if i = v then none else some i
  refine pairingFillsRetract newMenu expanded represent forget ?_ ?_ ?_ short n expandedFill
  · intro i _
    by_cases eq : i = v <;> simp [represent, forget, eq]
  · intro i
    by_cases eq : i = v
    · subst i
      simp [represent, expanded, PhysicalLinks.add]
    · simpa [represent, expanded, PhysicalLinks.add, eq] using (unchanged i eq).symm.le
  · intro i
    cases i with
    | none => exact Finset.Subset.rfl
    | some i => exact allContained i

/-- 一次三元链接和其中又一个三元链接，分别给外层和内层补一维。 -/
theorem pairingAttachTwoTriples [DecidableEq I] (menu : L → Finset I) (v w : L) (n : ℕ)
    (two : 2 ≤ n) (size : (menu v).card = 3)
    (middle : L → Finset (Option I))
    (middle_eq : middle = hide (fun i => (menu i).image (PhysicalLinks.shrink (menu v))) v)
    (size2 : (middle w).card = 3)
    (before : PairingFills (hide menu v) n)
    (midBefore : PairingFills (hide middle w) (n - 1))
    (finalLink : PairingFills
      (hide (fun i => (middle i).image (PhysicalLinks.shrink (middle w))) w) (n - 2)) :
    PairingFills menu n := by
  have inner : PairingFills middle (n - 1) := by
    apply pairingAttachTriple middle w (n - 1) (by omega) size2 midBefore
    rwa [show n - 1 - 1 = n - 2 by omega]
  apply pairingAttachTriple menu v n (by omega) size before
  rwa [← middle_eq]

omit [DecidableEq L] in
/-- 选项收缩只留下一个公共符号和原本不在选项里的物品。 -/
theorem tripleLinkGround [Fintype I] [DecidableEq I] (fixed : Finset I) (three : fixed.card = 3) :
    ∃ ground : Finset (Option I),
      ground.card + 2 = Fintype.card I ∧
      ∀ row : Finset I, row.image (PhysicalLinks.shrink fixed) ⊆ ground := by
  let rest := Finset.univ \ fixed
  let old := rest.image Option.some
  have fresh : (none : Option I) ∉ old := by simp [old]
  refine ⟨insert none old, ?_, ?_⟩
  · rw [Finset.card_insert_of_notMem fresh]
    have eqOld : old.card = rest.card :=
      Finset.card_image_of_injective rest (Option.some_injective I)
    have eqRest : rest.card + fixed.card = Fintype.card I := by
      have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ fixed)
      simpa [rest] using h
    omega
  · intro row x hx
    obtain ⟨g, _, rfl⟩ := Finset.mem_image.mp hx
    by_cases member : g ∈ fixed
    · simp [PhysicalLinks.shrink, member]
    · have hr : g ∈ rest := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, member⟩
      have hm : some g ∈ old := Finset.mem_image_of_mem _ hr
      exact Finset.mem_insert_of_mem (by simpa [PhysicalLinks.shrink, member] using hm)

end TwoValueSanta

#print axioms TwoValueSanta.pairingAttachTriple
#print axioms TwoValueSanta.pairingAttachPair
#print axioms TwoValueSanta.restoreMenu
#print axioms TwoValueSanta.pairingAttachTwoTriples
#print axioms TwoValueSanta.tripleLinkGround
