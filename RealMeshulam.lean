import RealEdgeAttachment

namespace RealFaceChains

variable {V : Type*} [LinearOrder V]

def independent (active : Set V) (adj : V → V → Prop) (s : Finset V) : Prop :=
  (∀ v ∈ s, v ∈ active) ∧ ∀ u ∈ s, ∀ v ∈ s, ¬adj u v

def degreeFaces (active : Set V) (adj : V → V → Prop) (k : ℕ) : Set (Finset V) :=
  {s | s.card = k ∧ independent active adj s}

/-- `k` 是支撑面的顶点数，空面对应增广维数负一。 -/
def FillsAt (active : Set V) (adj : V → V → Prop) (k : ℕ) : Prop :=
  ∀ c ∈ supported (degreeFaces active adj k), boundary (fun _ => 1) c = 0 →
    ∃ filler ∈ supported (degreeFaces active adj (k + 1)),
      boundary (fun _ => 1) filler = c

def deleteEdge (adj : V → V → Prop) (a b x y : V) : Prop :=
  adj x y ∧ ¬(x = a ∧ y = b) ∧ ¬(x = b ∧ y = a)

def afterExplosion (active : Set V) (adj : V → V → Prop) (a b : V) : Set V :=
  {v | v ∈ active ∧ v ≠ a ∧ v ≠ b ∧ ¬adj a v ∧ ¬adj b v}

omit [LinearOrder V] in
private theorem smaller {active : Set V} {adj : V → V → Prop} {s t : Finset V}
    (h : independent active adj t) (sub : s ⊆ t) : independent active adj s :=
  ⟨fun v hv => h.1 v (sub hv), fun u hu v hv => h.2 u (sub hu) v (sub hv)⟩

omit [LinearOrder V] in
private theorem original_of_deleted {active : Set V} {adj : V → V → Prop}
    {a b : V} {s : Finset V} (original : independent active (deleteEdge adj a b) s)
    (missing : a ∉ s ∨ b ∉ s) : independent active adj s := by
  refine ⟨original.1, ?_⟩
  intro u hu v hv edge
  apply original.2 u hu v hv
  refine ⟨edge, ?_, ?_⟩
  · rintro ⟨rfl, rfl⟩
    exact missing.elim (fun h => h hu) (fun h => h hv)
  · rintro ⟨rfl, rfl⟩
    exact missing.elim (fun h => h hv) (fun h => h hu)

/-- 实系数 Meshulam 删边—爆破的填充递推，正次数。 -/
theorem meshulam_succ (active : Set V) (adj : V → V → Prop)
    (sym : ∀ ⦃u v⦄, adj u v → adj v u) (loopless : ∀ u, ¬adj u u)
    (a b : V) (different : a ≠ b) (aa : a ∈ active) (bb : b ∈ active) (edge : adj a b)
    (k : ℕ)
    (deleted : FillsAt active (deleteEdge adj a b) (k + 1))
    (exploded : FillsAt (afterExplosion active adj a b) adj k) :
    FillsAt active adj (k + 1) := by
  intro c hc cycle
  have oldMissing (s : Finset V) (hs : s ∈ degreeFaces active adj (k + 1)) :
      a ∉ s ∨ b ∉ s := by
    by_cases ha : a ∈ s
    · exact Or.inr fun hb => hs.2.2 a ha b hb edge
    · exact Or.inl ha
  have extract (s : Finset V) (hs : s ∈ degreeFaces active (deleteEdge adj a b) (k + 2))
      (ha : a ∈ s) (hb : b ∈ s) :
      (s.erase a).erase b ∈ degreeFaces (afterExplosion active adj a b) adj k := by
    have hb' := Finset.mem_erase.mpr ⟨Ne.symm different, hb⟩
    have rows : s.card = k + 2 := hs.1
    refine ⟨by rw [Finset.card_erase_of_mem hb', Finset.card_erase_of_mem ha, rows]; omega, ?_⟩
    have hsubset : (s.erase a).erase b ⊆ s := Finset.erase_subset _ _ |>.trans (Finset.erase_subset _ _)
    have extra := smaller hs.2 hsubset
    have missing : a ∉ (s.erase a).erase b := fun h => Finset.notMem_erase a s (Finset.mem_of_mem_erase h)
    refine ⟨?_, (original_of_deleted extra (Or.inl missing)).2⟩
    intro v hv
    have vb := (Finset.mem_erase.mp hv).1
    have va := (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).1
    have orig := hsubset hv
    refine ⟨hs.2.1 v orig, va, vb, ?_, ?_⟩
    · intro collision
      exact hs.2.2 a ha v orig ⟨collision, fun h => vb h.2, fun h => different h.1⟩
    · intro collision
      exact hs.2.2 b hb v orig ⟨collision, fun h => different h.1.symm, fun h => va h.2⟩
  have enter (s : Finset V) (hs : s ∈ degreeFaces (afterExplosion active adj a b) adj (k + 1)) :
      insert a (insert b s) ∈ degreeFaces active (deleteEdge adj a b) (k + 3) := by
    have afresh : a ∉ s := fun h => (hs.2.1 a h).2.1 rfl
    have bfresh : b ∉ s := fun h => (hs.2.1 b h).2.2.1 rfl
    have sumCard : s.card = k + 1 := hs.1
    refine ⟨by rw [Finset.card_insert_of_notMem (by simp [different, afresh]),
      Finset.card_insert_of_notMem bfresh, sumCard], ?_⟩
    refine ⟨?_, ?_⟩
    · intro v hv
      rcases Finset.mem_insert.mp hv with rfl | hv
      · exact aa
      rcases Finset.mem_insert.mp hv with rfl | hv
      · exact bb
      · exact (hs.2.1 v hv).1
    · intro u hu v hv collision
      simp only [Finset.mem_insert] at hu hv
      rcases hu with rfl | rfl | hu
      · rcases hv with rfl | rfl | hv
        · exact loopless _ collision.1
        · exact collision.2.1 ⟨rfl, rfl⟩
        · exact (hs.2.1 v hv).2.2.2.1 collision.1
      · rcases hv with rfl | rfl | hv
        · exact collision.2.2 ⟨rfl, rfl⟩
        · exact loopless _ collision.1
        · exact (hs.2.1 v hv).2.2.2.2 collision.1
      · rcases hv with rfl | rfl | hv
        · exact (hs.2.1 u hu).2.2.2.1 (sym collision.1)
        · exact (hs.2.1 u hu).2.2.2.2 (sym collision.1)
        · exact hs.2.2 u hu v hv collision.1
  have oldSub : degreeFaces active adj (k + 1) ⊆ degreeFaces active (deleteEdge adj a b) (k + 1) := by
    intro s hs
    exact ⟨hs.1, hs.2.1, fun u hu v hv he => hs.2.2 u hu v hv he.1⟩
  obtain ⟨filler, support, eq⟩ := fillBeforeRemovingEdge a b different
    (degreeFaces active adj (k + 1)) (degreeFaces active (deleteEdge adj a b) (k + 2))
    (degreeFaces active (deleteEdge adj a b) (k + 3))
    (degreeFaces (afterExplosion active adj a b) adj k)
    (degreeFaces (afterExplosion active adj a b) adj (k + 1))
    oldMissing extract (fun s hs => ⟨fun h => (hs.2.1 a h).2.1 rfl,
      fun h => (hs.2.1 b h).2.2.1 rfl⟩) enter
    (fun s hs v hv => ⟨by rw [Finset.card_erase_of_mem hv, hs.1]; omega,
      smaller hs.2 (Finset.erase_subset _ _)⟩)
    (fun z hz => deleted z (support_mono oldSub hz))
    exploded hc cycle
  have protectedFaces : {s | s ∈ degreeFaces active (deleteEdge adj a b) (k + 2) ∧
      (a ∉ s ∨ b ∉ s)} ⊆ degreeFaces active adj (k + 2) := by
    intro s hs
    exact ⟨hs.1.1, original_of_deleted hs.1.2 hs.2⟩
  exact ⟨filler, support_mono protectedFaces support, eq⟩

/-- 空面层只需一个顶点。删边不会改变这一层。 -/
theorem meshulam_zero (active : Set V) (adj : V → V → Prop)
    (a b : V) (different : a ≠ b)
    (deleted : FillsAt active (deleteEdge adj a b) 0) :
    FillsAt active adj 0 := by
  intro c hc cycle
  have oldSub : degreeFaces active adj 0 ⊆ degreeFaces active (deleteEdge adj a b) 0 := by
    intro s hs
    exact ⟨hs.1, hs.2.1, fun u hu v hv he => hs.2.2 u hu v hv he.1⟩
  obtain ⟨filler, h, eq⟩ := deleted c (support_mono oldSub hc) cycle
  refine ⟨filler, support_mono (fun s hs => ?_) h, eq⟩
  refine ⟨hs.1, original_of_deleted hs.2 ?_⟩
  by_cases ha : a ∈ s
  · right
    intro hb
    have both : ({a, b} : Finset V) ⊆ s :=
      Finset.insert_subset_iff.mpr ⟨ha, Finset.singleton_subset_iff.mpr hb⟩
    have size := Finset.card_le_card both
    have single : s.card = 1 := hs.1
    simp [different, single] at size
  · exact Or.inl ha

/-- 孤立且活跃的顶点令独立集复形成为锥。 -/
theorem isolated_fills (active : Set V) (adj : V → V → Prop)
    (sym : ∀ ⦃u v⦄, adj u v → adj v u) (v : V) (existsV : v ∈ active)
    (iso : ∀ u ∈ active, ¬adj v u) (k : ℕ) : FillsAt active adj k := by
  intro c hc cyc
  apply fillCone hc cyc v
  intro s hs fresh
  refine ⟨?_, ?_⟩
  · have count : s.card = k := hs.1
    change (insert v s).card = k + 1
    rw [Finset.card_insert_of_notMem fresh, count]
  · refine ⟨?_, ?_⟩
    · intro u hu
      rcases Finset.mem_insert.mp hu with rfl | hu
      · exact existsV
      · exact hs.2.1 u hu
    · intro u hu w hw edge
      rcases Finset.mem_insert.mp hu with eqU | inU
      · rw [eqU] at edge
        rcases Finset.mem_insert.mp hw with eqW | inW
        · rw [eqW] at edge
          exact iso v existsV edge
        · exact iso w (hs.2.1 w inW) edge
      · rcases Finset.mem_insert.mp hw with eqW | inW
        · rw [eqW] at edge
          exact iso u (hs.2.1 u inU) (sym edge)
        · exact hs.2.2 u inU w inW edge

end RealFaceChains
