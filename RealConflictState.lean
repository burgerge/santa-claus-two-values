import RealMeshulam

namespace RealFaceChains

variable {V : Type*} [LinearOrder V]

/-- 被删除的顶点不再参与面，即使它的邻接记录仍保留。 -/
structure ConflictState (V : Type*) where
  active : Finset V
  edges : Finset (V × V)
  sym : ∀ ⦃u v⦄, (u, v) ∈ edges → (v, u) ∈ edges
  loopless : ∀ u, (u, u) ∉ edges

namespace ConflictState

def adj (S : ConflictState V) (u v : V) : Prop := (u, v) ∈ S.edges

def Fills (S : ConflictState V) (n : ℕ) :=
  FillsAt (↑S.active : Set V) S.adj n

def remove (S : ConflictState V) (a b : V) : ConflictState V where
  active := S.active
  edges := (S.edges.erase (a, b)).erase (b, a)
  sym := by
    intro u v h
    simp only [Finset.mem_erase] at h ⊢
    rcases h with ⟨nr, nf, edge⟩
    exact ⟨fun x => nf (congrArg Prod.swap x), fun x => nr (congrArg Prod.swap x), S.sym edge⟩
  loopless := fun u h => S.loopless u (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h))

theorem remove_edges (S : ConflictState V) (a b : V) :
    (S.remove a b).edges ⊆ S.edges :=
  fun _ h => Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h)

theorem remove_adj (S : ConflictState V) (a b : V) :
    (S.remove a b).adj = deleteEdge S.adj a b := by
  funext u v
  apply propext
  simp [remove, adj, deleteEdge, and_comm, and_assoc]

def explode (S : ConflictState V) (a b : V) : ConflictState V where
  active := S.active.filter fun v => v ≠ a ∧ v ≠ b ∧ (a, v) ∉ S.edges ∧ (b, v) ∉ S.edges
  edges := S.edges
  sym := S.sym
  loopless := S.loopless

theorem explode_active (S : ConflictState V) (a b : V) :
    (↑(S.explode a b).active : Set V) = afterExplosion S.active S.adj a b := by
  ext v
  simp [explode, afterExplosion, adj]

theorem mem_explode (S : ConflictState V) (a b v : V) :
    v ∈ (S.explode a b).active ↔
      v ∈ S.active ∧ v ≠ a ∧ v ≠ b ∧ ¬S.adj a v ∧ ¬S.adj b v := by
  simp [explode, adj]

theorem explode_measure (S : ConflictState V) {a b : V} (ha : a ∈ S.active) :
    (S.explode a b).active.card < S.active.card :=
  Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
    ⟨Finset.filter_subset _ _, fun eq => by
      have h : a ∈ (S.explode a b).active := eq.symm ▸ ha
      exact (Finset.mem_filter.mp h).2.1 rfl⟩)

/-- 若删边已经能填充，保持失败只能采用爆破并降低次数。 -/
theorem explode_failure (S : ConflictState V) {n : ℕ} (failure : ¬S.Fills n)
    {a b : V} (ha : a ∈ S.active) (hb : b ∈ S.active) (edge : S.adj a b)
    (deleting : (S.remove a b).Fills n) :
    0 < n ∧ ¬(S.explode a b).Fills (n - 1) := by
  have different : a ≠ b := fun eq => S.loopless a (eq.symm ▸ edge)
  have del : FillsAt (↑S.active : Set V) (deleteEdge S.adj a b) n := by
    change FillsAt (↑S.active : Set V) (S.remove a b).adj n at deleting
    rwa [remove_adj] at deleting
  cases n with
  | zero => exact (failure (meshulam_zero _ _ _ _ different del)).elim
  | succ n =>
    refine ⟨Nat.succ_pos _, ?_⟩
    intro h
    have next : FillsAt (afterExplosion (↑S.active : Set V) S.adj a b) S.adj n := by
      change FillsAt (↑(S.explode a b).active : Set V) S.adj n at h
      rwa [explode_active] at h
    exact failure (meshulam_succ (↑S.active : Set V) S.adj (fun {_ _} h => S.sym h)
      S.loopless _ _ different ha hb edge n del next)

theorem hasNeighbor (S : ConflictState V) {n : ℕ} (failure : ¬S.Fills n)
    {a : V} (ha : a ∈ S.active) : ∃ b ∈ S.active, S.adj a b := by
  classical
  by_contra! absent
  exact failure (isolated_fills (↑S.active : Set V) S.adj (fun {_ _} h => S.sym h) _ ha
    (fun u hu => absent u hu) n)

/-- 执行所有可保持同调失败的删边，直到每条指定边都可爆破。 -/
theorem trim (S : ConflictState V) (n : ℕ) (allow : V → V → Prop)
    (failure : ¬S.Fills n) :
    ∃ T : ConflictState V, T.active = S.active ∧ T.edges ⊆ S.edges ∧ ¬T.Fills n ∧
      ∀ a ∈ T.active, ∀ b ∈ T.active, T.adj a b → allow a b → (T.remove a b).Fills n := by
  classical
  induction bound : S.edges.card using Nat.strong_induction_on generalizing S with
  | h d ih =>
    by_cases h : ∃ a ∈ S.active, ∃ b ∈ S.active, S.adj a b ∧ allow a b ∧ ¬(S.remove a b).Fills n
    · obtain ⟨a, _, b, _, ab, _, noFill⟩ := h
      have shrink : (S.remove a b).edges.card < d := by
        rw [← bound]
        apply Finset.card_lt_card
        refine Finset.ssubset_iff_subset_ne.mpr ⟨remove_edges S a b, ?_⟩
        intro equal
        have member : (a, b) ∈ (S.remove a b).edges := equal.symm ▸ ab
        exact Finset.notMem_erase _ _ (Finset.mem_of_mem_erase member)
      obtain ⟨T, ha, he, hf, yes⟩ := ih _ shrink _ noFill rfl
      exact ⟨T, ha, he.trans (remove_edges S a b), hf, yes⟩
    · refine ⟨S, rfl, Finset.Subset.rfl, failure, ?_⟩
      intro a ha b hb ab ok
      by_contra noFill
      exact h ⟨a, ha, b, hb, ab, ok, noFill⟩

open scoped Classical in
/-- 仍有活跃顶点的大物品组。普通三元组的桶编号是 `none`。 -/
noncomputable def visibleBuckets {G : Type*} (S : ConflictState V) (bucket : V → Option G) :
    Finset (Option G) :=
  (S.active.filter fun v => bucket v ≠ none).image bucket

omit [LinearOrder V] in
theorem mem_visibleBuckets {G : Type*} (S : ConflictState V) (bucket : V → Option G) (g : Option G) :
    g ∈ S.visibleBuckets bucket ↔ ∃ v ∈ S.active, bucket v ≠ none ∧ bucket v = g := by
  classical
  simp [visibleBuckets, and_assoc]

/-- 清除不连到其他桶的活跃顶点。每个消失的桶至少占用一次爆破。 -/
theorem clearBuckets {G : Type*} (bucket : V → Option G) (S : ConflictState V) (n : ℕ)
    (localEdge : ∀ u v, S.adj u v → bucket u ≠ none → bucket u = bucket v)
    (fail : ¬S.Fills n) :
    ∃ T : ConflictState V, ∃ k : ℕ, ¬T.Fills k ∧ T.edges ⊆ S.edges ∧
      T.active ⊆ S.active ∧ (∀ v ∈ T.active, bucket v = none) ∧
      (∀ v ∈ S.active, bucket v = none → v ∈ T.active) ∧
      (S.visibleBuckets bucket).card + k ≤ n := by
  classical
  induction n using Nat.strong_induction_on generalizing S with
  | h n ih =>
    by_cases h : ∃ v ∈ S.active, bucket v ≠ none
    · obtain ⟨a, ha, key⟩ := h
      obtain ⟨Q, activeEq, edgeSub, failed, ready⟩ := S.trim n
        (fun u _ => bucket u ≠ none) fail
      have aQ : a ∈ Q.active := activeEq.symm ▸ ha
      obtain ⟨b, hb, ab⟩ := Q.hasNeighbor failed aQ
      have keys : bucket a = bucket b := localEdge _ _ (edgeSub ab) key
      let next := Q.explode a b
      have nextFail := Q.explode_failure failed aQ hb ab (ready a aQ b hb ab key)
      have keep (v : V) (hv : v ∈ S.active) (other : bucket v ≠ bucket a) :
          v ∈ next.active := by
        refine Finset.mem_filter.mpr ⟨activeEq.symm ▸ hv, ?_, ?_, ?_, ?_⟩
        · exact fun same => other (congrArg bucket same)
        · exact fun same => other ((congrArg bucket same).trans keys.symm)
        · exact fun hit => other ((localEdge _ _ (edgeSub hit) key).symm)
        · exact fun hit => other ((localEdge _ _ (edgeSub hit) (fun h => key (keys.trans h))).symm.trans keys.symm)
      obtain ⟨T, k, failT, subT, activeT, onlyT, keepT, boundT⟩ :=
        ih (n - 1) (by omega) next (fun u v he hk => localEdge u v (edgeSub he) hk) nextFail.2
      have relevant : S.visibleBuckets bucket ⊆ insert (bucket a) (next.visibleBuckets bucket) := by
        intro g hg
        obtain ⟨v, member, rfl⟩ := Finset.mem_image.mp hg
        obtain ⟨inS, notNone⟩ := Finset.mem_filter.mp member
        by_cases equal : bucket v = bucket a
        · exact Finset.mem_insert.mpr (Or.inl equal)
        · exact Finset.mem_insert_of_mem (Finset.mem_image.mpr
            ⟨v, Finset.mem_filter.mpr ⟨keep v inS equal, notNone⟩, rfl⟩)
      have counts := Finset.card_le_card relevant
      have insertCount := Finset.card_insert_le (a := bucket a) (s := next.visibleBuckets bucket)
      refine ⟨T, k, failT, subT.trans edgeSub, ?_, onlyT, ?_, by omega⟩
      · intro v hv
        rw [← activeEq]
        exact (Finset.mem_filter.mp (activeT hv)).1
      · intro v hv zero
        exact keepT v (keep v hv (fun h => key (h.symm.trans zero))) zero
    · have all : ∀ v ∈ S.active, bucket v = none := by
        intro v hv
        by_contra notNone
        exact h ⟨v, hv, notNone⟩
      have empty : S.visibleBuckets bucket = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro g hg
        obtain ⟨v, hv, _⟩ := Finset.mem_image.mp hg
        exact (Finset.mem_filter.mp hv).2 (all v (Finset.mem_filter.mp hv).1)
      exact ⟨S, n, fail, Finset.Subset.rfl, Finset.Subset.rfl,
        all, fun _ h _ => h, by simp [empty]⟩

end ConflictState

end RealFaceChains
