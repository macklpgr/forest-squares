import ForestEdges

/-! Characterize the unique cycle by its single-edge deletions. -/
namespace ForestSquares.Direct
open SimpleGraph

section
variable {W : Type*} {G : SimpleGraph W}

/-- A deletion breaks all cycles iff the deleted edge occurs in every cycle. -/
theorem deletion_iff (g : Sym2 W) :
    (G.deleteEdges {g}).IsAcyclic ↔ ∀ x (p : G.Walk x x), p.IsCycle → g ∈ p.edges := by
  constructor
  · intro h x p hp
    by_contra hn
    have incl : ∀ t ∈ p.edges, t ∈ (G.deleteEdges {g}).edgeSet := by
      intro t ht
      rw [edgeSet_deleteEdges]
      exact ⟨p.edges_subset_edgeSet ht,fun he => hn ((show t = g from he) ▸ ht)⟩
    exact h _ (hp.transfer incl)
  · intro h x p hp
    have incl : ∀ t ∈ p.edges, t ∈ G.edgeSet :=
      fun _ ht => edgeSet_mono (deleteEdges_le _) (p.edges_subset_edgeSet ht)
    have hg := h x _ (hp.transfer incl)
    rw [Walk.edges_transfer] at hg
    have hm := p.edges_subset_edgeSet hg
    rw [edgeSet_deleteEdges] at hm
    exact hm.2 rfl

/-- If deleting one edge gives a forest, then deleting any edge of a cycle
also gives a forest. Otherwise the two deletions preserve a forbidden path. -/
theorem cycle_exchange {m g : Sym2 W} (hm : (G.deleteEdges {m}).IsAcyclic)
    {x : W} {p : G.Walk x x} (hp : p.IsCycle) (hg : g ∈ p.edges) :
    (G.deleteEdges {g}).IsAcyclic := by
  by_cases h : g = m
  · rwa [h]
  obtain ⟨u,v⟩ := g
  by_contra hn
  obtain ⟨y,q,hq⟩ := not_isAcyclic_iff_exists_isCycle.mp hn
  have hmq : m ∈ q.edges := by
    have incl : ∀ t ∈ q.edges, t ∈ G.edgeSet :=
      fun _ ht => edgeSet_mono (deleteEdges_le _) (q.edges_subset_edgeSet ht)
    have he := (deletion_iff m).mp hm y _ (hq.transfer incl)
    rwa [Walk.edges_transfer] at he
  have hnbr : ¬(G.deleteEdges {s(u,v)}).IsBridge m :=
    fun hb => hb.notMem_edges_of_isCycle hq hmq
  have hr := (adj_and_reachable_delete_edges_iff_exists_cycle.mpr ⟨x,p,hp,hg⟩).2
  have hr' := hr.reachable_deleteEdges_of_not_isBridge hnbr
  have hb := isAcyclic_iff_forall_isBridge.mp hm (e := s(u,v))
    (by rw [edgeSet_deleteEdges]; exact ⟨p.edges_subset_edgeSet hg,h⟩)
  apply (isBridge_iff.mp hb)
  rw [deleteEdges_deleteEdges, Set.union_comm, ← deleteEdges_deleteEdges]
  exact hr'

/-- Uniqueness here is equality of unordered edge sets, independent of
the base point and direction used to represent the cycle. -/
def OneCycle (G : SimpleGraph W) (S : Set (Sym2 W)) : Prop :=
  ∃ x, ∃ p : G.Walk x x, p.IsCycle ∧ (∀ g ∈ S, g ∈ p.edges) ∧
    ∀ y (q : G.Walk y y), q.IsCycle → ∀ g, g ∈ q.edges ↔ g ∈ p.edges

theorem oneCycle_iff {S : Set (Sym2 W)} {m : Sym2 W} (hm : m ∈ S) :
    OneCycle G S ↔ ¬G.IsAcyclic ∧ ∀ g ∈ S, (G.deleteEdges {g}).IsAcyclic := by
  constructor
  · rintro ⟨x,p,hp,inc,uniq⟩
    exact ⟨fun h => h p hp, fun g hg => (deletion_iff g).mpr
      fun y q hq => (uniq y q hq g).mpr (inc g hg)⟩
  · rintro ⟨hn,del⟩
    obtain ⟨x,p,hp⟩ := not_isAcyclic_iff_exists_isCycle.mp hn
    refine ⟨x,p,hp,fun g hg => (deletion_iff g).mp (del g hg) x p hp,?_⟩
    intro y q hq g
    exact ⟨fun h => (deletion_iff g).mp (cycle_exchange (del m hm) hq h) x p hp,
      fun h => (deletion_iff g).mp (cycle_exchange (del m hm) hp h) y q hq⟩
end

def marked (a : ℕ) := a ||| e ||| f

theorem high_bit {a i : ℕ} (ha : a < e) (hi : 16 ≤ i) : a.testBit i = false :=
  Nat.testBit_lt_two_pow (lt_of_lt_of_le (show a < 2^16 from ha)
    (Nat.pow_le_pow_right (by decide) hi))

theorem low_bit {a i : ℕ} (ha : a < e) (h : a.testBit i = true) : i < 16 := by
  by_contra! hn
  rw [high_bit ha hn] at h
  contradiction

theorem marked_bit (a i : ℕ) :
    (marked a).testBit i = true ↔ a.testBit i = true ∨ i = 16 ∨ i = 17 := by
  change (a ||| 2^16 ||| 2^17).testBit i = true ↔ _
  simp only [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq]
  grind

theorem unmark {a : ℕ} (ha : a < e) :
    (subgraphOf (marked a)).deleteEdges {edgeAt 16} = subgraphOf (a ||| f) ∧
    (subgraphOf (marked a)).deleteEdges {edgeAt 17} = subgraphOf (a ||| e) := by
  have he := (marked_bit a 16).mpr (.inr (.inl rfl))
  have hf := (marked_bit a 17).mpr (.inr (.inr rfl))
  rw [← delete_bit (by decide) he, ← delete_bit (by decide) hf]
  have ha16 := high_bit ha (le_refl 16)
  have ha17 := high_bit ha (show 16 ≤ 17 by decide)
  change _ = subgraphOf (a ||| 2^17) ∧ _ = subgraphOf (a ||| 2^16)
  constructor <;> apply congrArg subgraphOf <;> apply Nat.eq_of_testBit_eq <;> intro j <;>
    apply Bool.eq_iff_iff.mpr
  · rw [remove_bit he, marked_bit, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow,
      decide_eq_true_eq]
    grind
  · rw [remove_bit hf, marked_bit, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow,
      decide_eq_true_eq]
    grind

/-- Section 1 support. The selected edges and both markers must lie on
the unique cycle in the augmented spanning subgraph. -/
def Admissible (s a : ℕ) : Prop :=
  OneCycle (subgraphOf (marked a)) (insert (edgeAt 16) (insert (edgeAt 17)
    (subgraphOf s).edgeSet))

theorem admissible_iff {a s : ℕ} (ha : a < e) :
    Admissible s a ↔ ¬(subgraphOf (marked a)).IsAcyclic ∧
      (subgraphOf (a ||| f)).IsAcyclic ∧ (subgraphOf (a ||| e)).IsAcyclic ∧
      ∀ g ∈ (subgraphOf s).edgeSet,
        ((subgraphOf (marked a)).deleteEdges {g}).IsAcyclic := by
  rw [Admissible, oneCycle_iff (m := edgeAt 16) (Set.mem_insert _ _)]
  simp only [Set.forall_mem_insert, (unmark ha).1, (unmark ha).2]

#print axioms oneCycle_iff
end ForestSquares.Direct
