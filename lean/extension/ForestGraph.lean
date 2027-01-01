import Coefficients
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-! Correctness of component merging for the actual edge list. -/
namespace ForestSquares.Direct
open SimpleGraph
abbrev Vertex := Fin 8
abbrev Graph := SimpleGraph Vertex
abbrev Entry := ℕ × Edge

def node (n : ℕ) : Vertex := ⟨n % 8, Nat.mod_lt _ (by decide)⟩
def link (g : Entry) : Sym2 Vertex := s(node g.2.1, node g.2.2)

def extend (G : Graph) (g : Entry) : Graph :=
  G ⊔ SimpleGraph.edge (node g.2.1) (node g.2.2)

def chosen (a : ℕ) := indexed.filter fun g => g.1 &&& a != 0
def subgraphOf (a : ℕ) : Graph := (chosen a).foldl extend ⊥

def color (l : List ℕ) (x : Vertex) := l[x.val]?.getD 0
/-- Invariant after a prefix of the edge list. The graph stores the edges
already scanned and the list records exactly its connected components. -/
def Tracks (G : Graph) (l : List ℕ) :=
  ∀ x y, G.Reachable x y ↔ color l x = color l y

private theorem adj_constant {G : Graph} {c : Vertex → ℕ}
    (h : ∀ x y, G.Adj x y → c x = c y) {x y : Vertex} (hxy : G.Reachable x y) :
    c x = c y := by
  rw [reachable_iff_reflTransGen] at hxy
  induction hxy with
  | refl => rfl
  | tail _ h' ih => exact ih.trans (h _ _ h')

private theorem merge {G : Graph} {c : Vertex → ℕ}
    (hc : ∀ x y, G.Reachable x y ↔ c x = c y)
    (u v : Vertex) (huv : u ≠ v) :
    let d := fun x => if c x = c u then c v else c x
    ∀ x y, (G ⊔ SimpleGraph.edge u v).Reachable x y ↔ d x = d y := by
  intro d x y
  constructor
  · apply adj_constant
    intro a b hab
    rcases (sup_adj ..).mp hab with h | h
    · simp only [d, (hc a b).mp h.reachable]
    · rcases ((edge_adj ..).mp h).1 with (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩) <;> simp [d]
  · have old {a b} (h : c a = c b) : (G ⊔ SimpleGraph.edge u v).Reachable a b :=
      Reachable.mono le_sup_left ((hc a b).mpr h)
    have new : (G ⊔ SimpleGraph.edge u v).Reachable u v :=
      Adj.reachable ((sup_adj ..).mpr (.inr ((edge_adj ..).mpr ⟨.inl ⟨rfl,rfl⟩,huv⟩)))
    unfold d
    split <;> rename_i hx <;> split <;> rename_i hy <;> intro eq
    · exact old (hx.trans hy.symm)
    · exact ((old hx).trans new).trans (old eq)
    · exact ((old eq).trans new.symm).trans (old hy.symm)
    · exact old eq

private theorem tracks_step {G : Graph} {l : List ℕ} (h : Tracks G l)
    (hl : l.length = 8) (u v : Vertex) (huv : u ≠ v) :
    Tracks (G ⊔ SimpleGraph.edge u v)
      (l.map fun z => if z == color l u then color l v else z) := by
  intro x y
  rw [merge h u v huv]
  have hcol (z : Vertex) : z.val < l.length := hl.symm ▸ z.isLt
  simp only [color, List.getElem?_map, List.getElem?_eq_getElem (hcol x),
    List.getElem?_eq_getElem (hcol y), Option.map_some, Option.getD_some, beq_iff_eq]

def Good (g : Entry) := g.2.1 < 8 ∧ g.2.2 < 8 ∧ node g.2.1 ≠ node g.2.2

theorem indexed_good (g : Entry) (hg : g ∈ indexed) : Good g := by
  have h : ∀ t ∈ indexed, t.2.1 < 8 ∧ t.2.2 < 8 ∧ node t.2.1 ≠ node t.2.2 := by
    decide +kernel
  exact h _ hg

theorem indexed_unique : (indexed.map link).Nodup := by decide +kernel

theorem extend_edges {g : Entry} (h : Good g) (G : Graph) :
    (extend G g).edgeSet = G.edgeSet ∪ {link g} := by
  rw [extend, edgeSet_sup, edgeSet_edge]
  have hd : link g ∉ Sym2.diagSet := by simpa [link] using h.2.2
  change G.edgeSet ∪ ({link g} \ Sym2.diagSet) = _
  ext t
  simp only [Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff]
  grind

/-- Freshness excludes repeated edges. Keeping acyclicity of the prefix on
the left lets the induction proceed even when a merge is rejected. -/
private theorem scan_iff (xs : List Entry) (G : Graph) (l : List ℕ)
    (hl : l.length = 8) (hc : Tracks G l)
    (hg : ∀ t ∈ xs, Good t) (hn : (xs.map link).Nodup)
    (fresh : ∀ t ∈ xs, link t ∉ G.edgeSet) :
    (G.IsAcyclic ∧ scan xs l = true) ↔ (xs.foldl extend G).IsAcyclic := by
  induction xs generalizing G l with
  | nil => simp [scan]
  | cons g gs ih =>
    obtain ⟨k,u,v⟩ := g
    have h := hg (k,u,v) (by simp)
    obtain ⟨hu,hv,huv⟩ := h
    dsimp only at hu hv huv
    obtain ⟨hd,hn'⟩ := List.nodup_cons.mp hn
    have absent : ¬G.Adj (node u) (node v) := fresh (k,u,v) (by simp)
    have fresh' : ∀ t ∈ gs, link t ∉ (extend G (k,u,v)).edgeSet := by
      intro t ht
      rw [extend_edges ⟨hu,hv,huv⟩]
      rintro (he | he)
      · exact fresh t (by simp [ht]) he
      · exact hd (List.mem_map.mpr ⟨t,ht,he⟩)
    rw [List.foldl_cons, ← ih (extend G (k,u,v)) _ (by rw [List.length_map,hl])
      (tracks_step hc hl (node u) (node v) huv)
      (fun t ht => hg t (List.mem_cons_of_mem _ ht)) hn' fresh']
    have cu : color l (node u) = l[u]?.getD 0 := by simp [color,node,Nat.mod_eq_of_lt hu]
    have cv : color l (node v) = l[v]?.getD 0 := by simp [color,node,Nat.mod_eq_of_lt hv]
    simp only [extend, isAcyclic_sup_fromEdgeSet_iff, hc (node u) (node v), absent, huv, false_or,
      imp_false, scan, cu, cv, Bool.and_eq_true, bne_iff_ne, and_assoc]

theorem forest_iff (a : ℕ) : forest a = true ↔ (subgraphOf a).IsAcyclic := by
  have hc : Tracks ⊥ [0,1,2,3,4,5,6,7] := by
    intro x y
    rw [reachable_bot]
    revert x y
    decide +kernel
  have hn : ((chosen a).map link).Nodup :=
    indexed_unique.sublist ((List.filter_sublist).map _)
  exact (and_iff_right isAcyclic_bot).symm.trans
    (scan_iff (chosen a) ⊥ _ rfl hc (fun g hg => indexed_good g (List.mem_filter.mp hg).1)
      hn (by simp))

#print axioms forest_iff
end ForestSquares.Direct
