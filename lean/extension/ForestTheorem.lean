import ForestSquaresGraph
import Mathlib.Algebra.MvPolynomial.Funext

/-! The eight-vertex theorem in terms of ordinary graph edges.
The vector version also fails as an identity of functions on positive weights. -/
namespace ForestSquares.Direct
open SimpleGraph Finset MvPolynomial
noncomputable section
open scoped Classical

/-- The union of the seven closed words of Section 4, forgetting edge order. -/
theorem witness_words : witness.edgeFinset =
    ((words.flatMap edges).map (fun g => s(node g.1, node g.2))).toFinset := by
  rw [witness_edges]
  decide +kernel

/-- The edge set of the cycle, defined without choosing an orientation. -/
def cycleOf (A : Bundle) : Bundle :=
  univ.filter fun g => ∃ x, ∃ p : (augmented A).Walk x x, p.IsCycle ∧ g ∈ p.edges

theorem cycleOf_spec {G : Graph} {S A : Bundle} (ha : A ∈ forestsFor G S)
    {x : Vertex} {p : (augmented A).Walk x x} (hp : p.IsCycle) (g : Link) :
    g ∈ cycleOf A ↔ g ∈ p.edges := by
  obtain ⟨_,c,_,_,uniq⟩ := (mem_filter.mp ha).2
  simp only [cycleOf,mem_filter,mem_univ,true_and]
  exact ⟨fun ⟨y,q,hq,hg⟩ => (uniq x p hp g).mpr ((uniq y q hq g).mp hg),
    fun hg => ⟨x,p,hp,hg⟩⟩

/-- Every term in a square really is an unmarked forest. -/
theorem forest_of_mem {G : Graph} {S A : Bundle} (ha : A ∈ forestsFor G S) :
    (fromEdgeSet (A : Set Link)).IsAcyclic := by
  obtain ⟨hsub,hcy⟩ := mem_filter.mp ha
  have del := ((oneCycle_iff (m := leftMark) (Set.mem_insert _ _)).mp hcy).2
    leftMark (Set.mem_insert _ _)
  apply del.anti
  intro x y h
  have hxy := (mem_edgeSet _).mpr h
  rw [edgeSet_fromEdgeSet] at hxy
  have hmem := (mem_sdiff.mp (mem_powerset.mp hsub hxy.1)).2
  apply deleteEdges_adj.mpr
  refine ⟨?_, fun he => hmem (mem_insert.mpr (.inl he))⟩
  exact fromEdgeSet_mono (show (A : Set Link) ⊆ insert leftMark
    (insert rightMark (A : Set Link)) from fun _ hg =>
      Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ hg)) h

def scalarSquares (G : Graph) (c : Bundle → Bundle → ℝ) : EdgePoly :=
  ∑ S ∈ (ordinarySet G).powerset, edgeWeight S *
    (∑ A ∈ forestsFor G S, C (c S A) * edgeWeight (A \ S)) ^ 2

theorem scalar_eq_vector (G : Graph) (c : Bundle → Bundle → ℝ) :
    scalarSquares G c = vectorSquares G c := by
  unfold scalarSquares vectorSquares
  apply sum_congr rfl
  intro S _
  apply congrArg (edgeWeight S * ·)
  rw [sq,sum_mul]
  apply sum_congr rfl
  intro A _
  rw [mul_sum]
  apply sum_congr rfl
  intro B _
  rw [Real.inner_apply,map_mul]
  ac_rfl

theorem no_scalar_polynomial {G : Graph} (h : witness ≤ G) (c : Bundle → Bundle → ℝ) :
    difference G ≠ scalarSquares G c :=
  (scalar_eq_vector G c).symm ▸ no_vector_polynomial h c

abbrev Sign := {x : ℝ // x = -1 ∨ x = 1}

/-- Equation (1), with signs depending only on the selection and cycle. -/
def wagner (G : Graph) (c : Bundle → Bundle → Sign) : EdgePoly :=
  ∑ S ∈ (ordinarySet G).powerset, edgeWeight S *
    (∑ A ∈ forestsFor G S, C (c S (cycleOf A)).val * edgeWeight (A \ S)) ^ 2

theorem no_wagner {G : Graph} (h : witness ≤ G) (c : Bundle → Bundle → Sign) :
    difference G ≠ wagner G c :=
  no_scalar_polynomial h (fun S A => (c S (cycleOf A)).val)

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The unexpanded expression at real edge weights. -/
def normSquares (G : Graph) (v : Bundle → Bundle → V) (w : Link → ℝ) : ℝ :=
  ∑ S ∈ (ordinarySet G).powerset, (∏ g ∈ S, w g) *
    ‖∑ A ∈ forestsFor G S, (∏ g ∈ A \ S, w g) • v S A‖ ^ 2

theorem eval_vectorSquares (G : Graph) (v : Bundle → Bundle → V) (w : Link → ℝ) :
    eval w (vectorSquares G v) = normSquares G v w := by
  simp only [normSquares,vectorSquares,edgeWeight,map_sum,map_mul,map_prod,eval_X,eval_C]
  apply sum_congr rfl
  intro S _
  apply congrArg ((∏ g ∈ S, w g) * ·)
  rw [← real_inner_self_eq_norm_sq,sum_inner]
  apply sum_congr rfl
  intro A _
  rw [inner_sum]
  apply sum_congr rfl
  intro B _
  rw [real_inner_smul_left,real_inner_smul_right]
  ac_rfl

/-- The obstruction survives restriction to any Cartesian product of infinite
sets of allowed real weights. The counterexample may depend on the labels. -/
theorem failure_in_box {G : Graph} (h : witness ≤ G) (v : Bundle → Bundle → V)
    (s : Link → Set ℝ) (hs : ∀ g, (s g).Infinite) :
    ∃ w : Link → ℝ, (∀ g, w g ∈ s g) ∧ eval w (difference G) ≠ normSquares G v w := by
  by_contra! hn
  apply no_vector_polynomial h v
  apply MvPolynomial.funext_set s hs
  intro w hw
  rw [eval_vectorSquares]
  exact hn w (fun g => hw g (Set.mem_univ _))

theorem positive_failure {G : Graph} (h : witness ≤ G) (v : Bundle → Bundle → V) :
    ∃ w : Link → ℝ, (∀ g, 0 < w g) ∧ eval w (difference G) ≠ normSquares G v w :=
  failure_in_box h v (fun _ => Set.Ioi 0) (fun _ => Set.Ioi_infinite _)

/-- Theorem 1. The witness and its markers are fixed independently of all
coefficient choices. The last assertion uses genuine squared norms. -/
theorem eight_vertex (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] :
    Fintype.card Vertex = 8 ∧ witness.edgeFinset.card = 18 ∧
    leftMark ∈ witness.edgeFinset ∧ rightMark ∈ witness.edgeFinset ∧
    (∀ x : Vertex, x ∈ leftMark → x ∉ rightMark) ∧
    (∀ c, difference witness ≠ wagner witness c) ∧
    (∀ v : Bundle → Bundle → V, difference witness ≠ vectorSquares witness v) ∧
    ∀ v : Bundle → Bundle → V, ∃ w : Link → ℝ, (∀ g, 0 < w g) ∧
      eval w (difference witness) ≠ normSquares witness v w := by
  obtain ⟨hv,he,hl,hr,_,_,hd⟩ := witness_data
  exact ⟨hv,he,hl,hr,hd,no_wagner le_rfl,no_vector_polynomial le_rfl,positive_failure le_rfl⟩

theorem complete_eight (v : Bundle → Bundle → V) :
    difference (⊤ : Graph) ≠ vectorSquares ⊤ v := no_vector_polynomial le_top v

#print axioms witness_words
#print axioms forest_of_mem
#print axioms cycleOf_spec
#print axioms no_scalar_polynomial
#print axioms no_wagner
#print axioms failure_in_box
#print axioms eight_vertex
#print axioms complete_eight
end
end ForestSquares.Direct
