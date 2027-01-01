import ForestEncoding

/-! Restrict the spanning forest polynomial of any supergraph to the witness. -/
namespace ForestSquares.Direct
open SimpleGraph Finset MvPolynomial
noncomputable section
open scoped Classical

/-- The sum over all acyclic edge subsets, including the empty subset. -/
def spanning (G : Graph) : EdgePoly :=
  ∑ A ∈ G.edgeFinset.powerset.filter (fun A : Bundle => (fromEdgeSet (A : Set Link)).IsAcyclic),
    edgeWeight A

def difference (G : Graph) : EdgePoly :=
  let F := spanning G
  pderiv leftMark F * pderiv rightMark F - F * pderiv leftMark (pderiv rightMark F)

theorem sum_decode {n : ℕ} (hn : n ≤ 18) {E : Bundle} (h : firstEdges n ⊆ E)
    (p : Bundle → Poly) (hz : ∀ A ∈ E.powerset, ¬A ⊆ firstEdges n → p A = 0) :
    ∑ A ∈ E.powerset, p A = ∑ a ∈ range (2^n), p (decode a) := by
  rw [← sum_subset (powerset_mono.mpr h) (fun A hA hn => hz A hA (mt mem_powerset.mpr hn)),
    ← all_subsets hn,sum_image (decode_inj hn)]

theorem split_range (n : ℕ) (p : ℕ → Poly) :
    ∑ a ∈ range (2^(n+1)), p a =
      ∑ a ∈ range (2^n), (p a + p (a ||| 2^n)) := by
  rw [pow_succ, mul_two, sum_range_add, sum_add_distrib]
  congr 1
  exact sum_congr rfl fun a ha => by rw [Nat.or_two_pow_eq_add_of_lt (mem_range.mp ha),add_comm]

theorem weight_mark {a n : ℕ} (h : a < 2^n) :
    weight (a ||| 2^n) = weight a * X n := by
  have he : powers (a ||| 2^n) = powers a + Finsupp.single n 1 := by
    ext i
    by_cases hi : n = i
    · subst i; simp [Nat.testBit_lt_two_pow h]
    · simp [hi]
  rw [weight,weight,he,monomial_add_single,pow_one]

/-- Split first on bit 17, then on bit 16, to recover the four sections
from the sum over every spanning forest. -/
theorem sum_all :
    (∑ a ∈ range (2^18), if (subgraphOf a).IsAcyclic then weight a else 0) =
    forestPolynomial := by
  rw [split_range 17,split_range 16]
  simp only [forestPolynomial,assemble,sectionF,sum_filter,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro a ha
  have h : a < 2^16 := mem_range.mp ha
  have h' : a < 2^17 := h.trans (by decide)
  have h'' : a ||| 2^16 < 2^17 := Nat.or_lt_two_pow h' (by decide)
  rw [weight_mark h'',weight_mark h',weight_mark h]
  simp only [show e = 2^16 from rfl, show f = 2^17 from rfl, Nat.or_zero,← Nat.or_assoc]
  simp only [mul_ite,mul_zero,mul_comm,mul_left_comm,mul_assoc]
  ac_rfl

theorem restrict_spanning {G : Graph} (h : witness ≤ G) :
    restrictPoly (spanning G) = forestPolynomial := by
  have sub : firstEdges 18 ⊆ G.edgeFinset := witness_edges ▸ edgeFinset_subset_edgeFinset.mpr h
  rw [spanning,sum_filter,map_sum, sum_decode le_rfl sub,← sum_all]
  · apply sum_congr rfl
    intro a ha
    rw [decode_coe (mem_range.mp ha),fromEdgeSet_edgeSet]
    split
    · exact restrict_weight (mem_range.mp ha)
    · exact map_zero _
  · intro A _ hn
    split
    · exact restrict_zero hn
    · exact map_zero _

theorem restrict_difference {G : Graph} (h : witness ≤ G) :
    restrictPoly (difference G) = rayleigh forestPolynomial := by
  simp only [difference, leftMark,rightMark,map_sub,map_mul,
    restrict_partial (show 16 < 18 by decide), restrict_partial (show 17 < 18 by decide),
    restrict_spanning h,rayleigh]

#print axioms restrict_difference
end
end ForestSquares.Direct
