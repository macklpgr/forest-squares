import ForestRestriction

/-! Restrict the supported squares, retaining arbitrary labels on whole forests. -/
namespace ForestSquares.Direct
open SimpleGraph Finset MvPolynomial
noncomputable section
open scoped Classical

def augmented (A : Bundle) : Graph :=
  fromEdgeSet (insert leftMark (insert rightMark (A : Set Link)))

def OnCycle (S A : Bundle) : Prop :=
  OneCycle (augmented A) (insert leftMark (insert rightMark (S : Set Link)))

/-- The family 𝒜(S) in the proposed identity. -/
def forestsFor (G : Graph) (S : Bundle) :=
  (ordinarySet G).powerset.filter (OnCycle S)

theorem marked_edges (a : ℕ) : (subgraphOf (marked a)).edgeSet =
    insert leftMark (insert rightMark (subgraphOf a).edgeSet) := by
  ext g
  simp only [edge_iff,Set.mem_insert_iff,marked_bit,leftMark,rightMark]
  constructor
  · rintro ⟨i,hi,h,rfl⟩
    rcases h with h | rfl | rfl
    · exact .inr (.inr ⟨i,hi,h,rfl⟩)
    · exact .inl rfl
    · exact .inr (.inl rfl)
  · rintro (rfl | rfl | ⟨i,hi,h,rfl⟩)
    · exact ⟨16,by decide,.inr (.inl rfl),rfl⟩
    · exact ⟨17,by decide,.inr (.inr rfl),rfl⟩
    · exact ⟨i,hi,.inl h,rfl⟩

theorem ordinary_bound {a : ℕ} (ha : a < e) : a < 2^18 := ha.trans (by decide)

theorem onCycle_iff {a s : ℕ} (ha : a < e) (hs : s < e) :
    OnCycle (decode s) (decode a) ↔ Admissible s a := by
  rw [OnCycle,augmented,decode_coe (ordinary_bound ha),decode_coe (ordinary_bound hs),
    ← marked_edges,fromEdgeSet_edgeSet,Admissible,leftMark,rightMark]

theorem ordinary_sub {G : Graph} (h : witness ≤ G) : firstEdges 16 ⊆ ordinarySet G := by
  rw [← ordinary_edges]
  exact sdiff_subset_sdiff (edgeFinset_subset_edgeFinset.mpr h) (Subset.refl _)

theorem keep_ordinary {G : Graph} {A : Bundle} (h : A ⊆ ordinarySet G)
    (h' : A ⊆ firstEdges 18) : A ⊆ firstEdges 16 := by
  rw [← ordinary_edges]
  intro g hg
  exact mem_sdiff.mpr ⟨witness_edges.symm ▸ h' hg,(mem_sdiff.mp (h hg)).2⟩

/-- Once the selection survives, an extra edge of A cannot be removed by
subtracting the selection. Its variable still occurs in the inner weight. -/
theorem vanish {G : Graph} {A S : Bundle} (ha : A ⊆ ordinarySet G)
    (hs : S ⊆ firstEdges 18) (hn : ¬A ⊆ firstEdges 16) :
    restrictPoly (edgeWeight (A \ S)) = 0 := by
  apply restrict_zero
  intro h
  apply hn
  apply keep_ordinary ha
  intro g hg
  by_cases he : g ∈ S
  · exact hs he
  · exact h (mem_sdiff.mpr ⟨hg,he⟩)

theorem restrict_diff_weight {s a : ℕ} (hs : s < e) (ha : a ∈ family s) :
    restrictPoly (edgeWeight (decode a \ decode s)) = monomial (powers a - powers s) 1 := by
  obtain ⟨hb,hc⟩ := mem_filter.mp ha
  have sub := selected_subset hs hc
  have hsub : decode s ⊆ decode a :=
    image_mono edgeAt fun i hi => (bit_mem ..).mpr (sub i ((bit_mem ..).mp hi))
  have le : powers s ≤ powers a := by
    intro i
    rw [powers_apply,powers_apply]
    cases h : s.testBit i
    · exact Nat.zero_le _
    · rw [sub i h]
  have hw : weight s ≠ 0 := by simp [weight]
  apply mul_right_cancel₀ hw
  rw [← restrict_weight (ordinary_bound hs), ← map_mul]
  have prod : edgeWeight (decode a \ decode s) * edgeWeight (decode s) = edgeWeight (decode a) :=
    prod_sdiff hsub
  rw [prod,restrict_weight (ordinary_bound (mem_range.mp hb)),
    restrict_weight (ordinary_bound hs),weight,weight,monomial_mul_monomial,
    tsub_add_cancel_of_le le,one_mul]

theorem sum_forests {G : Graph} (h : witness ≤ G) {s : ℕ} (hs : s < e)
    (p : Bundle → Poly)
    (hz : ∀ A, restrictPoly (edgeWeight (A \ decode s)) = 0 → p A = 0) :
    ∑ A ∈ forestsFor G (decode s), p A = ∑ a ∈ family s, p (decode a) := by
  rw [forestsFor,sum_filter,sum_decode (by decide : 16 ≤ 18) (ordinary_sub h),family,sum_filter]
  · apply sum_congr rfl
    intro a ha
    rw [onCycle_iff (mem_range.mp ha) hs]
  · intro A hA hn
    split
    · exact hz _ (vanish (mem_powerset.mp hA) (decode_sub (ordinary_bound hs)) hn)
    · rfl

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Formal squared norms by bilinear expansion, indexed by undirected edge sets. -/
def vectorSquares (G : Graph) (v : Bundle → Bundle → V) : EdgePoly :=
  ∑ S ∈ (ordinarySet G).powerset, edgeWeight S *
    ∑ A ∈ forestsFor G S, ∑ B ∈ forestsFor G S,
      C (inner ℝ (v S A) (v S B)) * edgeWeight (A \ S) * edgeWeight (B \ S)

theorem restrict_squares {G : Graph} (h : witness ≤ G) (v : Bundle → Bundle → V) :
    restrictPoly (vectorSquares G v) = gram family (fun s a => v (decode s) (decode a)) := by
  simp only [vectorSquares,map_sum,map_mul,restrict_C]
  rw [sum_decode (by decide : 16 ≤ 18) (ordinary_sub h),gram]
  · apply sum_congr rfl
    intro s hs
    have hse : s < e := mem_range.mp hs
    rw [restrict_weight (ordinary_bound hse),sum_forests h hse]
    · apply congrArg (weight s * ·)
      apply sum_congr rfl
      intro a ha
      rw [sum_forests h hse,restrict_diff_weight hse ha]
      · exact sum_congr rfl fun b hb => by rw [restrict_diff_weight hse hb]
      · intro B hz
        rw [hz,mul_zero]
    · intro A hz
      apply sum_eq_zero
      intro B _
      rw [hz,mul_zero,zero_mul]
  · intro S hS hn
    have hz := restrict_zero (fun h' => hn (keep_ordinary (mem_powerset.mp hS) h'))
    rw [hz,zero_mul]

/-- Any supergraph on the same vertices, with the same markers, also fails. -/
theorem no_vector_polynomial {G : Graph} (h : witness ≤ G) (v : Bundle → Bundle → V) :
    difference G ≠ vectorSquares G v := by
  intro he
  have eq := congrArg restrictPoly he
  rw [restrict_difference h,restrict_squares h] at eq
  exact no_gram _ eq

#print axioms no_vector_polynomial
end
end ForestSquares.Direct
