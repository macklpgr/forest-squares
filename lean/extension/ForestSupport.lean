import ForestCycles
import ForestExtraction

/-! Identify the polynomial's two indexing families with graph predicates. -/
namespace ForestSquares.Direct
open SimpleGraph Finset
noncomputable section
open scoped Classical

private theorem fold_or (xs : List ℕ) (b i : ℕ) :
    (xs.foldl (· ||| ·) b).testBit i = true ↔
      b.testBit i = true ∨ ∃ k ∈ xs, k.testBit i = true := by
  induction xs generalizing b with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons, ih, Nat.testBit_or, Bool.or_eq_true]
    simp only [List.mem_cons]
    grind

def cycleBits (a : ℕ) :=
  ((bits a).filter fun k => forest (marked a - k)).foldl (· ||| ·) 0

theorem cycleBits_iff (a i : ℕ) :
    (cycleBits a).testBit i = true ↔ i < 18 ∧ a.testBit i = true ∧
      ((subgraphOf (marked a)).deleteEdges {edgeAt i}).IsAcyclic := by
  rw [cycleBits,fold_or]
  simp only [Nat.zero_testBit, Bool.false_eq_true, false_or, List.mem_filter, bits_iff]
  constructor
  · rintro ⟨_,⟨⟨j,hj,hb,rfl⟩,hf⟩,hi⟩
    rw [Nat.testBit_two_pow, decide_eq_true_eq] at hi
    subst j
    rw [← delete_bit hj ((marked_bit a i).mpr (.inl hb))]
    exact ⟨hj,hb,(forest_iff _).mp hf⟩
  · rintro ⟨hi,hb,hf⟩
    rw [← delete_bit hi ((marked_bit a i).mpr (.inl hb))] at hf
    exact ⟨2^i,⟨⟨i,hi,hb,rfl⟩,(forest_iff _).mpr hf⟩,Nat.testBit_two_pow_self⟩

theorem support_iff (a c : ℕ) :
    support a = some c ↔ ¬(subgraphOf (marked a)).IsAcyclic ∧
      (subgraphOf (a ||| f)).IsAcyclic ∧ (subgraphOf (a ||| e)).IsAcyclic ∧
      cycleBits a = c := by
  change (if forest (a ||| e) && forest (a ||| f) && !forest (marked a)
    then some (cycleBits a) else none) = some c ↔ _
  simp only [← forest_iff, Bool.and_eq_true, Bool.not_eq_true', Bool.not_eq_true]
  split <;> simp_all
  grind

theorem selected_subset {a s : ℕ} (hs : s < e) (h : Admissible s a) : Submask s a := by
  intro i hi
  have hil := low_bit hs hi
  have hi' : i < 18 := by omega
  obtain ⟨_,p,_,inc,_⟩ := h
  have hm := inc (edgeAt i) (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
    ((edgeAt_mem hi' s).mpr hi)))
  have hb := (edgeAt_mem hi' _).mp (p.edges_subset_edgeSet hm)
  rcases (marked_bit a i).mp hb with ha | he | hf
  · exact ha
  · omega
  · omega

def family (s : ℕ) := (range e).filter fun a => Admissible s a

/-- On ordinary selections the unique-cycle definition and the executable
support test pick out exactly the same set of forests. -/
theorem family_eq {s : ℕ} (hs : s < e) : family s = allowed s := by
  ext a
  simp only [family,allowed,mem_filter,mem_range]
  refine and_congr_right fun ha => ?_
  constructor
  · intro h
    have sub := selected_subset hs h
    obtain ⟨hn,hf,he,del⟩ := (admissible_iff ha).mp h
    refine ⟨sub,cycleBits a,(support_iff ..).mpr ⟨hn,hf,he,rfl⟩,?_⟩
    intro i hi
    have hi' : i < 18 := lt_trans (low_bit hs hi) (by decide)
    exact (cycleBits_iff ..).mpr ⟨hi',sub i hi,del _ ((edgeAt_mem hi' s).mpr hi)⟩
  · rintro ⟨_,c,hc,hsub⟩
    obtain ⟨hn,hf,he,rfl⟩ := (support_iff ..).mp hc
    refine (admissible_iff ha).mpr ⟨hn,hf,he,?_⟩
    intro g hg
    obtain ⟨i,_,hi,rfl⟩ := (edge_iff s g).mp hg
    exact ((cycleBits_iff a i).mp (hsub i hi)).2.2

/-- The ordinary forest polynomial in each marked section. -/
def sectionF (m : ℕ) : Poly :=
  ∑ a ∈ (range e).filter (fun a => (subgraphOf (a ||| m)).IsAcyclic), weight a

def forestPolynomial := assemble (sectionF 0) (sectionF e) (sectionF f) (sectionF (e ||| f))

theorem section_eq (m : ℕ) : sectionF m = part fun a => forest (a ||| m) := by
  unfold sectionF part
  apply sum_congr _ (fun _ _ => rfl)
  ext a
  simp only [mem_filter,forest_iff]

theorem forestPolynomial_eq : forestPolynomial = scanF := by
  simp only [forestPolynomial,section_eq,Nat.or_zero,← Nat.or_assoc,scanF]

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem no_gram (v : ℕ → ℕ → V) :
    rayleigh forestPolynomial ≠ gram family v := by
  rw [forestPolynomial_eq]
  apply ne_of_ne_of_eq (no_gram_scan v)
  unfold gram
  apply sum_congr rfl
  intro s hs
  rw [family_eq (mem_range.mp hs)]

#print axioms family_eq
#print axioms no_gram
end
end ForestSquares.Direct
