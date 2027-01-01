import ForestSupport

/-! Replace masks by arbitrary subsets of the eighteen undirected edges. -/
namespace ForestSquares.Direct
open SimpleGraph Finset MvPolynomial
noncomputable section
open scoped Classical

abbrev Link := Sym2 Vertex
abbrev Bundle := Finset Link
abbrev EdgePoly := MvPolynomial Link ℝ

def firstEdges (n : ℕ) := (range n).image edgeAt
def decode (a : ℕ) := (powers a).support.image edgeAt
def witness : Graph := subgraphOf (2^18 - 1)
def leftMark : Link := edgeAt 16
def rightMark : Link := edgeAt 17

theorem bit_mem (a i : ℕ) : i ∈ (powers a).support ↔ a.testBit i = true := by
  simp [Finsupp.mem_support_iff]

theorem bit_bound {a n i : ℕ} (ha : a < 2^n) (hb : a.testBit i = true) : i < n := by
  by_contra! hn
  have := Nat.testBit_lt_two_pow (ha.trans_le (Nat.pow_le_pow_right (by decide) hn))
  exact Bool.noConfusion (hb.symm.trans this)

theorem decode_sub {a n : ℕ} (ha : a < 2^n) : decode a ⊆ firstEdges n :=
  image_mono edgeAt fun i hi => mem_range.mpr (bit_bound ha ((bit_mem a i).mp hi))

theorem decode_coe {a : ℕ} (ha : a < 2^18) : (decode a : Set Link) = (subgraphOf a).edgeSet := by
  ext g
  simp only [mem_coe,decode,mem_image,bit_mem,edge_iff]
  exact ⟨fun ⟨i,h,he⟩ => ⟨i,bit_bound ha h,h,he⟩,fun ⟨i,_,h,he⟩ => ⟨i,h,he⟩⟩

theorem edgeAt_inj {n : ℕ} (hn : n ≤ 18) : Set.InjOn edgeAt (range n) :=
  fun _ hi _ hj => edge_inj ((mem_range.mp hi).trans_le hn) ((mem_range.mp hj).trans_le hn)

theorem decode_inj {n : ℕ} (hn : n ≤ 18) :
    Set.InjOn decode (range (2^n)) := by
  intro a ha b hb he
  have lim := Nat.pow_le_pow_right (show 0 < 2 by decide) hn
  have la := (mem_range.mp ha).trans_le lim
  have lb := (mem_range.mp hb).trans_le lim
  have hg := congrArg (fun A : Bundle => (A : Set Link)) he
  change (decode a : Set Link) = (decode b : Set Link) at hg
  rw [decode_coe la,decode_coe lb] at hg
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 18
  · apply Bool.eq_iff_iff.mpr
    rw [← edgeAt_mem hi, ← edgeAt_mem hi, hg]
  · have hm := Nat.pow_le_pow_right (show 0 < 2 by decide) (le_of_not_gt hi)
    rw [Nat.testBit_lt_two_pow (la.trans_le hm),Nat.testBit_lt_two_pow (lb.trans_le hm)]

/-- The first n bits enumerate the powerset bijectively. Inclusion and the
cardinalities suffice for surjectivity because the edges are distinct. -/
theorem all_subsets {n : ℕ} (hn : n ≤ 18) :
    (range (2^n)).image decode = (firstEdges n).powerset := by
  apply eq_of_subset_of_card_le
  · intro A h
    obtain ⟨a,ha,rfl⟩ := mem_image.mp h
    exact mem_powerset.mpr (decode_sub (mem_range.mp ha))
  rw [card_powerset,card_image_of_injOn (decode_inj hn),firstEdges,
    card_image_of_injOn (edgeAt_inj hn),card_range,card_range]

theorem witness_edges : witness.edgeFinset = firstEdges 18 := by
  ext g
  rw [mem_edgeFinset,witness,edge_iff,firstEdges,mem_image]
  simp only [Nat.testBit_two_pow_sub_one,decide_eq_true_eq,mem_range,and_self_left]

theorem witness_data : Fintype.card Vertex = 8 ∧ witness.edgeFinset.card = 18 ∧
    leftMark ∈ witness.edgeFinset ∧ rightMark ∈ witness.edgeFinset ∧
    leftMark = s(0,1) ∧ rightMark = s(6,7) ∧
    ∀ x : Vertex, x ∈ leftMark → x ∉ rightMark := by
  rw [witness_edges,firstEdges,card_image_of_injOn (edgeAt_inj le_rfl),card_range]
  exact ⟨Fintype.card_fin _,rfl,mem_image.mpr ⟨16,by decide,rfl⟩,
    mem_image.mpr ⟨17,by decide,rfl⟩,by decide +kernel,by decide +kernel,by decide +kernel⟩

def ordinarySet (G : Graph) : Bundle := G.edgeFinset \ {leftMark,rightMark}

theorem ordinary_edges : ordinarySet witness = firstEdges 16 := by
  rw [ordinarySet,witness_edges]
  ext g
  simp only [mem_sdiff, firstEdges,mem_image,mem_range,mem_insert,mem_singleton,not_or,
    leftMark,rightMark]
  constructor
  · rintro ⟨⟨i,hi,rfl⟩,hne,hnf⟩
    exact ⟨i,by
      have : i ≠ 16 := fun h => hne (congrArg edgeAt h)
      have : i ≠ 17 := fun h => hnf (congrArg edgeAt h)
      omega,rfl⟩
  · rintro ⟨i,hi,rfl⟩
    have h : i < 18 := by omega
    exact ⟨⟨i,h,rfl⟩, fun he => (by omega : i ≠ 16) (edge_inj h (by decide) he),
      fun he => (by omega : i ≠ 17) (edge_inj h (by decide) he)⟩

/-- Specialize all edges outside the witness to zero. -/
def coord (g : Link) : Poly :=
  if h : ∃ i < 18, edgeAt i = g then X h.choose else 0

def restrictPoly : EdgePoly →+* Poly := eval₂Hom C coord

theorem restrict_X (g : Link) : restrictPoly (X g) = coord g := eval₂Hom_X' ..
theorem restrict_C (c : ℝ) : restrictPoly (C c) = C c := eval₂Hom_C ..

theorem coord_at {i : ℕ} (hi : i < 18) : coord (edgeAt i) = X i := by
  have h : ∃ j < 18, edgeAt j = edgeAt i := ⟨i,hi,rfl⟩
  rw [coord,dite_eq_left h,edge_inj h.choose_spec.1 hi h.choose_spec.2]

theorem coord_zero {g : Link} (hg : g ∉ firstEdges 18) : coord g = 0 := by
  unfold coord
  exact dite_eq_right fun ⟨i,hi,he⟩ => hg (mem_image.mpr ⟨i,mem_range.mpr hi,he⟩)

/-- Differentiation in a retained variable commutes with specialization. -/
theorem restrict_partial {i : ℕ} (hi : i < 18) (p : EdgePoly) :
    restrictPoly (pderiv (edgeAt i) p) = pderiv i (restrictPoly p) := by
  have gen (g : Link) : restrictPoly (pderiv (edgeAt i) (X g)) =
      pderiv i (restrictPoly (X g)) := by
    rw [restrict_X]
    by_cases hg : g ∈ firstEdges 18
    · obtain ⟨j,hj,rfl⟩ := mem_image.mp hg
      have hj' := mem_range.mp hj
      rw [coord_at hj']
      by_cases he : j = i
      · subst j; simp
      · rw [pderiv_X_of_ne (fun h => he (edge_inj hj' hi h)),pderiv_X_of_ne he,map_zero]
    · have hn : g ≠ edgeAt i := fun h => hg (mem_image.mpr ⟨i,mem_range.mpr hi,h.symm⟩)
      rw [coord_zero hg,pderiv_X_of_ne hn,map_zero,map_zero]
  induction p using MvPolynomial.induction_on with
  | C c => rw [pderiv_C, map_zero, restrict_C, pderiv_C]
  | add p q hp hq => rw [map_add,map_add,map_add,map_add,hp,hq]
  | mul_X p g hp => rw [pderiv_mul,map_add,map_mul,map_mul,map_mul,pderiv_mul,hp,gen]

def edgeWeight (A : Bundle) : EdgePoly := ∏ g ∈ A, X g

theorem restrict_weight {a : ℕ} (ha : a < 2^18) :
    restrictPoly (edgeWeight (decode a)) = weight a := by
  have hi {i} (h : i ∈ (powers a).support) := bit_bound ha ((bit_mem a i).mp h)
  rw [edgeWeight,map_prod,decode,prod_image,weight,← prod_X_pow_eq_monomial]
  · apply prod_congr rfl
    intro i h
    rw [restrict_X,coord_at (hi h),powers_apply,(bit_mem ..).mp h]
    exact (pow_one _).symm
  · exact fun _ h _ h' => edge_inj (hi h) (hi h')

theorem restrict_zero {A : Bundle} (h : ¬ A ⊆ firstEdges 18) :
    restrictPoly (edgeWeight A) = 0 := by
  obtain ⟨g,hg,hn⟩ := Finset.not_subset.mp h
  rw [edgeWeight,map_prod]
  exact prod_eq_zero hg ((restrict_X g).trans (coord_zero hn))

#print axioms witness_data
end
end ForestSquares.Direct
