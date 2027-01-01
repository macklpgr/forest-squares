import ForestGraph

/-! Bit positions, undirected edges and deletion. -/
namespace ForestSquares.Direct
open SimpleGraph

def entry (i : ℕ) : Entry := indexed[i]?.getD (0,0,0)
def edgeAt (i : ℕ) := link (entry i)

theorem table : indexed = (List.range 18).map entry := by decide +kernel

theorem entry_bit {i : ℕ} (hi : i < 18) : (entry i).1 = 2^i := by
  have h : ∀ j : Fin 18, (entry j.val).1 = 2^j.val := by decide +kernel
  exact h ⟨i,hi⟩

theorem edge_inj {i j : ℕ} (hi : i < 18) (hj : j < 18) (h : edgeAt i = edgeAt j) :
    i = j := by
  have hu : ∀ x y : Fin 18, edgeAt x.val = edgeAt y.val → x.val = y.val := by decide +kernel
  exact hu ⟨i,hi⟩ ⟨j,hj⟩ h

theorem bit_and (i a : ℕ) : (2^i &&& a != 0) = true ↔ a.testBit i = true := by
  rw [bne_iff_ne]
  constructor
  · intro h
    by_contra! hn
    apply h
    apply Nat.eq_of_testBit_eq
    intro j
    by_cases he : i = j
    · subst j; simp [hn]
    · simp [he]
  · intro h he
    have q := congrArg (fun n : ℕ => n.testBit i) he
    simp [h] at q

theorem chosen_iff {a : ℕ} {t : Entry} :
    t ∈ chosen a ↔ ∃ i < 18, a.testBit i = true ∧ entry i = t := by
  rw [chosen, List.mem_filter,table,List.mem_map]
  constructor
  · rintro ⟨⟨i,hi,rfl⟩,hb⟩
    have h := List.mem_range.mp hi
    rw [entry_bit h, bit_and] at hb
    exact ⟨i,h,hb,rfl⟩
  · rintro ⟨i,hi,h,rfl⟩
    exact ⟨⟨i,List.mem_range.mpr hi,rfl⟩, by rw [entry_bit hi,bit_and]; exact h⟩

private theorem fold_edges (xs : List Entry) (G : Graph) (t : Sym2 Vertex)
    (hg : ∀ g ∈ xs, Good g) :
    t ∈ (xs.foldl extend G).edgeSet ↔ t ∈ G.edgeSet ∨ t ∈ xs.map link := by
  induction xs generalizing G with
  | nil => simp
  | cons g gs ih =>
    rw [List.foldl_cons, ih _ (fun x hx => hg x (List.mem_cons_of_mem _ hx)),
      extend_edges (hg g (by simp))]
    simp only [Set.mem_union, Set.mem_singleton_iff, List.map_cons, List.mem_cons, or_assoc]

theorem edge_iff (a : ℕ) (t : Sym2 Vertex) :
    t ∈ (subgraphOf a).edgeSet ↔ ∃ i < 18, a.testBit i = true ∧ edgeAt i = t := by
  rw [subgraphOf, fold_edges (chosen a) _ _ (fun g hg => indexed_good g (List.mem_filter.mp hg).1)]
  simp only [edgeSet_bot, Set.notMem_empty, false_or, List.mem_map, chosen_iff]
  constructor
  · rintro ⟨g,⟨i,hi,ha,rfl⟩,rfl⟩
    exact ⟨i,hi,ha,rfl⟩
  · rintro ⟨i,hi,ha,rfl⟩
    exact ⟨_,⟨i,hi,ha,rfl⟩,rfl⟩

theorem edgeAt_mem {i : ℕ} (hi : i < 18) (a : ℕ) :
    edgeAt i ∈ (subgraphOf a).edgeSet ↔ a.testBit i = true := by
  rw [edge_iff]
  constructor
  · rintro ⟨j,hj,h,he⟩
    rwa [← edge_inj hj hi he]
  · exact fun h => ⟨i,hi,h,rfl⟩

theorem bits_iff (a k : ℕ) :
    k ∈ bits a ↔ ∃ i < 18, a.testBit i = true ∧ 2^i = k := by
  change k ∈ (chosen a).map Prod.fst ↔ _
  simp only [List.mem_map,chosen_iff]
  constructor
  · rintro ⟨g,⟨i,hi,h,rfl⟩,rfl⟩
    exact ⟨i,hi,h,(entry_bit hi).symm⟩
  · rintro ⟨i,hi,h,rfl⟩
    exact ⟨_,⟨i,hi,h,rfl⟩,entry_bit hi⟩

theorem add_bits (a b : ℕ) : a + b = (a ||| b) + (a &&& b) := by
  induction b using Nat.div2Induction generalizing a with
  | ind b ih =>
    obtain rfl | h := Nat.eq_zero_or_pos b
    · simp
    have aux := ih h (a := a / 2)
    have hor := Nat.mod_add_div (a ||| b) 2
    have hand := Nat.mod_add_div (a &&& b) 2
    rw [Nat.or_mod_two, Nat.or_div_two] at hor
    have auxAnd : (a &&& b) % 2 = a % 2 &&& b % 2 := Nat.and_mod_two_pow (n := 1)
    rw [auxAnd, Nat.and_div_two] at hand
    obtain (ha|ha) := Nat.mod_two_eq_zero_or_one a <;>
      obtain (hb|hb) := Nat.mod_two_eq_zero_or_one b <;>
      simp [ha,hb] at hor hand <;> omega

theorem remove_bit {a i : ℕ} (h : a.testBit i = true) (j : ℕ) :
    (a - 2^i).testBit j = true ↔ a.testBit j = true ∧ j ≠ i := by
  have he : a - 2^i = a ^^^ 2^i := by
    have hz : ((a ^^^ 2^i) &&& 2^i) = 0 := by
      apply Nat.eq_of_testBit_eq
      intro k
      by_cases hk : i = k
      · subst k; simp [h]
      · simp [hk]
    have ho : ((a ^^^ 2^i) ||| 2^i) = a := by
      apply Nat.eq_of_testBit_eq
      intro k
      by_cases hk : i = k
      · subst k; simp [h]
      · simp [hk]
    have q := add_bits (a ^^^ 2^i) (2^i)
    rw [hz,ho] at q
    omega
  rw [he]
  by_cases hj : i = j
  · subst j; simp [h]
  · simp [hj,Ne.symm hj]

/-- Subtraction of a present bit implements deletion of its undirected edge. -/
theorem delete_bit {a i : ℕ} (hi : i < 18) (h : a.testBit i = true) :
    subgraphOf (a - 2^i) = (subgraphOf a).deleteEdges {edgeAt i} := by
  apply edgeSet_injective
  ext t
  rw [edgeSet_deleteEdges, Set.mem_sdiff, Set.mem_singleton_iff, edge_iff, edge_iff]
  constructor
  · rintro ⟨j,hj,hb,rfl⟩
    obtain ⟨ha,hne⟩ := (remove_bit h j).mp hb
    exact ⟨⟨j,hj,ha,rfl⟩,fun eq => hne (edge_inj hj hi eq)⟩
  · rintro ⟨⟨j,hj,hb,rfl⟩,hne⟩
    exact ⟨j,hj,(remove_bit h j).mpr ⟨hb,fun eq => hne (congrArg edgeAt eq)⟩,rfl⟩

end ForestSquares.Direct
