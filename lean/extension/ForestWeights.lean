import ForestTheorem
import Mathlib.Combinatorics.Nullstellensatz

/-! Two refinements for numerical weights. Three values per edge suffice to
test a fixed vector assignment. For signs there is also a single positive
integer assignment which defeats every signing at once. -/
namespace ForestSquares.Direct
open Finset MvPolynomial
noncomputable section
open scoped Classical

private theorem edge_degree (g : Link) (A : Bundle) :
    (edgeWeight A).degreeOf g ≤ if g ∈ A then 1 else 0 := by
  apply (degreeOf_prod_le g A _).trans
  simp [degreeOf_X]

private theorem sum_degree {ι : Type*} (g : Link) (s : Finset ι) (p : ι → EdgePoly)
    (d : ℕ) (h : ∀ a ∈ s, (p a).degreeOf g ≤ d) :
    (∑ a ∈ s, p a).degreeOf g ≤ d :=
  (degreeOf_sum_le ..).trans (Finset.sup_le_iff.mpr h)

private theorem derivative_degree (g m : Link) (p : EdgePoly) :
    (pderiv m p).degreeOf g ≤ p.degreeOf g := by
  apply degreeOf_le_iff.mpr
  intro a ha
  have hb : a + Finsupp.single m 1 ∈ p.support := by
    rw [MvPolynomial.mem_support_iff] at ha ⊢
    rw [coeff_pderiv] at ha
    exact left_ne_zero_of_mul ha
  have le := monomial_le_degreeOf g hb
  rw [add_apply] at le
  exact le_trans (Nat.le_add_right ..) le

theorem difference_degree (G : Graph) (g : Link) : (difference G).degreeOf g ≤ 2 := by
  have hf : (spanning G).degreeOf g ≤ 1 := by
    apply sum_degree
    intro A _
    exact (edge_degree g A).trans (by split <;> decide)
  apply (degreeOf_sub_le ..).trans
  apply max_le
  · exact (degreeOf_mul_le ..).trans (Nat.add_le_add
      ((derivative_degree ..).trans hf) ((derivative_degree ..).trans hf))
  · exact (degreeOf_mul_le ..).trans (Nat.add_le_add hf
      ((derivative_degree ..).trans ((derivative_degree ..).trans hf)))

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem vector_degree (G : Graph) (v : Bundle → Bundle → V) (g : Link) :
    (vectorSquares G v).degreeOf g ≤ 2 := by
  unfold vectorSquares
  simp only [mul_sum]
  apply sum_degree
  intro S _
  apply sum_degree
  intro A _
  apply sum_degree
  intro B _
  refine (degreeOf_mul_le ..).trans ((Nat.add_le_add (edge_degree g S)
    ((degreeOf_mul_le ..).trans (Nat.add_le_add
      ((degreeOf_C_mul_le ..).trans (edge_degree g (A \ S)))
      (edge_degree g (B \ S))))).trans ?_)
  by_cases hg : g ∈ S
  · simp [hg]
  · simp only [hg,↓reduceIte]
    split_ifs <;> decide

/-- Three arbitrary distinct choices per edge suffice. -/
theorem failure_on_grid {G : Graph} (h : witness ≤ G) (v : Bundle → Bundle → V)
    (s : Link → Finset ℝ) (hs : ∀ g, 2 < (s g).card) :
    ∃ w : Link → ℝ, (∀ g, w g ∈ s g) ∧ eval w (difference G) ≠ normSquares G v w := by
  by_contra! he
  apply sub_ne_zero.mpr (no_vector_polynomial h v)
  apply eq_zero_of_eval_zero_at_prod_finset _ s
  · intro g
    exact lt_of_le_of_lt ((degreeOf_sub_le ..).trans
      (max_le (difference_degree G g) (vector_degree G v g))) (hs g)
  · intro w hw
    rw [map_sub,eval_vectorSquares,he w hw,sub_self]

theorem three_weights {G : Graph} (h : witness ≤ G) (v : Bundle → Bundle → V) :
    ∃ w : Link → ℝ, (∀ g, w g ∈ ({1,2,3} : Finset ℝ)) ∧
      eval w (difference G) ≠ normSquares G v w :=
  failure_on_grid h v (fun _ => {1,2,3}) (by intro g; norm_num)

private theorem sign_finite : Finite Sign := by
  apply Finite.of_injective (fun x : Sign => decide (x.val = 1))
  intro x y he
  apply Subtype.ext
  have hx := x.property
  have hy := y.property
  simp only [decide_eq_decide] at he
  grind

/-- A single positive integral weighting rules out every signing. This
quantifier order uses the finiteness of the possible sign functions. -/
theorem simultaneous_signs {G : Graph} (h : witness ≤ G) :
    ∃ n : Link → ℕ, (∀ g, 0 < n g) ∧ ∀ c,
      eval (fun g => (n g : ℝ)) (difference G) ≠
        eval (fun g => (n g : ℝ)) (wagner G c) := by
  let : Finite Sign := sign_finite
  let : Fintype Sign := Fintype.ofFinite _
  let p : EdgePoly := ∏ c : Bundle → Bundle → Sign, (difference G - wagner G c)
  have hp : p ≠ 0 := prod_ne_zero_iff.mpr fun c _ => sub_ne_zero.mpr (no_wagner h c)
  let u : ℕ → ℝ := fun k => ((k + 1 : ℕ) : ℝ)
  have hu : Function.Injective u := by
    intro i j he
    exact Nat.succ.inj (Nat.cast_injective (R := ℝ) he)
  by_contra! hn
  apply hp
  apply MvPolynomial.funext_set (fun _ => Set.range u)
    (fun _ => Set.infinite_range_of_injective hu)
  intro w hw
  have cover : ∀ g, ∃ k, u k = w g := fun g => hw g (Set.mem_univ _)
  choose k hk using cover
  obtain ⟨c,hc⟩ := hn (fun g => k g + 1) (fun _ => Nat.succ_pos _)
  rw [map_zero]
  unfold p
  rw [map_prod]
  apply prod_eq_zero (mem_univ c)
  rw [map_sub,sub_eq_zero,← funext hk]
  exact hc

#print axioms failure_on_grid
#print axioms three_weights
#print axioms simultaneous_signs
end
end ForestSquares.Direct
