import ForestTheorem
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-! A coordinate version stated directly for polynomial squares with prescribed support. -/
namespace ForestSquares.Direct
open Finset MvPolynomial
noncomputable section
open scoped Classical

variable {ι : Type*} [Fintype ι]

/-- Any finite sum of scalar expansions is a single Euclidean expansion. -/
theorem coordinates (G : Graph) (c : ι → Bundle → Bundle → ℝ) :
    ∑ i, scalarSquares G (c i) =
      vectorSquares G (fun S A => (WithLp.toLp 2 (fun i => c i S A) : EuclideanSpace ℝ ι)) := by
  simp only [scalar_eq_vector,vectorSquares,PiLp.inner_apply,Real.inner_apply,
    map_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro S _
  rw [← mul_sum]
  apply congrArg (edgeWeight S * ·)
  rw [sum_comm]
  apply sum_congr rfl
  intro A _
  rw [sum_comm]
  apply sum_congr rfl
  intro B _
  simp only [sum_mul]

/-- For a fixed selection, the real linear span of its allowed monomials. -/
def prescribed (G : Graph) (S : Bundle) : Submodule ℝ EdgePoly :=
  Submodule.span ℝ ((fun A : Bundle => edgeWeight (A \ S)) '' (forestsFor G S : Set Bundle))

/-- No finite number of polynomial squares per selection suffices on Wagner's
support. Unused squares may be zero. -/
theorem no_supported_sos {G : Graph} (h : witness ≤ G) (q : ι → Bundle → EdgePoly)
    (hq : ∀ i, ∀ S ∈ (ordinarySet G).powerset, q i S ∈ prescribed G S) :
    difference G ≠ ∑ S ∈ (ordinarySet G).powerset, edgeWeight S * ∑ i, q i S ^ 2 := by
  have repr (i : ι) (S : Bundle) : ∃ c : Bundle → ℝ, S ∈ (ordinarySet G).powerset →
      ∑ A ∈ forestsFor G S, C (c A) * edgeWeight (A \ S) = q i S := by
    by_cases hs : S ∈ (ordinarySet G).powerset
    · obtain ⟨c,hc⟩ := (Submodule.mem_span_image_finset_iff_exists_fun' ℝ).mp (hq i S hs)
      exact ⟨c,fun _ => by simpa only [smul_eq_C_mul] using hc⟩
    · exact ⟨0,fun h' => (hs h').elim⟩
  choose c hc using repr
  intro he
  apply no_vector_polynomial h
    (fun S A => (WithLp.toLp 2 (fun i => c i S A) : EuclideanSpace ℝ ι))
  rw [← coordinates,he]
  unfold scalarSquares
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro S hs
  rw [← mul_sum]
  exact congrArg (edgeWeight S * ·) (sum_congr rfl fun i _ => by rw [hc i S hs])

#print axioms no_supported_sos
end
end ForestSquares.Direct
