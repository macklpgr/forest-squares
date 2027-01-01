import Coefficients
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Tactic.Ring

/-! Formal differentiation and extraction of the two Rayleigh products. -/
namespace ForestSquares.Direct
open MvPolynomial Finset
noncomputable section

abbrev Poly := MvPolynomial ℕ ℝ

/-- The squarefree exponent vector of an edge mask, including any markers. -/
def powers (a : ℕ) : ℕ →₀ ℕ :=
  Finsupp.onFinset (range (a+1)) (fun i => (a.testBit i).toNat) (by
    intro i hi
    apply mem_range.mpr
    by_contra! h
    have h' : a < 2^i := lt_trans (show a < i by omega) Nat.lt_two_pow_self
    simp [Nat.testBit_lt_two_pow h'] at hi)

@[simp] theorem powers_apply (a i : ℕ) : powers a i = (a.testBit i).toNat := rfl

def weight (a : ℕ) : Poly := monomial (powers a) 1

/-- The four choices of marked subset give the four sections of F. -/
def part (P : ℕ → Bool) : Poly :=
  ∑ a ∈ (range e).filter (fun a => P a = true), weight a

def assemble (z x y t : Poly) : Poly :=
  z + X 16 * x + X 17 * y + X 16 * X 17 * t

def rayleigh (F : Poly) : Poly :=
  pderiv 16 F * pderiv 17 F - F * pderiv 16 (pderiv 17 F)

theorem part_deriv (P : ℕ → Bool) {i : ℕ} (hi : 16 ≤ i) :
    pderiv i (part P) = 0 := by
  unfold part
  rw [map_sum]
  apply sum_eq_zero
  intro a ha
  have h : a < 2^16 := mem_range.mp (mem_filter.mp ha).1
  have h' : a < 2^i := h.trans_le (Nat.pow_le_pow_right (by decide) hi)
  simp [weight, pderiv_monomial, Nat.testBit_lt_two_pow h']

/-- Differentiate before taking coefficients. Both marked variables cancel. -/
theorem rayleigh_parts (Z A B T : ℕ → Bool) :
    rayleigh (assemble (part Z) (part A) (part B) (part T)) =
      part A * part B - part Z * part T := by
  simp only [rayleigh, assemble, map_add, pderiv_mul, pderiv_X,
    part_deriv _ (le_refl 16), part_deriv _ (show 16 ≤ 17 by decide),
    mul_zero, add_zero, zero_add]
  norm_num
  ring

/-- Exponents of the coefficient (wᴿ)² wᴰ. -/
def target (r d : ℕ) := powers r + powers r + powers d

theorem fits_bounded {r d s a b : ℕ} (ok : valid r d = true) (h : Fits r d s a b) :
    s < e ∧ a < e ∧ b < e := by
  have small : (r ||| d) < e := of_decide_eq_true (Bool.and_eq_true_iff.mp ok).1
  have bit : ∀ r d s a b : Bool, fitsBit r d s a b →
      (s = true → (r || d) = true) ∧ (a = true → (r || d) = true) ∧
      (b = true → (r || d) = true) := by unfold fitsBit; decide
  have h' (i : ℕ) := bit _ _ _ _ _ (h i)
  simp only [← Nat.testBit_or] at h'
  exact ⟨lt_of_le_of_lt (Nat.le_of_testBit fun i => (h' i).1) small,
    lt_of_le_of_lt (Nat.le_of_testBit fun i => (h' i).2.1) small,
    lt_of_le_of_lt (Nat.le_of_testBit fun i => (h' i).2.2) small⟩

theorem fits_zero (r d a b : ℕ) :
    Fits r d 0 a b ↔ target r d = powers a + powers b := by
  rw [Finsupp.ext_iff]
  simp [Fits, fitsBit, target, two_mul]
  exact forall_congr' fun _ => eq_comm

def pairs (P Q : ℕ → Bool) (r d : ℕ) : Finset (ℕ × ℕ) :=
  (((range e).filter fun a => P a = true) ×ˢ
    ((range e).filter fun b => Q b = true)).filter fun p =>
      target r d = powers p.1 + powers p.2

theorem pairs_spec (P Q : ℕ → Bool) {r d : ℕ} (ok : valid r d = true) :
    ProductSupport r d (fun a b => P a && Q b) (pairs P Q r d) := by
  intro a b
  simp only [pairs, mem_filter, mem_product, mem_range, Bool.and_eq_true, ← fits_zero]
  exact ⟨fun ⟨⟨⟨_,ha⟩,_,hb⟩,h⟩ => ⟨h,ha,hb⟩,
    fun ⟨h,ha,hb⟩ => ⟨⟨⟨(fits_bounded ok h).2.1,ha⟩, (fits_bounded ok h).2.2,hb⟩,h⟩⟩

theorem part_product (P Q : ℕ → Bool) (r d : ℕ) :
    (part P * part Q).coeff (target r d) = ((pairs P Q r d).card : ℝ) := by
  unfold part
  rw [sum_mul]
  simp only [mul_sum, weight, monomial_mul_monomial,
    coeff_sum, coeff_monomial, one_mul]
  rw [← Finset.sum_product']
  unfold pairs
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]

end
end ForestSquares.Direct
