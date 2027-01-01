import ForestPolynomial

/-! The Gram expansion and its individual coefficients. -/
namespace ForestSquares.Direct
noncomputable section
open Finset MvPolynomial
open scoped Classical

def allowed (s : ℕ) : Finset ℕ :=
  (range e).filter fun a => Submask s a ∧ ∃ c, support a = some c ∧ Submask s c

def degreeOf (t : Term) :=
  powers t.s + (powers t.a - powers t.s) + (powers t.b - powers t.s)

theorem fits_degree {s a b : ℕ} (ha : Submask s a) (hb : Submask s b) (r d : ℕ) :
    Fits r d s a b ↔ target r d = degreeOf ⟨s,a,b⟩ := by
  rw [Finsupp.ext_iff]
  apply forall_congr'
  intro i
  simp only [fitsBit, target, degreeOf, add_apply, Finsupp.tsub_apply,
    powers_apply, two_mul]
  exact (and_iff_right fun h => ⟨ha i h, hb i h⟩).trans eq_comm

theorem common_iff (s c h : ℕ) :
    (s &&& c &&& h) = s ↔ Submask s c ∧ Submask s h := by
  constructor
  · intro he
    have H (i : ℕ) (hi : s.testBit i = true) :
        c.testBit i = true ∧ h.testBit i = true := by
      have q := congrArg (fun z : ℕ => z.testBit i) he
      simpa [Nat.testBit_and, hi] using q
    exact ⟨fun i hi => (H i hi).1, fun i hi => (H i hi).2⟩
  · rintro ⟨hc,hh⟩
    apply Nat.eq_of_testBit_eq
    intro i
    cases hi : s.testBit i
    · simp [Nat.testBit_and, hi]
    · simp [Nat.testBit_and, hi, hc i hi, hh i hi]

def pack (x : Σ _ : ℕ, ℕ × ℕ) : Term := ⟨x.1,x.2.1,x.2.2⟩

/-- One copy of each ordered triple (selection, first forest, second forest). -/
def triples (A : ℕ → Finset ℕ) :=
  ((range e).sigma fun s => A s ×ˢ A s).image pack

theorem triples_mem (A : ℕ → Finset ℕ) (s a b : ℕ) :
    Term.mk s a b ∈ triples A ↔ s < e ∧ a ∈ A s ∧ b ∈ A s := by
  rw [triples, mem_image]
  generalize e = n
  constructor
  · rintro ⟨⟨i,x,y⟩,hm,he⟩
    obtain ⟨rfl,rfl,rfl⟩ := Term.mk.inj he
    obtain ⟨h1,h2⟩ := mem_sigma.mp hm
    exact ⟨mem_range.mp h1, mem_product.mp h2⟩
  · intro hm
    exact ⟨⟨s,a,b⟩,mem_sigma.mpr ⟨mem_range.mpr hm.1, mem_product.mpr hm.2⟩,rfl⟩

theorem triples_sum {R : Type*} [AddCommMonoid R] (A : ℕ → Finset ℕ) (g : Term → R) :
    ∑ t ∈ triples A, g t =
      ∑ s ∈ range e, ∑ a ∈ A s, ∑ b ∈ A s, g ⟨s,a,b⟩ := by
  rw [triples, sum_image, sum_sigma]
  · exact sum_congr rfl fun _ _ => sum_product _ _ _
  · rintro ⟨i,x,y⟩ _ ⟨j,u,v⟩ _ he
    obtain ⟨rfl,rfl,rfl⟩ := Term.mk.inj he
    rfl

def contributing (r d : ℕ) :=
  (triples allowed).filter fun t => target r d = degreeOf t

theorem contributing_spec {r d : ℕ} (ok : valid r d = true) :
    SquareSupport r d (contributing r d) := by
  intro s a b
  simp only [contributing, mem_filter, triples_mem, allowed, mem_range, common_iff]
  constructor
  · rintro ⟨⟨_,⟨_,ha,c,hc,hsc⟩,_,hb,h,hh,hsh⟩,he⟩
    exact ⟨(fits_degree ha hb r d).mpr he,c,h,hc,hh,hsc,hsh⟩
  · rintro ⟨fit,c,h,hc,hh,hsc,hsh⟩
    obtain ⟨hs,ha,hb⟩ := fits_bounded ok fit
    have hsa : Submask s a := fun i hi => ((fit i).1 hi).1
    have hsb : Submask s b := fun i hi => ((fit i).1 hi).2
    exact ⟨⟨hs,⟨ha,hsa,c,hc,hsc⟩,hb,hsb,h,hh,hsh⟩,(fits_degree hsa hsb r d).mp fit⟩

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Bilinear expansion of the squared norms, with one outer selection weight. -/
def gram (A : ℕ → Finset ℕ) (v : ℕ → ℕ → V) : Poly :=
  ∑ s ∈ range e, weight s *
    ∑ a ∈ A s, ∑ b ∈ A s,
      C (inner ℝ (v s a) (v s b)) *
        monomial (powers a - powers s) 1 * monomial (powers b - powers s) 1

theorem gram_sum (A : ℕ → Finset ℕ) (v : ℕ → ℕ → V) :
    gram A v = ∑ t ∈ triples A, monomial (degreeOf t) (value v t) := by
  rw [triples_sum]
  simp only [gram, weight, mul_sum, degreeOf, value, C_mul_monomial,
    monomial_mul_monomial, mul_one, one_mul, add_assoc]

theorem gram_coeff (v : ℕ → ℕ → V) (r d : ℕ) :
    (gram allowed v).coeff (target r d) = ∑ t ∈ contributing r d, value v t := by
  rw [gram_sum, coeff_sum, contributing, sum_filter]
  simp only [coeff_monomial]

def scanF : Poly := assemble (part forest) (part fun a => forest (a ||| e))
  (part fun a => forest (a ||| f)) (part fun a => forest (a ||| e ||| f))

/-- Apply a single coefficient map to the polynomial equation for each
legal pair of masks. This supplies all three finite sets in Expansion. -/
theorem expansion_of_identity (v : ℕ → ℕ → V) (h : rayleigh scanF = gram allowed v) :
    Expansion v := by
  intro r d ok
  refine ⟨_,_,_,pairs_spec (fun a => forest (a ||| e)) (fun a => forest (a ||| f)) ok,
    pairs_spec forest (fun a => forest (a ||| e ||| f)) ok, contributing_spec ok, ?_⟩
  rw [scanF, rayleigh_parts] at h
  have eq := congrArg (fun p : Poly => p.coeff (target r d)) (sub_eq_iff_eq_add'.mp h)
  rw [AddMonoidAlgebra.coeff_add, add_apply, part_product, part_product, gram_coeff] at eq
  exact eq

theorem no_gram_scan (v : ℕ → ℕ → V) : rayleigh scanF ≠ gram allowed v :=
  fun h => no_expansion v (expansion_of_identity v h)

#print axioms expansion_of_identity
#print axioms no_gram_scan
end
end ForestSquares.Direct
