import Obstruction
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith

/-!
Direct coefficient tests on the eight vertices. No contraction, suppression,
or identification of the labels of different forests is built into the model.
-/
namespace ForestSquares.Direct

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

abbrev Edge := Nat × Nat

-- Ordinary edges, from the least significant bit upwards.
def ordinary : List Edge :=
  [(0,2),(0,5),(0,6),(0,7),(1,2),(1,3),(1,7),(2,3),
   (2,4),(2,5),(2,6),(3,4),(4,5),(4,6),(4,7),(5,6)]

def e : Nat := 65536
def f : Nat := 131072
def allEdges := ordinary ++ [(0,1),(6,7)]

def label : List Edge → Nat → List (Nat × Edge)
  | [], _ => []
  | g :: gs, i => (i,g) :: label gs (2*i)

def indexed := label allEdges 1

def bits (a : Nat) := (indexed.filter fun g => g.1 &&& a != 0).map Prod.fst

-- Enumerate from the low bit, choosing each present bit independently.
def submasks : Nat → Nat → List Nat
  | 0, _ => [0]
  | n+1, d =>
    let xs := submasks n (d/2)
    if d % 2 = 1 then xs.map (2*·) ++ xs.map (fun x => 2*x+1)
    else xs.map (2*·)

def subsets (d : Nat) := submasks 16 d

def Submask (x d : Nat) : Prop :=
  ∀ i, x.testBit i = true → d.testBit i = true

private theorem submask_step (x d : Nat) :
    Submask x d ↔ (x % 2 = 1 → d % 2 = 1) ∧ Submask (x/2) (d/2) := by
  constructor
  · intro h
    exact ⟨by simpa only [Nat.testBit_zero, decide_eq_true_eq] using h 0,
      fun i => by simpa only [Nat.testBit_succ] using h (i+1)⟩
  · rintro ⟨h,hs⟩ (_ | i)
    · simpa only [Nat.testBit_zero, decide_eq_true_eq] using h
    · simpa only [Nat.testBit_succ] using hs i

theorem mem_submasks {n d x : Nat} (hd : d < 2^n) :
    x ∈ submasks n d ↔ Submask x d := by
  induction n generalizing x d with
  | zero =>
    rw [pow_zero] at hd
    have := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hd)
    subst d
    constructor
    · simp only [submasks, List.mem_singleton]
      rintro rfl i hi
      exact hi
    · intro h
      have := Nat.le_of_testBit h
      simp [submasks, Nat.eq_zero_of_le_zero this]
  | succ n ih =>
    rw [pow_succ] at hd
    have sm : d/2 < 2^n := by omega
    rw [submask_step, ← ih sm, submasks]
    split <;> simp only [List.mem_append, List.mem_map]
    · constructor
      · rintro (⟨a,ha,rfl⟩ | ⟨a,ha,rfl⟩) <;> exact ⟨by omega, by convert ha using 2; omega⟩
      · rintro ⟨_,hx⟩
        by_cases even : x % 2 = 0
        · exact Or.inl ⟨_,hx,by omega⟩
        · exact Or.inr ⟨_,hx,by omega⟩
    · constructor
      · rintro ⟨a,ha,rfl⟩
        exact ⟨by omega, by convert ha using 2; omega⟩
      · rintro ⟨h,hx⟩
        exact ⟨_,hx,by omega⟩

theorem submasks_nodup (n d : Nat) : (submasks n d).Nodup := by
  induction n generalizing d with
  | zero => simp [submasks]
  | succ n ih =>
    have he := (ih (d/2)).map (f := fun a => 2*a) (by intro a b h; dsimp at h; omega)
    rw [submasks]
    split
    · refine List.nodup_append.mpr ⟨he, (ih _).map (by intro a b h; dsimp at h; omega), ?_⟩
      intro a ha b hb
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp ha
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hb
      omega
    · exact he

-- A component is a colour. Reject precisely when adding an edge within one colour.
def scan : List (Nat × Edge) → List Nat → Bool
  | [], _ => true
  | (_,u,v) :: gs, colors =>
    let a := colors[u]?.getD 0
    let b := colors[v]?.getD 0
    a != b && scan gs (colors.map fun c => if c == a then b else c)

def forest (a : Nat) : Bool :=
  scan (indexed.filter fun g => g.1 &&& a != 0) [0,1,2,3,4,5,6,7]

-- For an eligible forest return the ordinary edges whose deletion breaks
-- the unique cycle through the two markers.
def support (a : Nat) : Option Nat :=
  let t := a ||| e ||| f
  if forest (a ||| e) && forest (a ||| f) && !forest t then
    some (((bits a).filter fun i => forest (t-i)).foldl (· ||| ·) 0)
  else none

structure Term where
  s : Nat
  a : Nat
  b : Nat
  deriving DecidableEq

structure Row where
  pos : Nat
  neg : Nat
  terms : List Term

def eligible (r d : Nat) : List (Nat × Nat) :=
  (subsets d).filterMap fun x => (support (r ||| x)).map (x, ·)

def productTerm (r d : Nat) (p : (Nat × Nat) × (Nat × Nat)) : Option Term :=
  let ((x,c),(y,h)) := p
  let s := x &&& y
  if (x ||| y) == d && (s &&& c &&& h) == s then
    some (Term.mk s (r ||| x) (r ||| y))
  else none

-- [w_R² w_D] for disjoint ordinary masks R and D. Each x is a submask
-- of d, so d ^^^ x is its complement inside d.
def row (r d : Nat) : Row :=
  let xs := subsets d
  let pos := xs.countP fun x => forest (r ||| x ||| e) && forest (r ||| (d ^^^ x) ||| f)
  let neg := xs.countP fun x => forest (r ||| x) && forest (r ||| (d ^^^ x) ||| e ||| f)
  let es := eligible r d
  let terms := (es ×ˢ es).filterMap (productTerm r d)
  ⟨pos, neg, terms⟩

def valid (r d : Nat) : Bool := (r ||| d) < e && (r &&& d) == 0

/-! Correctness of the product support. Bits record membership independently
for each edge. The two inner monomials omit the common selection. -/

def fitsBit (r d s a b : Bool) : Prop :=
  (s = true → a = true ∧ b = true) ∧
  s.toNat + (a.toNat - s.toNat) + (b.toNat - s.toNat) = 2*r.toNat + d.toNat

def Fits (r d s a b : Nat) : Prop :=
  ∀ i, fitsBit (r.testBit i) (d.testBit i) (s.testBit i) (a.testBit i) (b.testBit i)

private theorem forward_bit : ∀ r d x y : Bool, (r && d) = false → (x || y) = d →
    fitsBit r d (x && y) (r || x) (r || y) := by
  unfold fitsBit
  decide +kernel

private theorem backward_bit : ∀ r d s a b : Bool, (r && d) = false → fitsBit r d s a b →
    (r || (a && d)) = a ∧ (r || (b && d)) = b ∧
    ((a && d) || (b && d)) = d ∧ ((a && d) && (b && d)) = s := by
  unfold fitsBit
  decide +kernel

variable {r d x y s a b c h : Nat}

private theorem disjoint_bit (ok : valid r d = true) (i : Nat) :
    (r.testBit i && d.testBit i) = false := by
  simp only [valid, Bool.and_eq_true, beq_iff_eq] at ok
  rw [← Nat.testBit_and, ok.2, Nat.zero_testBit]

private theorem mem_subsets (ok : valid r d = true) :
    x ∈ subsets d ↔ Submask x d := by
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at ok
  exact mem_submasks (lt_of_le_of_lt Nat.right_le_or ok.1)

private theorem mem_eligible (ok : valid r d = true) :
    (x,c) ∈ eligible r d ↔ Submask x d ∧ support (r ||| x) = some c := by
  simp [eligible, List.mem_filterMap, mem_subsets ok]

private theorem product_eq :
    productTerm r d ((x,c),(y,h)) = some ⟨s,a,b⟩ ↔
    ((x ||| y) = d ∧ ((x &&& y) &&& c &&& h) = (x &&& y)) ∧
    ((x &&& y) = s ∧ (r ||| x) = a ∧ (r ||| y) = b) := by
  simp [productTerm]

/-- Exactly the eligible ordered pairs with the required monomial, for any
legal masks. The two support witnesses are ordinary cycle masks. -/
theorem mem_terms (ok : valid r d = true) :
    Term.mk s a b ∈ (row r d).terms ↔
    Fits r d s a b ∧ ∃ c h, support a = some c ∧ support b = some h ∧ (s &&& c &&& h) = s := by
  change _ ∈ List.filterMap _ _ ↔ _
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨⟨⟨x,c⟩,⟨y,h⟩⟩, mem, term⟩
    obtain ⟨⟨_,hc⟩,_,hh⟩ := (List.mem_product.trans
      (and_congr (mem_eligible ok) (mem_eligible ok))).mp mem
    obtain ⟨⟨cover,sel⟩,rfl,rfl,rfl⟩ := product_eq.mp term
    refine ⟨fun i => ?_,c,h,hc,hh,sel⟩
    rw [Nat.testBit_and, Nat.testBit_or, Nat.testBit_or]
    apply forward_bit _ _ _ _ (disjoint_bit ok i)
    rw [← Nat.testBit_or, cover]
  · rintro ⟨fit,c,h,hc,hh,sel⟩
    have H := fun i => backward_bit _ _ _ _ _ (disjoint_bit ok i) (fit i)
    have ha : (r ||| (a &&& d)) = a := Nat.eq_of_testBit_eq fun i => by
      rw [Nat.testBit_or, Nat.testBit_and]; exact (H i).1
    have hb : (r ||| (b &&& d)) = b := Nat.eq_of_testBit_eq fun i => by
      rw [Nat.testBit_or, Nat.testBit_and]; exact (H i).2.1
    have hd : ((a &&& d) ||| (b &&& d)) = d := Nat.eq_of_testBit_eq fun i => by
      simp only [Nat.testBit_or, Nat.testBit_and]; exact (H i).2.2.1
    have hs : ((a &&& d) &&& (b &&& d)) = s := Nat.eq_of_testBit_eq fun i => by
      simp only [Nat.testBit_and]; exact (H i).2.2.2
    have sub (z : Nat) : Submask (z &&& d) d := fun i hi => by
      rw [Nat.testBit_and, Bool.and_eq_true] at hi
      exact hi.2
    refine ⟨((a &&& d,c),(b &&& d,h)), List.mem_product.mpr ⟨?_,?_⟩,
      product_eq.mpr ⟨⟨hd,by rw [hs,sel]⟩,hs,ha,hb⟩⟩
    · exact (mem_eligible ok).mpr ⟨sub _,by rw [ha,hc]⟩
    · exact (mem_eligible ok).mpr ⟨sub _,by rw [hb,hh]⟩

private theorem recover (ok : valid r d = true) (mem : (x,c) ∈ eligible r d)
    (eq : (r ||| x) = a) : (x,c) = (a &&& d, (support a).getD 0) := by
  obtain ⟨sub, hc⟩ := (mem_eligible ok).mp mem
  subst a
  rw [hc, Nat.and_or_distrib_right]
  have zero := (beq_iff_eq.mp (Bool.and_eq_true_iff.mp ok).2)
  rw [zero, Nat.zero_or]
  have eqx : (x &&& d) = x := Nat.eq_of_testBit_eq fun i => by
    rw [Nat.testBit_and]
    cases hi : x.testBit i
    · rfl
    · rw [sub i hi]; rfl
  rw [eqx]
  rfl

theorem terms_nodup (ok : valid r d = true) : (row r d).terms.Nodup := by
  have he : (eligible r d).Nodup := by
    apply List.Nodup.filterMap _ (submasks_nodup 16 d)
    rintro u w ⟨z,k⟩ hu hw
    simp [Option.mem_def] at hu hw
    exact hu.2.trans hw.2.symm
  change List.Pairwise (· ≠ ·) (List.filterMap _ _)
  rw [List.pairwise_filterMap]
  apply (he.product he).pairwise_of_forall_ne
  rintro ⟨⟨u,i⟩,⟨w,j⟩⟩ h₁ ⟨⟨z,k⟩,⟨q,l⟩⟩ h₂ hne ⟨t,m,n⟩ ht _ ht' rfl
  obtain ⟨hu,hw⟩ := List.mem_product.mp h₁
  obtain ⟨hz,hq⟩ := List.mem_product.mp h₂
  obtain ⟨_,_,hi,hj⟩ := product_eq.mp ht
  obtain ⟨_,_,hk,hl⟩ := product_eq.mp ht'
  exact hne (Prod.ext ((recover ok hu hi).trans (recover ok hz hk).symm)
    ((recover ok hw hj).trans (recover ok hq hl).symm))

private theorem split_bit : ∀ r d a b : Bool, (r && d) = false → fitsBit r d false a b →
    (r || (a && d)) = a ∧ (r || (d ^^ (a && d))) = b := by
  unfold fitsBit
  decide +kernel

private theorem fits_of_mem (ok : valid r d = true) (hx : x ∈ subsets d) :
    Fits r d 0 (r ||| x) (r ||| (d ^^^ x)) := by
  intro i
  rw [Nat.zero_testBit, Nat.testBit_or, Nat.testBit_or, Nat.testBit_xor]
  have key : ∀ r d x : Bool, (r && d) = false → (x = true → d = true) →
      fitsBit r d false (r || x) (r || (d ^^ x)) := by unfold fitsBit; decide
  exact key _ _ _ (disjoint_bit ok i) ((mem_subsets ok).mp hx i)

/-- With no selection, a product has the requested powers precisely when
it comes from a unique splitting of D. XOR removes a submask from D. -/
theorem split_iff (ok : valid r d = true) :
    Fits r d 0 a b ↔ ∃! x, x ∈ subsets d ∧ (r ||| x) = a ∧ (r ||| (d ^^^ x)) = b := by
  constructor
  · intro fit
    have H (i : Nat) := split_bit _ _ _ _ (disjoint_bit ok i)
      (by simpa only [Nat.zero_testBit] using fit i :
        fitsBit (r.testBit i) (d.testBit i) false (a.testBit i) (b.testBit i))
    refine ⟨a &&& d, ⟨(mem_subsets ok).mpr ?_, Nat.eq_of_testBit_eq ?_,
      Nat.eq_of_testBit_eq ?_⟩, ?_⟩
    · intro i hi
      rw [Nat.testBit_and, Bool.and_eq_true] at hi
      exact hi.2
    · intro i
      rw [Nat.testBit_or, Nat.testBit_and]
      exact (H i).1
    · intro i
      rw [Nat.testBit_or, Nat.testBit_xor, Nat.testBit_and]
      exact (H i).2
    · rintro x ⟨hx,rfl,_⟩
      have sub := (mem_subsets ok).mp hx
      apply Nat.eq_of_testBit_eq
      intro i
      rw [Nat.testBit_and, Nat.testBit_or]
      have key : ∀ r d x : Bool, (r && d) = false → (x = true → d = true) →
          x = ((r || x) && d) := by decide
      exact key _ _ _ (disjoint_bit ok i) (sub i)
  · rintro ⟨x, ⟨hx,rfl,rfl⟩,_⟩
    exact fits_of_mem ok hx

/-! Checks for the three kinds of coefficient inference. Each one tests that
its masks denote a legal coefficient before using its equation. -/

def diagonal (s a : Nat) : Bool :=
  let q := row (a-s) s
  valid (a-s) s && q.pos == q.neg + 1 && decide (q.terms = [⟨s,a,a⟩])

abbrev UnitsList := List (Nat × Nat)

def checkUnits (us : UnitsList) := us.all (fun p => diagonal p.1 p.2)

-- A sum of inner products of unit vectors reaches its term count.
def saturated (us : UnitsList) (s a b : Nat) : Bool :=
  let r := (a &&& b) - s
  let d := (a ||| b) - r
  let q := row r d
  valid r d && q.pos == q.neg + q.terms.length &&
    decide (Term.mk s a b ∈ q.terms) &&
    q.terms.all fun t => decide ((t.s,t.a) ∈ us ∧ (t.s,t.b) ∈ us)

def checkLinks (us : UnitsList) (ls : List Term) :=
  ls.all (fun t => saturated us t.s t.a t.b)

def related (ls : List Term) (s a b : Nat) :=
  decide (a = b ∨ Term.mk s a b ∈ ls ∨ Term.mk s b a ∈ ls)

-- Use the two cycles with R restored as intermediate forests.
def core (r a : Nat) := r ||| (support a).getD 0

def positive (us : UnitsList) (ls : List Term) (r : Nat) (t : Term) : Bool :=
  let u := core r t.a
  let v := core r t.b
  decide ((t.s,t.a) ∈ us) &&
    related ls t.s t.a u && related ls t.s u v && related ls t.s v t.b

def selected (s : Nat) (t : Term) : Bool := t.s == s

-- Two ordered terms are left. All other terms have value +1.
def reversalTest (us : UnitsList) (ls : List Term) (s a b : Nat) : Bool :=
  let r := (a &&& b) - s
  let d := (a ||| b) - r
  let q := row r d
  let rest := q.terms.filter (fun t => !(selected s t))
  let pair := q.terms.filter (selected s)
  valid r d && diagonal s a && diagonal s b &&
    q.pos + 2 == q.neg + rest.length &&
    decide (pair = [⟨s,a,b⟩, ⟨s,b,a⟩] ∨ pair = [⟨s,b,a⟩, ⟨s,a,b⟩]) &&
    rest.all (positive us ls r)

/-! Soundness of the tests over an arbitrary real inner product space. -/

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

noncomputable def value (v : Nat → Nat → V) (t : Term) : ℝ :=
  inner ℝ (v t.s t.a) (v t.s t.b)

/-- The coefficient form of the proposed identity, away from the markers.
The arguments of v are the selection and the entire ordinary forest. -/
def Matches (v : Nat → Nat → V) : Prop :=
  ∀ r d, valid r d = true →
    ((row r d).pos : ℝ) = (row r d).neg + ((row r d).terms.map (value v)).sum

private theorem unit_geometry {x y : V} (hx : inner ℝ x x = 1) (hy : inner ℝ y y = 1) :
    inner ℝ x y ≤ 1 ∧ (inner ℝ x y = 1 → x = y) := by
  have h : inner ℝ (x-y) (x-y) = 2 - 2 * inner ℝ x y := by
    rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_comm x y, hx, hy]
    linarith
  constructor
  · linarith [real_inner_self_nonneg (x := x-y)]
  · intro he
    apply sub_eq_zero.mp
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    linarith

private theorem total_le {l : List Term} {g : Term → ℝ}
    (h : ∀ t ∈ l, g t ≤ 1) : (l.map g).sum ≤ l.length := by
  induction l with
  | nil => simp
  | cons t ts ih =>
    have ht := h t (by simp)
    have hs := ih (fun z hz => h z (List.mem_cons_of_mem _ hz))
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    linarith

private theorem attain {l : List Term} {g : Term → ℝ}
    (h : ∀ t ∈ l, g t ≤ 1) (eq : (l.map g).sum = l.length)
    (t : Term) (ht : t ∈ l) : g t = 1 := by
  obtain ⟨xs, ys, rfl⟩ := List.mem_iff_append.mp ht
  have ha := total_le (l := xs) (g := g) (fun z hz => h z (List.mem_append_left _ hz))
  have hb := total_le (l := ys) (g := g) (fun z hz =>
    h z (List.mem_append_right _ (List.mem_cons_of_mem _ hz)))
  have hc := h t (by simp)
  simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons,
    List.length_append, List.length_cons, Nat.cast_add, Nat.cast_one] at eq
  linarith

variable {v : Nat → Nat → V}

theorem diagonal_sound (H : Matches v) {s a : Nat} (test : diagonal s a = true) :
    inner ℝ (v s a) (v s a) = 1 := by
  simp only [diagonal, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at test
  obtain ⟨⟨ok, count⟩, terms⟩ := test
  have h := H _ _ ok
  rw [count, terms] at h
  simpa [value] using h.symm

variable {us : UnitsList} {ls : List Term}

theorem unit_sound (H : Matches v) (hu : checkUnits us = true) {s a : Nat}
    (mem : (s,a) ∈ us) : inner ℝ (v s a) (v s a) = 1 :=
  diagonal_sound H (List.all_eq_true.mp hu (s,a) mem)

theorem saturated_sound (H : Matches v) (hu : checkUnits us = true) {s a b : Nat} (test : saturated us s a b = true) :
    inner ℝ (v s a) (v s a) = 1 ∧ v s a = v s b := by
  simp only [saturated, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
    List.all_eq_true] at test
  obtain ⟨⟨⟨ok, count⟩, mem⟩, units⟩ := test
  have eq := H _ _ ok
  rw [count, Nat.cast_add] at eq
  have sum := (add_left_cancel eq).symm
  have bound := fun t ht =>
    (unit_geometry (unit_sound H hu (units t ht).1) (unit_sound H hu (units t ht).2)).1
  have hx := unit_sound H hu (units _ mem).1
  have hy := unit_sound H hu (units _ mem).2
  exact ⟨hx, (unit_geometry hx hy).2 (attain (g := value v) bound sum _ mem)⟩

theorem related_sound (H : Matches v) (hu : checkUnits us = true)
    (hl : checkLinks us ls = true) {s a b : Nat} (test : related ls s a b = true) :
    v s a = v s b := by
  simp only [related, decide_eq_true_eq] at test
  rcases test with rfl | hab | hba
  · rfl
  · exact (saturated_sound H hu (List.all_eq_true.mp hl _ hab)).2
  · exact (saturated_sound H hu (List.all_eq_true.mp hl _ hba)).2.symm

theorem positive_sound (H : Matches v) (hu : checkUnits us = true)
    (hl : checkLinks us ls = true) {r : Nat} {t : Term}
    (test : positive us ls r t = true) : value v t = 1 := by
  simp only [positive, Bool.and_eq_true, decide_eq_true_eq] at test
  obtain ⟨⟨⟨mem, h₁⟩, h₂⟩, h₃⟩ := test
  have he := (related_sound H hu hl h₁).trans
    ((related_sound H hu hl h₂).trans (related_sound H hu hl h₃))
  unfold value
  rw [← he]
  exact unit_sound H hu mem

private theorem total_one {l : List Term} {g : Term → ℝ}
    (h : ∀ t ∈ l, g t = 1) : (l.map g).sum = l.length := by
  induction l with
  | nil => simp
  | cons t ts ih =>
    rw [List.map_cons, List.sum_cons, h t (by simp),
        ih (fun z hz => h z (List.mem_cons_of_mem _ hz))]
    simp [add_comm]

private theorem split_sum (l : List Term) (s : Nat) (g : Term → ℝ) :
    (l.map g).sum = ((l.filter (selected s)).map g).sum +
      ((l.filter (fun t => !(selected s t))).map g).sum := by
  induction l with
  | nil => simp
  | cons t ts ih =>
    cases ht : selected s t <;> simp [ht, ih, add_left_comm, add_assoc]

theorem reversal_sound (H : Matches v) (hu : checkUnits us = true)
    (hl : checkLinks us ls = true) {s a b : Nat} (test : reversalTest us ls s a b = true) :
    inner ℝ (v s a) (v s a) = 1 ∧ v s b = -v s a := by
  simp only [reversalTest, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
    List.all_eq_true] at test
  obtain ⟨⟨⟨⟨⟨ok, da⟩, db⟩, count⟩, pair⟩, rest⟩ := test
  have ha := diagonal_sound H da
  have hb := diagonal_sound H db
  have h := H _ _ ok
  have hs := total_one (g := value v) (fun t ht => positive_sound H hu hl (rest t ht))
  have hc := congrArg (Nat.cast : Nat → ℝ) count
  simp only [Nat.cast_add, Nat.cast_ofNat] at hc
  rw [split_sum _ s, hs] at h
  have hcross : inner ℝ (v s b) (v s a) = -1 := by
    rcases pair with hp | hp <;> rw [hp] at h <;>
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, value,
        real_inner_comm (v s b) (v s a)] at h <;> linarith only [h, hc]
  refine ⟨ha, (unit_geometry hb ?_).2 ?_⟩
  · rw [inner_neg_left, inner_neg_right, neg_neg, ha]
  · rw [inner_neg_right, hcross, neg_neg]

/-! Independent description by exponents, without mentioning the row
enumerator, its split masks, or the witness lists. -/

def ProductSupport (r d : Nat) (g : Nat → Nat → Bool) (p : Finset (Nat × Nat)) :=
  ∀ a b, (a,b) ∈ p ↔ Fits r d 0 a b ∧ g a b = true

def SquareSupport (r d : Nat) (ts : Finset Term) :=
  ∀ s a b, Term.mk s a b ∈ ts ↔ Fits r d s a b ∧
    ∃ c h, support a = some c ∧ support b = some h ∧ (s &&& c &&& h) = s

def Expansion (v : Nat → Nat → V) : Prop :=
  ∀ r d, valid r d = true →
    ∃ (p n : Finset (Nat × Nat)) (ts : Finset Term),
      ProductSupport r d (fun a b => forest (a ||| e) && forest (b ||| f)) p ∧
      ProductSupport r d (fun a b => forest a && forest (b ||| e ||| f)) n ∧
      SquareSupport r d ts ∧
      (p.card : ℝ) = n.card + ∑ t ∈ ts, value v t

private theorem count_product {g : Nat → Nat → Bool} {p : Finset (Nat × Nat)}
    (ok : valid r d = true) (hp : ProductSupport r d g p) :
    (subsets d).countP (fun x => g (r ||| x) (r ||| (d ^^^ x))) = p.card := by
  have nd : (subsets d).Nodup := submasks_nodup 16 d
  rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup
    (nd.filter _)]
  apply Finset.card_bij (fun x _ => (r ||| x,r ||| (d ^^^ x)))
  · intro x hx
    obtain ⟨mem,hg⟩ := List.mem_filter.mp (List.mem_toFinset.mp hx)
    exact (hp _ _).mpr ⟨fits_of_mem ok mem,hg⟩
  · intro x hx y hy eq
    have mem := (List.mem_filter.mp (List.mem_toFinset.mp hx)).1
    have mem' := (List.mem_filter.mp (List.mem_toFinset.mp hy)).1
    have uniq := (split_iff ok).mp (fits_of_mem ok mem)
    have he := Prod.mk.inj eq
    exact uniq.unique ⟨mem,rfl,rfl⟩ ⟨mem',he.1.symm,he.2.symm⟩
  · rintro ⟨a,b⟩ mem
    obtain ⟨fit,hg⟩ := (hp a b).mp mem
    obtain ⟨x, ⟨hx,rfl,rfl⟩,_⟩ := (split_iff ok).mp fit
    exact ⟨x, List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hx,hg⟩),rfl⟩

theorem matches_of_expansion (H : Expansion v) : Matches v := by
  intro r d ok
  obtain ⟨p,n,ts,hp,hn,ht,eq⟩ := H r d ok
  have he : ts = (row r d).terms.toFinset := by
    ext ⟨s,a,b⟩
    rw [ht, List.mem_toFinset, mem_terms ok]
  rw [he, List.sum_toFinset _ (terms_nodup ok), ← count_product ok hp,
    ← count_product ok hn] at eq
  exact eq

/-! Witness lists for steps 0, 4 and 5 (counting from zero).
Each pair asks for a diagonal check. Each triple requests a saturated
coefficient linking two forests with the same selection. -/

def units0 : List (Nat × Nat) :=
  [(0,3137), (0,3265), (0,7233), (0,7361), (0,34882), (0,35010),
   (0,38978), (0,39106), (1,3137), (1,3139), (1,39105), (2,7362),
   (2,34882), (2,34883), (1024,3137), (1024,7362), (1024,35905), (1025,3137),
   (1025,3139), (1025,3265), (1025,3267), (1025,7233), (1025,7235), (1025,7361),
   (1025,35905), (1025,36033), (1025,40001), (32768,34882), (32768,35906), (32768,39105),
   (32770,34882), (32770,34883), (32770,35010), (32770,35011), (32770,35906), (32770,36034),
   (32770,38978), (32770,38979), (32770,39106), (32770,40002)]

def links0 : List Term :=
  [⟨0,3137,3265⟩, ⟨0,3137,7233⟩, ⟨0,3137,7361⟩, ⟨0,3137,34882⟩,
   ⟨0,34882,35010⟩, ⟨0,34882,38978⟩, ⟨0,34882,39106⟩, ⟨1,3137,3139⟩,
   ⟨1,3137,39105⟩, ⟨2,7362,34882⟩, ⟨2,34882,34883⟩, ⟨1024,3137,7362⟩,
   ⟨1024,3137,35905⟩, ⟨1025,3137,3267⟩, ⟨1025,3137,7235⟩, ⟨1025,3137,36033⟩,
   ⟨1025,3137,40001⟩, ⟨32768,34882,35906⟩, ⟨32768,34882,39105⟩, ⟨32770,34882,35011⟩,
   ⟨32770,34882,36034⟩, ⟨32770,34882,38979⟩, ⟨32770,34882,40002⟩]

def units4 : List (Nat × Nat) :=
  [(128,8616), (128,12712), (128,33448), (128,37544), (384,8616), (384,9128),
   (384,37288), (640,12968), (640,33448), (640,33704), (8320,8616), (8320,12968),
   (8320,41384), (8576,9128), (8576,12712), (8576,41384), (32896,33448), (32896,37288),
   (32896,41640), (33408,33704), (33408,37544), (33408,41640)]

def links4 : List Term :=
  [⟨128,8616,12712⟩, ⟨128,8616,33448⟩, ⟨128,33448,37544⟩, ⟨384,8616,9128⟩,
   ⟨384,8616,37288⟩, ⟨640,12968,33448⟩, ⟨640,33448,33704⟩, ⟨8320,8616,12968⟩,
   ⟨8320,8616,41384⟩, ⟨32896,33448,37288⟩, ⟨32896,33448,41640⟩]

def units5 : List (Nat × Nat) :=
  [(4096,37144), (4096,37272), (4096,38952), (4096,39080), (4112,37144), (4112,37176),
   (4112,39064), (4128,37288), (4128,38952), (4128,38968), (4352,37144), (4352,37288),
   (4352,39192), (4368,37176), (4368,37272), (4368,39192), (6144,38952), (6144,39064),
   (6144,39208), (6176,38968), (6176,39080), (6176,39208)]

def links5 : List Term :=
  [⟨4096,37144,37272⟩, ⟨4096,37144,38952⟩, ⟨4096,38952,39080⟩, ⟨4112,37144,37176⟩,
   ⟨4112,37144,39064⟩, ⟨4128,37288,38952⟩, ⟨4128,38952,38968⟩, ⟨4352,37144,37288⟩,
   ⟨4352,37144,39192⟩, ⟨6144,38952,39064⟩, ⟨6144,38952,39208⟩]

/-! Graph identification and the seven coefficient comparisons. -/

def mask (es : List Edge) : Nat :=
  ((indexed.filter fun g => es.contains g.2).map Prod.fst).foldl (· ||| ·) 0

def cycleMasks := [39105, 7362, 21666, 21156, 12968, 37288, 39064]
def selection := 4224

theorem graph_data :
    allEdges.length = 18 ∧ allEdges.Nodup ∧
    allEdges.all (fun g => g.1 < g.2 && g.2 < 8) = true ∧
    allEdges.all graph.contains = true ∧ graph.all allEdges.contains = true ∧
    mask [(0,1)] = e ∧ mask [(6,7)] = f ∧ mask [(2,3),(4,5)] = selection ∧
    words.map (fun w => mask (edges w)) = cycleMasks.map (· ||| e ||| f) ∧
    cycleMasks.all (fun a => support a == some a) = true := by
  decide +kernel

/-- Each entry includes normalization of its first vector. -/
def Flip (v : Nat → Nat → V) (a b : Nat) : Prop :=
  inner ℝ (v selection a) (v selection a) = 1 ∧ v selection b = -v selection a

theorem seven_reversals (H : Matches v) :
    Flip v 39105 7362 ∧ Flip v 7362 21666 ∧ Flip v 21666 21156 ∧
    Flip v 21156 12968 ∧ Flip v 12968 37288 ∧ Flip v 37288 39064 ∧
    Flip v 39064 39105 := by
  have emptyUnits : checkUnits [] = true := rfl
  have emptyLinks : checkLinks [] [] = true := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hu : checkUnits units0 = true := by decide +kernel
    have hl : checkLinks units0 links0 = true := by decide +kernel
    exact reversal_sound H hu hl (s := selection) (a := 39105) (b := 7362) (by decide +kernel)
  · exact reversal_sound H emptyUnits emptyLinks
      (s := selection) (a := 7362) (b := 21666) (by decide +kernel)
  · exact reversal_sound H emptyUnits emptyLinks
      (s := selection) (a := 21666) (b := 21156) (by decide +kernel)
  · exact reversal_sound H emptyUnits emptyLinks
      (s := selection) (a := 21156) (b := 12968) (by decide +kernel)
  · have hu : checkUnits units4 = true := by decide +kernel
    have hl : checkLinks units4 links4 = true := by decide +kernel
    exact reversal_sound H hu hl (s := selection) (a := 12968) (b := 37288) (by decide +kernel)
  · have hu : checkUnits units5 = true := by decide +kernel
    have hl : checkLinks units5 links5 = true := by decide +kernel
    exact reversal_sound H hu hl (s := selection) (a := 37288) (b := 39064) (by decide +kernel)
  · exact reversal_sound H emptyUnits emptyLinks
      (s := selection) (a := 39064) (b := 39105) (by decide +kernel)

/-- No assignment to selection/forest pairs solves the coefficient system. -/
theorem no_vectors (v : Nat → Nat → V) : ¬ Matches v := by
  intro H
  obtain ⟨⟨unit, h₁⟩, ⟨_, h₂⟩, ⟨_, h₃⟩, ⟨_, h₄⟩, ⟨_, h₅⟩, ⟨_, h₆⟩, ⟨_, h₇⟩⟩ :=
    seven_reversals H
  rw [h₆, h₅, h₄, h₃, h₂, h₁, neg_neg, neg_neg, neg_neg] at h₇
  have he := congrArg (fun x => inner ℝ x (v selection 39105)) h₇
  simp only [inner_neg_left, unit] at he
  linarith

/-- The coefficient identity fails even with arbitrary forest-dependent
labels in any real inner product space. -/
theorem no_expansion (v : Nat → Nat → V) : ¬ Expansion v :=
  fun H => no_vectors v (matches_of_expansion H)

theorem no_scalars (c : Nat → Nat → ℝ) : ¬ Expansion c := no_expansion c

#print axioms graph_data
#print axioms split_iff
#print axioms mem_terms
#print axioms terms_nodup
#print axioms matches_of_expansion
#print axioms diagonal_sound
#print axioms saturated_sound
#print axioms reversal_sound
#print axioms seven_reversals
#print axioms no_vectors
#print axioms no_expansion
#print axioms no_scalars

end ForestSquares.Direct
