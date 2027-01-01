import Std

/-!
Kernel-checked finite parts of the eight-vertex obstruction.
The coefficient interpretation, the contractions and the vector argument
are proved in the paper. No native evaluation or external certificates.
-/
namespace ForestSquares
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

-- Four ordinary links Ax, Ay, Bx, By have masks 1, 2, 4, 8.
-- The middle chain has mask k = 16 (one edge) or 48 (two edges).
def has (x pattern : Nat) : Bool := (x &&& pattern) == pattern

def acyclic (k x : Nat) : Bool :=
  !(has x 15 || has x (k+3) || has x (k+12))

def routes (k : Nat) : List Nat := [5,10,k+9,k+6]

def blueCount (k : Nat) : Nat :=
  ((List.range (k+16)).filter fun x =>
    acyclic k x && acyclic k (k+15-x) && (routes k).any (has x)).length

-- r and s are the two required routes. All their shared edges are selected.
-- Split the unused links and chain edges between the two forests.
def pairCount (k r s : Nat) : Nat :=
  let free := k+15-(r ||| s)
  ((List.range (free+1)).filter fun x =>
    has free x && acyclic k (r+x) && acyclic k (s+(free-x))).length

def matrix (k : Nat) : List (List Nat) :=
  (routes k).map fun r => (routes k).map fun s => pairCount k r s

theorem one_edge :
    blueCount 16 = 10 ∧ matrix 16 =
      [[0,2,1,1],[2,0,1,1],[1,1,0,1],[1,1,1,0]] := by decide +kernel

theorem two_edges :
    blueCount 48 = 22 ∧ matrix 48 =
      [[4,4,1,1],[4,4,1,1],[1,1,0,1],[1,1,1,0]] := by decide +kernel

-- K4 with marked AB and xy. For the positive product, x contains the links
-- accompanying AB, its complement those accompanying xy.
def positive : List Nat :=
  (List.range 16).filter fun x =>
    !(has x 5 || has x 10 || has (15-x) 3 || has (15-x) 12)

-- For the negative product, x accompanies both markers, leaving its
-- complement a forest. That happens exactly for one link.
def negative : List Nat :=
  (List.range 16).filter fun x =>
    x != 0 && !(has x 3 || has x 5 || has x 9 ||
      has x 6 || has x 10 || has x 12)

theorem middle : positive = [6,9] ∧ negative = [1,2,4,8] := by decide +kernel

-- The diagonal and one-detour entries have inner product +1.
-- Subtract two unknown cross entries, at positions (P,Q) and (Q,P).
def known (k : Nat) := ((matrix k).map List.sum).sum - 2

theorem terminal_deficits :
    known 16 = blueCount 16 + 2 ∧ known 48 = blueCount 48 + 2 := by decide +kernel

def w0 : List Nat := [0,2,3,4,5,6,7,1]
def w1 : List Nat := [0,5,4,3,2,6,7,1]
def w2 : List Nat := [0,5,4,7,6,2,3,1]
def w3 : List Nat := [0,6,7,4,5,2,3,1]
def w4 : List Nat := [0,7,6,4,5,2,3,1]
def w5 : List Nat := [0,7,6,5,4,2,3,1]
def w6 : List Nat := [0,7,6,5,4,3,2,1]
def words := [w0,w1,w2,w3,w4,w5,w6]

def edge (u v : Nat) := (min u v, max u v)
def edges (w : List Nat) := w.zipWith edge (w.drop 1 ++ [0])
def graph := (words.flatMap edges).eraseDups

def valid (w : List Nat) : Bool :=
  w.head? == some 0 && w.getLast? == some 1 && w.length == 8 &&
  w.eraseDups.length == 8 && w.all (· < 8) &&
  [(0,1),(2,3),(4,5),(6,7)].all fun g => (edges w).contains g

theorem size_and_markings :
    graph.length = 18 ∧ words.all valid = true := by decide +kernel

def reversal (w : List Nat) (a n : Nat) :=
  let prefixLen := 1+2*a
  w.take prefixLen ++ ((w.drop prefixLen).take (2*n)).reverse ++ w.drop (prefixLen+2*n)

def moves := [(0,1),(1,1),(2,1),(0,2),(1,2),(0,3)]
def linked (w v : List Nat) : Bool :=
  words.contains w && words.contains v &&
  moves.any fun (a,n) => reversal w a n == v

-- This applies to the signs, or to unit vectors with negation.
theorem contradiction {T : Type} (flip : T → T)
    (involutive : ∀ t, flip (flip t) = t)
    (fixedPointFree : ∀ t, flip t ≠ t)
    (c : List Nat → T)
    (rule : ∀ w v, linked w v = true → c v = flip (c w)) : False := by
  have h1 := rule w0 w1 (by decide +kernel)
  have h2 := rule w1 w2 (by decide +kernel)
  have h3 := rule w2 w3 (by decide +kernel)
  have h4 := rule w3 w4 (by decide +kernel)
  have h5 := rule w4 w5 (by decide +kernel)
  have h6 := rule w5 w6 (by decide +kernel)
  have h7 := rule w6 w0 (by decide +kernel)
  rw [h6, h5, h4, h3, h2, h1, involutive, involutive, involutive] at h7
  exact fixedPointFree (c w0) h7.symm

#print axioms one_edge
#print axioms two_edges
#print axioms middle
#print axioms terminal_deficits
#print axioms size_and_markings
#print axioms contradiction
end ForestSquares
