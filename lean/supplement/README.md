# The eight-vertex forest obstruction in Lean

`ForestSquares.Direct.no_expansion` proves that **no assignment of vectors in any real inner product space** satisfies the coefficient equations of the proposed expansion on the graph of Section 4. A vector may depend on the selection and the entire forest. `no_scalars` specializes this to arbitrary real labels, which include the proposed signs.

## Replay

Use Lean 4.37.1 and a prebuilt mathlib checkout at `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`, with its dependencies built in the same packages directory. Run from this directory.

```sh
./replay.sh /absolute/path/to/.lake/packages
```

The script uses the standard elan installation of this toolchain. Set `LEAN_BIN` to an absolute path to the Lean executable to override it. The script runs offline with `nice -n 10`, `-j1` and warnings as errors. It builds the local import in a temporary directory here and removes it on exit. The files print the axiom dependencies of the main results. These use at most `propext`, `Classical.choice` and `Quot.sound`.

## What is checked

[Obstruction.lean](Obstruction.lean) retains the reduced counts, seven words and conditional involution argument. [Coefficients.lean](Coefficients.lean) derives the reversals directly on the original graph. It uses the words and edges from the first file. The reduced counts and the conditional reversal rule are unnecessary for this proof.

* `graph_data` checks the 18 distinct undirected edges against the union of the seven cycles. Vertices 0 through 7 stand for u, v, a₀, a₁, b₀, b₁, c₀, c₁. The list `ordinary` gives the 16 low bits in order. The markers 01 and 67 use bits 16 and 17. The fixed selection 23 and 45 has mask 4224.
* `Expansion` compares finite sets of ordered contributions for every monomial with doubled edges R and single edges D, disjoint and unmarked. `Fits` checks each exponent in the product of the selection monomial and the two forest monomials with the selection removed. The two Rayleigh products use empty selection.
* `split_iff`, `mem_terms` and `terms_nodup` prove the split on the left is unique and the list on the right includes exactly the supported ordered terms, once each. `matches_of_expansion` transfers the finite-set equations to the executable row calculation.
* Diagonal coefficients force unit length. When a sum of inner products reaches its term count, each pair of unit vectors agrees. Lean checks the witness lists against the graph and uses those equalities to leave two ordered terms in each final comparison. Their inner product is −1. `seven_reversals` derives seven negations, and `no_vectors` rules out a unit vector equal to its negative.

## Scope

The graph model defines a forest by scanning edges and merging component colours. It accepts a forest for the square when each marker separately preserves acyclicity and the pair creates a cycle. Deleting an ordinary edge tests whether it lies on that cycle.

Two mathematical identifications remain external. The component and deletion tests implement the usual graph-theoretic definitions. Expanding the polynomial identity at zero marker weights by distributivity and bilinearity gives `Expansion`. The development does not prove these links to abstract graph theory or formal polynomial differentiation. It bypasses contraction and suppression. The seven-vertex minimality computation and negative correlation question are outside its scope.

[Replay transcript](audit.txt) · Developed and checked with OpenAI Codex under Mack Grenfell’s direction. No human mathematical verification or peer review is claimed.
