# The eight-vertex forest obstruction

[ForestTheorem.lean](ForestTheorem.lean) proves Theorem 1 of the paper as
`ForestSquares.Direct.eight_vertex`. All names below use that namespace.

The witness is a simple graph on `Fin 8`. `witness_words` identifies its edge
set with the union of the seven closed words in Section 4. `witness_data`
checks the 18 edges and disjoint markers 01 and 67.

## Statement

`spanning G` sums the squarefree monomials of all acyclic edge subsets of
`G`, including the empty set. `difference G` uses formal partial derivatives
in the two marked variables. The real polynomial variables
are indexed by unordered vertex pairs.
For each unmarked selection S, `forestsFor G S` consists exactly of the unmarked forests
A for which adding both markers creates a unique cycle containing S and both
markers. Uniqueness means equality of edge sets, allowing either direction
and any starting vertex.

* `no_wagner` refutes equation (1) for every choice of signs indexed by S and
  the cycle. `no_scalar_polynomial` rules out arbitrary real labels indexed
  by S and A.
* `no_vector_polynomial` rules out fixed vectors indexed by S and A in any
  real inner product space, including infinite dimension. `eval_vectorSquares` identifies the
  bilinear polynomial with the actual weighted sum of squared norms.
* [ForestCoordinates.lean](ForestCoordinates.lean) proves `no_supported_sos`.
  Each selection may have any finite number of squares, with zero padding.
  Each polynomial being squared must lie in the real span of the monomials
  for A minus S with A in that selection's family.

These results hold for the witness and every simple supergraph on the same
vertices with the same markers. `complete_eight` specializes to K₈.

## Proof and scope

`forest_iff` proves that component merging detects mathlib acyclicity.
`oneCycle_iff` and `family_eq` justify the deletion tests.
`restrict_difference` and `restrict_squares` set extra weights to zero.
`rayleigh_parts` cancels the marker variables and `expansion_of_identity`
extracts the coefficient equations used by `no_expansion` in
`Coefficients.lean`. This proves the obstruction directly
on the original graph, bypassing contraction and suppression in Sections 2–3.

[ForestWeights.lean](ForestWeights.lean) adds two refinements.
`three_weights` gives a mismatch using only 1, 2 and 3 for each fixed vector
assignment. `simultaneous_signs` gives one positive integer weighting that
defeats every signing at once, without a three-value bound.

Section 5's seven-vertex computation and multigraph minimality remain outside
this proof. The results leave negative correlation and unrestricted
monomial-weighted sums of squares open.

## Reproducing these checks

Use Lean 4.37.1 and compiled mathlib at `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf` with its dependencies. From this directory run

```sh
python3 -B replay.py /absolute/path/to/.lake/packages
```

The checker builds the additional modules and their local dependencies from [the first supplement](../supplement/README.md) in a temporary directory. It treats warnings as errors. See the [recorded output](audit.txt) for the axiom checks.

OpenAI Codex developed this formalization under Mack Grenfell’s direction. No human mathematical verification or peer review is claimed.
