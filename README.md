# An eight-vertex obstruction to Wagner's forest identity

Mack Grenfell · 1 January 2027 · Preprint

[Read the paper](paper/main.pdf) · [TeX source](paper/main.tex) · [v1.0.1](https://github.com/macklpgr/forest-squares/releases/tag/v1.0.1)

Wagner proposed a signed expansion of the Rayleigh difference of the spanning forest polynomial. We give a simple graph on eight vertices and eighteen edges for which the expansion is impossible. After auxiliary comparisons fix the inner products for single detours, seven further coefficients force an odd cycle of sign reversals. The same obstruction rules out squared norms with arbitrary vector coefficients on the prescribed support. Eight vertices are necessary. The question of pairwise negative correlation for spanning forests remains open.

## Changes since [v1.0.0](https://github.com/macklpgr/forest-squares/releases/tag/v1.0.0)

Corrected the abstract to make clear that the seven final equations need auxiliary coefficient comparisons. Expanded the reductions and multigraph minimality argument and distinguished the broader sum-of-squares question.

## Scope and verification

The proof in Sections 2–4 uses no computer search. Python recovers the seven forced scalar products using coefficients for subsets of the singly occurring edges. A separate C++17 check reproduces [Erickson’s seven-vertex result](https://dspacemainprd01.lib.uwaterloo.ca/server/api/core/bitstreams/8ce5ad01-9319-4576-94d0-d74ca6d93f19/content#page=85). It verifies all 1,162,261,467 coefficients for each type of marked pair on K7. Combining parallel classes extends minimality to multigraphs. The original Lean files check the local counts, graph data and reversal contradiction. See [the exact computations](check/README.md) and [the Lean instructions](lean/README.md).

Rebuild from the repository root with `cd paper && tectonic main.tex`.

## Additional Lean checks

Lean derives the contradiction for real vector labels from the concrete coefficient equations on the eight-vertex graph. The extension below supplies the graph interpretation and derives the equations from the polynomial identity. [Statements and replay](lean/supplement/README.md) · [Axiom report](lean/supplement/audit.txt)

## Further Lean results

Lean proves Theorem 1. Wagner’s prescribed-support identity fails on the eight-vertex, eighteen-edge graph and its simple supergraphs on the same vertices, even with arbitrary real inner product space labels. The minimality computation at seven remains separate. The result leaves negative correlation and unrestricted sums of squares open.

[Proof guide and replay](lean/extension/README.md) · [Axiom report](lean/extension/audit.txt)

## Provenance

OpenAI Codex developed the arguments and wrote the preprint under Mack Grenfell’s direction. The manuscript has received AI checks. No human mathematical verification or peer review is claimed. Corrections and references to prior work are welcome in [Issues](https://github.com/macklpgr/forest-squares/issues).

The [paper](paper/LICENSE) is licensed under CC BY 4.0. The [code](LICENSE) is available under MIT.
