# An eight-vertex obstruction to Wagner's forest identity

Mack Grenfell · 31 December 2026 · Preprint

[Read the paper](paper/main.pdf) · [TeX source](paper/main.tex) · [Version 1.0.0](https://github.com/macklpgr/forest-squares/releases/tag/v1.0.0)

Wagner proposed a signed expansion of the Rayleigh difference of the spanning forest polynomial. We give a simple graph on eight vertices and eighteen edges for which the expansion is impossible. Seven coefficient comparisons force an odd cycle of sign reversals. The same obstruction rules out squared norms with arbitrary vector coefficients on the prescribed support. Eight vertices are necessary. The question of pairwise negative correlation for spanning forests remains open.

## Scope and verification

The proof in Sections 2–4 uses no computer search. Python independently recovers the seven forced scalar products. A separate C++17 check verifies all 1,162,261,467 coefficients for each type of marked pair on K7. Lean checks the local counts, graph data and reversal contradiction, leaving the polynomial and vector arguments to the paper. See [the exact computations](check/README.md) and [the Lean instructions](lean/README.md).

Rebuild from the repository root with `cd paper && tectonic main.tex`.

## Provenance

OpenAI Codex developed the arguments and wrote the preprint under Mack Grenfell’s direction. The manuscript has received AI checks. No human mathematical verification or peer review is claimed. Corrections and references to prior work are welcome in [Issues](https://github.com/macklpgr/forest-squares/issues).

The [paper](paper/LICENSE) is licensed under CC BY 4.0. The [code](LICENSE) is available under MIT.
