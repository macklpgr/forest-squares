# A finite Lean certificate for the eight-vertex obstruction

Run `lean Obstruction.lean` inside this directory with Lean 4.37.1. The file imports only the standard library. Its last six commands report axiom dependencies. The recorded output is in [audit.txt](audit.txt).

The file checks the discrete data behind Sections 3 and 4 of the [paper](../paper/main.pdf).

* `one_edge` and `two_edges` count the valid colourings and all sixteen ordered path-pair counts for each of the two chain lengths. A mask records the presence of the four links and each chain edge. The three possible cycles use all four links, the chain and both links at A, or the chain and both links at B.
* `middle` enumerates the two sets of admissible splittings in the marked complete graph on four vertices. `terminal_deficits` checks the difference of two after removing the two cross terms from each terminal calculation.
* `size_and_markings` counts the edges in the union and checks all seven cycles against the marked edges and the fixed selection. The vertices u, v, a₀, a₁, b₀, b₁, c₀, c₁ have labels 0 through 7.
* `contradiction` verifies the seven reversals and proves the contradiction for any assignment on which reversing a block acts by a fixed-point-free involution. This includes multiplication by −1 on unit vectors.

The coefficient interpretation, graph reductions, one-detour comparison and passage from scalar products to vector negation are proved in the paper. They are outside the Lean proof. The seven-vertex coefficient enumeration is an independent C++ check.
