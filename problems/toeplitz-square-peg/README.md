# Toeplitz square peg problem

Status: open

Must every planar Jordan curve contain four distinct vertices of a square? In particular, address rough points not covered by the continuous primitive criterion, and test whether a square is forced on a polar spiral of divergent swept area without assuming monotonicity of the radius.

* Literature check. [Asano and Ike](https://arxiv.org/abs/2412.21057) on continuous lifts, [Li and Pan](https://arxiv.org/abs/2609.04918) on finite p-variation below two, [Valerio](https://arxiv.org/abs/2610.21076) on the area-vanishing variant. [Paloviita](https://github.com/ollipal/a-gap-conjecture-for-inscribed-squares/tree/revision-2) reports counterexamples to the inradius bound in A, the open gap conjecture in B, squares in monotone spirals in F, and a square-free nonregular arc in G. The one-point and general polar graph cases are open in F and J. [PR 119](https://github.com/tomato414941/truth-mines/pull/119) addresses two graphs.
* Proposed strategy (argument to test). Use a continuous lift of the sheet number between successive turns of a polar graph and a simultaneous scale selection argument for the four corners, adapting the local comparison and amplification method of [Alpöge–Anonymous–Claude](https://math.mit.edu/~drew/alpoge-anon-claude/). Check the possibility of eliminating the circular-shape assumption via comparison of angular integrals over whole turns.
