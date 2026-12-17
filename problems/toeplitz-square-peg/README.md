# Toeplitz square peg problem

Status: open

Must every planar Jordan curve contain four distinct vertices of a square? In particular, address rough points not covered by the continuous primitive criterion, and test whether a square is forced on a polar spiral of divergent swept area without assuming monotonicity of the radius.

* Literature check. [Asano and Ike](https://arxiv.org/abs/2412.21057) on continuous lifts, [Li and Pan](https://arxiv.org/abs/2609.04918) on finite p-variation below two, [Valerio](https://arxiv.org/abs/2610.21076) on the area-vanishing variant. [Paloviita](https://github.com/ollipal/a-gap-conjecture-for-inscribed-squares/tree/revision-2) reports counterexamples to the inradius bound in A, the open gap conjecture in B, squares in monotone spirals in F, and a square-free nonregular arc in G. The one-point and general polar graph cases are open in F and J. [PR 119](https://github.com/tomato414941/truth-mines/pull/119) addresses two graphs.
* Proposed strategy (argument to test). Use a continuous lift of the sheet number between successive turns of a polar graph and a simultaneous scale selection argument for the four corners, adapting the local comparison and amplification method of [Alpöge–Anonymous–Claude](https://math.mit.edu/~drew/alpoge-anon-claude/). Check the possibility of eliminating the circular-shape assumption via comparison of angular integrals over whole turns.

## Strategy update, 17 December 2026

* Source check. [Jandhyala, Theorem 1.5 and §6](https://doi.org/10.5281/zenodo.25166552) already gives all rectangle shapes in every tail of a monotone spiral with no exponential upper bound, including the thin shapes in Paloviita's question. That paper also proves results about distorted and reversing spirals. No rectangle-only novelty claim.
* Argument to verify. Target the all-degree polynomial inscription question of [Greene–Lobb, Conjecture 1.1](https://arxiv.org/abs/2412.09546) in the distinct setting of rough winding arcs. Inscribe any 2d+2 distinct cyclic nodes by a polynomial of degree d, injectively on the nodes, arbitrarily far along an arc. Include arbitrary cyclic quadrilaterals when d=1. Use coefficient interpolation and elimination on the unit circle to linearize squared radii, find the resulting signed relation, and force a weighted balance by two exponential comparison functions. The angular offsets then come from a continuous local section and Brouwer. This is a local theorem about spirals, not the general smooth closed-curve conjecture.

## Stronger target

* Lean. The local polynomial theorem above is now checked for continuous arcs with positive radius tending to zero, no exponential upper bound, bounded error in angular time, and some bounded delay after each time beyond which the radius stays below its value then. The injective tail hypothesis gives distinct images. Tail maxima give the continuous reference envelope.
* Argument to verify. Seek a fixed positive relative tolerance for squared radii around an arbitrary slow monotone reference, comparing [Jandhyala §15](https://doi.org/10.5281/zenodo.25166552). For recurring drops, bound the time from the last flat stretch to the next drop and use strict exponential barriers. For slow local decay, translate levels by a fixed time. Prove near-linearity of the translated levels by testing a quadratic at a near-maximum. Two last-crossing ratios over the same time step should force opposite weighted comparisons on one integer stencil. This could also allow bounded angular error only between comparable reference levels.
