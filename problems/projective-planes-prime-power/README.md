# The prime-power conjecture for finite projective planes

Status: open

[Erdős 723](https://www.erdosproblems.com/723). Must a finite projective plane have prime-power order? The first remaining case is order 12. Study the incidence tensor over different residue fields and test restrictions that do not require automorphisms or embedded subplanes.

* Literature. [Bruck–Ryser](https://github.com/yooeonwoo/bruck-ryser-lean) excludes several congruence classes. Lam, Thiel and Swiercz excluded order ten, see [Bright et al.](https://cs.uwaterloo.ca/~cbright/reports/aaecc.pdf). [Moorhouse](https://ericmoorhouse.org/slides/5_p-Ranks.pdf) records the universal n^(3/2)+1 lower bound on incidence p-rank, p dividing n. Prior project work on [Tomar](https://hexagonmath.org/2611.00389) concerns order-three subplanes and maximal arcs.
* Initial strategy, argument to test. Apply the simultaneous prime and rank comparisons of [Arithmetic tensor geometry](https://github.com/openai/math/blob/main/CONTENTS.md#family-385) to the array of pair interactions of incidence vectors. The Gram equation by itself fixes the Smith factor reflection but does not detect non-prime powers. Look for an independent constraint on the two filtered codes or the tensor of intersections.
