# The prime-power conjecture for finite projective planes

Status: open

[Erdős 723](https://www.erdosproblems.com/723). Must a finite projective plane have prime-power order? The first remaining case is order 12. Study the incidence tensor over different residue fields and test restrictions that do not require automorphisms or embedded subplanes.

* Literature. [Bruck–Ryser](https://github.com/yooeonwoo/bruck-ryser-lean) excludes several congruence classes. Lam, Thiel and Swiercz excluded order ten, see [Bright et al.](https://cs.uwaterloo.ca/~cbright/reports/aaecc.pdf). [Moorhouse](https://ericmoorhouse.org/slides/5_p-Ranks.pdf) records the universal n^(3/2)+1 lower bound on incidence p-rank, p dividing n. Prior project work on [Tomar](https://hexagonmath.org/2611.00389) concerns order-three subplanes and maximal arcs.
* Initial strategy, argument to test. Apply the simultaneous prime and rank comparisons of [Arithmetic tensor geometry](https://github.com/openai/math/blob/main/CONTENTS.md#family-385) to the array of pair interactions of incidence vectors. The Gram equation by itself fixes the Smith factor reflection but does not detect non-prime powers. Look for an independent constraint on the two filtered codes or the tensor of intersections.

## Strategy change, 17 Dec 2026

* [Moorhouse, Lecture 5, Open Questions](https://ericmoorhouse.org/slides/5_p-Ranks.pdf) explicitly asks to improve the general p-rank bounds alongside the Hamada–Sachar conjecture. [Van Dam §7](https://pure.uvt.nl/ws/files/625547/Combinatorics.pdf#page=6) reports de Caen and Godsil's unpublished refinement. For r the p-rank minus one, k=r²−n³ is a rank on anti-flags, at least floor((n+1)/2) in general and satisfying k²+k≥2n³ in odd characteristic.
* Lean, first result checked locally. Apply the crossing viewpoint of [Euclidean tensor geometry §4](https://github.com/openai/math/blob/main/CONTENTS.md#family-379) to the complementary incidence matrix E. Pivot on flags in the crossed tensor square. The residual on one orientation of pairs of points of a line, paired with the perspective pencil from an outside center, is the edge Gram matrix minus identity. This gives k≥binom(n,2), improving the additive gain in p-rank to order √n.
* Argument under test. The residual C on all pairs has an additional identity coming from the symmetric noncollinearity tensor. Every nonzero slice in its span has rank ≥n by restriction to points on a line. Compress two inputs to m dimensions with m²≤r and 2m<n. If all m² pair outputs are independent, their exterior square should have dimension at most 2m rank C, giving an additive gain of order n^(3/4).
