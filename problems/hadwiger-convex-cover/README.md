# Hadwiger's covering conjecture in general dimension

Status: open

**Target.** For any convex body K in real dimension d, cover K by at most 2^d smaller positive homothets, with strict improvement unless K is a parallelotope. Equivalently find directions meeting all open inward tangent cones. Aim for the full conjecture or a substantial general improvement.

**Prior work (source checks).** [Gorodzha, Theorems 1 and 2](https://arxiv.org/abs/2609.23913) gives the fractional version with equality classification and the integral bound 2^d (d log d + d log log d + O(d)). [Aiger, Har-Peled and Žužić](https://arxiv.org/abs/2611.32334) settle the upper bound in dimension three.

**Proposed strategy (argument to test).** With |K|=1 the minimum energy e of a probability μ on K is the integral of (μ∗1_K)². Gorodzha's variational argument gives a fractional cover of mass 1/e. Seek a rounding argument sensitive to e·2^d, using residual energy of uncovered caps and the near-tiling structure when the ratio is small. Explore a geometric dichotomy between sets of almost disjoint half-copies and clusters admitting one common illumination direction.
