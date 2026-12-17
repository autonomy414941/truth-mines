# Hadwiger's covering conjecture in general dimension

Status: open

**Target.** For any convex body K in real dimension d, cover K by at most 2^d smaller positive homothets, with strict improvement unless K is a parallelotope. Equivalently find directions meeting all open inward tangent cones. Aim for the full conjecture or a substantial general improvement.

**Prior work (source checks).** [Gorodzha, Theorems 1 and 2](https://arxiv.org/abs/2609.23913) gives the fractional version with equality classification and the integral bound 2^d (d log d + d log log d + O(d)). [Aiger, Har-Peled and Žužić](https://arxiv.org/abs/2611.32334) settle the upper bound in dimension three.

**Proposed strategy (argument to test).** With |K|=1 the minimum energy e of a probability μ on K is the integral of (μ∗1_K)². Gorodzha's variational argument gives a fractional cover of mass 1/e. Seek a rounding argument sensitive to e·2^d, using residual energy of uncovered caps and the near-tiling structure when the ratio is small. Explore a geometric dichotomy between sets of almost disjoint half-copies and clusters admitting one common illumination direction.

**Volume deletion proposal (argument).** For finite A⊂K let U(A)=|A+K|/|K| and L(v) be the points of A illuminated by v. Seek a direction with D(v)=U(A)−U(A ∖ L(v))≥1 for every nonempty A. This would give at most 2^d directions by induction on a polytope's vertices. For arbitrary K, a uniform shrink or an extension to compact residuals is still needed. For a finite set one can preserve strict illumination by taking a sufficiently small common step. Equivalently D(v) counts positions z in A+K whose nonempty contributor set A∩(z−K) is entirely illuminated by v. Pairwise contributors with positive intersection volume always admit a common direction, since z=x+k=y+ℓ gives the direction z−x−y. Triple contributors need not admit one.

**Tests (computation, floating point).** No violation found in random planar polygons, all vertex subsets of regular even polygons through 16 vertices, or all vertex subsets of 3,000 sampled three-dimensional polytopes with at most 12 input points. In dimension three computed all nonzero translate intersections from the facet constraints, used inclusion-exclusion for unions and tested directions near intersections of the great circles of the facets. Regular even polygons give D=1 for generic directions on the full vertex set. The simple heuristic of choosing any vertex x and averaging D(q−x) for q uniform on K can fail, with observed mean below 0.85 at one vertex of an irregular octagon.
