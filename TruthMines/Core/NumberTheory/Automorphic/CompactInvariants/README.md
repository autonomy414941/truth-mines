# Compact fixed vectors of smooth representations

[Exactness.lean](Exactness.lean) extends Casselman's compact-open
fixed-vector exactness theorem to arbitrary compact subgroups
([*Smooth representations*, Corollary 1.2](https://personal.math.ubc.ca/~cass/courses/seminar-06b/Smooth.pdf#page=2)).
It uses Mathlib's existing invariant functor after restriction. An
equivariant short exact sequence with smooth middle representation
remains injective on the left, exact in the middle, and surjective on
the right after taking compact fixed vectors.

For surjectivity we average over the finite orbit of a chosen preimage.
Finiteness follows from smoothness and compactness; it does not require
an admissible representation or a finite-dimensional representation
space. Injectivity gives a unique, automatically fixed preimage at the
middle.

For the local general linear group, supplying compactness of the
reference integral subgroup specializes the theorem to
[`sphericalInvariants`](../Spherical.lean). This module uses the shared
`IsSmooth` predicate and does not itself prove compactness of that subgroup.
