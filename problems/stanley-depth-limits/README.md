# Limiting Stanley depths from the compact face dimension

Status: open

## Target

Determine the limits of both Stanley depths for the symbolic powers of every squarefree monomial ideal, [Seyed Fakhari, Question 4.8](https://arxiv.org/pdf/1906.00262#page=14). The same dilation theorem should also apply to [Conjecture 2.8](https://arxiv.org/pdf/1906.00262#page=5) for ordinary powers of polymatroidal ideals.

## Central gap

Take a rational Newton polyhedron in $n$ variables and write $d$ for its largest compact face dimension. Predict eventual depths $n-d$ and $n-d-1$ on the lattice points of its dilates and their complements. The lower bounds should follow from [#587](https://github.com/tomato414941/truth-mines/pull/587) by clearing denominators and restricting spaces to a sublattice.

For upper bounds, use the many minimal lattice points near a compact face. An ideal space containing a minimal monomial must start there. A quotient partition has a less transparent constraint. On the unit box below a minimal monomial $z$, all corners except $z$ are standard, hence some space covers an odd number of them. On every free coordinate that space must start exactly at $z_i$. On the fixed coordinates its base differs by at most one. Two minimal monomials assigned the same free set cannot be strictly ordered on every fixed coordinate. Try to encode the fixed coordinates up to a common translation, saving one further dimension on the quotient side.

## Ruled out

* Argument. The minimal-generator count for the ideal alone gives no matching bound on the quotient. A quotient summand has no reason to contain any minimal generator.

## Next

Prove the parity and diagonal counting bound, construct a large family of minimal monomials from an affine basis of a compact face, and transfer through changes of scale. Check the exact symbolic polyhedron and convergence references.

## Branch / PR

No submission yet.
