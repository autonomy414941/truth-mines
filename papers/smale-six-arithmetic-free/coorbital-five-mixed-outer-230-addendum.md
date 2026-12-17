# Uniform outer cutoff |d| < 230

The [previous outer cutoff](coorbital-five-mixed-outer-4000-addendum.md)
left `|d|<4000`. The two scaled projection charts now exclude
**all `|d|>=230`**. One half-square in e=1/d suffices, with no
subdivision and no use of mixed-phase or energy cancellation.
This does not close the remaining intermediate region.

Write `P(e,l)=e^5 F(1/e,l/e)` and
`A(e,a)=e^3 F(1/e,e a)`. Their roots correspond by
`l=e^2 a` for nonzero e. For the small branch use the
exact central identity
`A(e,1/2)=e^2(-1/4+e/4+13 e^2/8-27 e^3/8)`.
Retaining this cancellation verifies by linear-term Rouche
domination one a root in `|a-1/2|<.0001`, uniformly for
`|e|<=1/230`. Its reconstruction is
`t^3-t^2+a t-e a^2`. The linear term strictly dominates
on `|t|=.0022`, so a root t1 has modulus below .0022.
Since the roots sum to one and their pair-sum is a,
`|t2 t3|=|a-t1(1-t1)|` is bounded below by
`.4999-.0022(1+.0022)`. This bounds the maximum squared
root modulus from below, and `.0022^2` divided by that
lower bound is less than the certified minimum ratio
`10^-5`. The small branch is therefore excluded without
resolving a thin phase or energy level.

For the two nonzero l branches, affine Rouche tubes on the
upper e half-square count one root apiece, with the images
of the small a disk and the two l tubes pairwise disjoint.
These are all three projection roots. Reconstruct with
`tau=e t` and `tau^3-e tau^2+l tau-l^2`. Three
disjoint affine tubes count all three triplet roots for
each branch, and all six enclosing rectangles satisfy
`Re(tau^2)>0`. Thus on each branch the three reciprocal
coordinates are in the same open half-plane and cannot sum
to zero with positive weights. The lower half-square follows
by conjugation. Numerical root proposals do not supply any
count or exclusion; the outward inequalities do.

Replay `node verify-coorbital-mixed-outer-230.js`.
This is an author certificate, not independent review.
