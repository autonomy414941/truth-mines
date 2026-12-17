# Certified middle-height band of the mixed-phase quotient

All remaining mixed-phase candidates are excluded in the closed
rectangle `-2 <= Re d <= 2, 2 <= Im d <= 3` and its conjugate.
This band lies inside the effective outer cutoff and outside the
small square and the real-axis checks. It is not coverage of the
whole remaining core.

The projection cubic and the reconstruction cubic both have full
root counts on each leaf. A simple-root affine Rouche tube moves
with d; the direct residual is evaluated as a parameter polynomial
before bounding its coefficients. Three disjoint tubes count each
cubic. Neither a numerical root nor a phase residual alone
authorizes a leaf exclusion. For each of the three projection tubes
the reconstruction tubes enclose every signed shape; the correlated
real-affine interval tests then exclude the minimum squared-modulus
ratio, positive reciprocal moment, all six mixed amplitude choices,
or real direct energy. If any sheet is unresolved the rectangle is
split. There are no skipped subregions or transfers to other charts
in this band, and all four integer endpoints are represented exactly.

Run `node verify-coorbital-mixed-middle-height.js`. The interval
replay and the proof are author checks, not independent review.

The adjoining central band with imaginary part in [1.6,2] is
also verified, so the full certified height range now starts
at 1.6. The lower endpoint is rounded outward in the replay.
No exceptional chart transfers are used in the adjoining band.

The replay also now covers the adjoining upper band with imaginary
part from 3 to 3.1 and the same horizontal extent, including its
conjugate. The older bands are replayed with the stronger globally
proved squared-modulus cutoff .0098 from the outer-10 addendum.
The result is a closed certified central rectangle from height 1.6
to 3.1, without any skipped region.

The separate `--upper` replay checks the two closed panels
covering heights 3.1 to 4 and 4 to 5, with respectively 26,593
and 45,235 tests (maximum depths 19 and 20). The lower machine
endpoint of the first panel is the same nearest binary64 value
whose upward neighbour was used by the previous upper endpoint;
there is no coverage gap. Together the central rectangle is
verified from height 1.6 through height 5, and by conjugation below.
The intermediate proof outside this central rectangle remains open.

Replay `--six` for the adjoining closed panel at heights 5 to 6.
It used 70,523 rectangle tests with maximum depth 22, no unresolved
leaf, and no transfer. The full central rectangle now reaches
height 6.
