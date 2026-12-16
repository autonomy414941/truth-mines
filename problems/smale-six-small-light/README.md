Status: open

# Small-light planar six-body finiteness

Scope: physical fibres at fixed primaries, with three sufficiently small positive additional masses. Full Smale 6 remains open.

Public work: https://github.com/tomato414941/truth-mines/pull/526 (Draft; analytic claims await review). The explicit isosceles primary interval is 1/65536 <= c <= 262144; endpoint tails are non-effective and are not known here to join it.

## Latest check

For n >= 2 collinear primaries, a massless test has exactly n+1 axial sites and one reflected off-axis pair, all with nonsingular restricted Hessian. An elementary proof adjoins the zero-weight test to the weighted inverse-cube Laplacian. In adjacent-gap coordinates the off-diagonals are negative whenever the relevant exterior sum of masses is nonzero. The positive location-gap vector is at eigenvalue Lambda. If the test is interior, Perron theory makes this the simple least eigenvalue on gaps; if the test is exterior its gap row has diagonal W and a strictly negative coupling to primary gaps, giving W > Lambda directly. Thus at every axial test its transverse Hessian Lambda-W is negative and its horizontal derivative Lambda+2W is positive. Off-axis, use coordinates (x,v) with v=x^2+y^2: the restricted potential becomes a linear term plus a positive sum of strictly convex inverse-square-root functions of affine squared distances. The Hessian is positive definite in these coordinates; strict convexity on v>x^2 gives uniqueness in each half-plane. Coercivity and the negative axial transverse curvature give existence. This check supports removing some redundant certificate branches, but not removing the off-axis Hessian simplicity test.

This was not submitted as a new theorem: Palmore's related continuation count is n!(n+3)/2, https://doi.org/10.1007/BF01230656 . The exact literature overlap still needs full-text review. Next target: distinguish repeated from merely nondegenerate eigenvalues at the off-axis test site for unequal-endpoint Euler shapes, or close an effective isosceles tail without relying on numerical thresholds.
