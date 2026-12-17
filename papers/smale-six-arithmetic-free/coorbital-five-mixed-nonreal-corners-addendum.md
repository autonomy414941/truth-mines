# Explicit projected boxes at the four nonreal zero-weight contacts

The [local zero-weight argument](coorbital-five-mixed-zero-weight-transversality-addendum.md)
isolated all six contacts in shape space but gave no radii at the
four nonreal projections. This certificate excludes every strictly
positive mixed-phase candidate in four closed projected-coordinate
squares of half-width at least 0.000003999999999999999 about the
exact nonreal anchors. The approximate centres are
`1.825542369812991 +/- 0.127711849064953 i` and
`1.559073014802394 +/- 1.204634925988029 i`. Use the exact anchors
or the actual verified endpoints in the replay, not these rounded
display values, for joining square coverage in a global search.

Each anchor is constructed with `u=a(1-i)`,
`a=+/- (sqrt(3)+/-1)/2`, in the shape `(u,1,i)`.
The verifier encloses sqrt(3) by two verified binary64 endpoints
and computes the exact d and k anchor enclosures from the
elementary sums. It counts all three projection roots and all
three reconstruction roots on each sheet using the prior affine
Rouche tubes. It verifies containment of the exact central root
in its specific tube, and excludes the other two stationary sheets
by necessary tests on the entire square.

On the anchor sheet the norm phase for minority 1 is nonzero
for both signs on the entire square. For each of the four remaining
choices let F=(E,G) be the pair of real energy and phase equations
in the real and imaginary d coordinates. Compute both derivative
columns by implicit complex differentiation of the two cubics,
then use real interval product and inverse differentiation in
the two tests. For each choice a fixed binary64 matrix M,
suggested by the midpoint interval Jacobian, satisfies
`||I-M DF||_infinity < 1` on the convex square; the worst bound
in the replay is below .92. The line integral between any two
points then makes the map MF injective. The exact anchor has
E=G=0 and a zero weight, so there is no other zero and hence no
positive-weight candidate in the square. This argument does not
assume the centre is a numerical root and does not require a
solver's uniqueness flag.

Run `node verify-coorbital-mixed-nonreal-corners.js`.
This is an author certificate. The other real contact still
lacks an explicit projected-square certificate, and a global
intermediate exclusion is still open.
