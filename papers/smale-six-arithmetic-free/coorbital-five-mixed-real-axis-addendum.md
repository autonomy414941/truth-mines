# The real axis of the mixed cubic quotient is excluded

**Draft author candidate.** Every still-possible physical mixed-phase
weight must come from a nonreal value of the invariant d in the
[cubic quotient](coorbital-five-mixed-cubic-quotient-addendum.md).
By conjugation only the upper half of that annulus needs further
search. The real-axis certificate does not exhaust that half-annulus
or solve the general six-positive-mass problem.

## Which real values need intervals?

Write F(d,k) for the stationary quotient cubic. If d and k are real,
the reconstruction cubic is real. When all three roots are real their
reciprocals of squares are positive in the p=1 gauge, so the positive
moment is impossible. Otherwise the real root and conjugate pair have
real or conjugate reciprocal positions; if the conjugate reciprocals
are nonreal their positive weights must be equal by the imaginary
part of the moment equation. That is excluded by the
[two-equal triplet result](coorbital-five-two-equal-triplet-addendum.md).
If they are real instead, the whole reciprocal triplet is projectively
real, also excluded. Thus only nonreal k above real d need testing.

The exact k-discriminant is
`4 d(d-3)^2(d+1)^4 G_7(d)`.
The verifier isolates its three simple real G_7 roots in
rational intervals around -0.41157521997, -0.02352543407 and
2.88221950353; the other four are nonreal. Since the leading
coefficient of G_7 is positive, the discriminant can be negative
only between the two negative roots and between 0 and the positive
one. A real cubic has three real roots when its discriminant is
positive. The zero and leading-drop neighbourhoods were excluded
in the cubic quotient proof, and |d|<=10^-6 was also excluded.
The test thus covers the two residual real intervals with outward
subdivision, reusing the previously verified small endpoint boxes.

## Moving-centre tubes for both cubics

The [driver](verify-coorbital-mixed-real-axis.py) computes exact
polynomial coefficients and real discriminant isolating intervals,
runs the previous branch verifier, and invokes the
[interval verifier](verify-coorbital-mixed-real-axis.js).
For a real interval d=d_0+z, the k tube is centred at
`k_0+L z` with an approximate Newton slope L. Its radius is
certified by Rouché against the term `F_k(d_0,k_0) epsilon`.
The residual along the centre line is bounded by exact outward
interval polynomial translation; the coefficient on epsilon
is bounded in its variation by
```
sup |F_dk + L F_kk| |z| + sup |F_kk| radius.
```
The suprema are interval bounds over the corresponding boxes.
This proves containment and exactly one root, independently
of the numerical seed and chosen slope. The three tubes must
be disjoint for each d, checked by intervals on the differences
of their moving centres. For a tube with real centre and slope,
uniqueness and real coefficients make its root real.

For each remaining k tube apply the same test to the reconstructed
triplet roots, with a moving centre for t and with interval
perturbation from the certified k remainder. Both the centre-line
residual and all partial derivatives use the exact input polynomials.
Again the three tubes have to be disjoint. On the resulting shape
boxes, positive reciprocal weights, mixed phase modulus, real
limiting energy, and the
[divided second coefficient](coorbital-five-mixed-local-exclusions-addendum.md)
give necessary interval tests. The real-axis replay processes 510
tube tests with no unresolved interval, and reuses four previously
verified projection-branch boxes. This is a certified real slice;
no two-dimensional global coverage is claimed. The proof and
verifiers are author checks, not independent review or Lean
formalization.
