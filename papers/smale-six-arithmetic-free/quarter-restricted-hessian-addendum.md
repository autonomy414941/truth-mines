# Exact restricted-Hessian certificate at the quarter resonance

This addendum supplies the restricted-Hessian hypothesis of the companion
arithmetic-free local-finiteness candidate at `(1, 1, 1/4)` and throughout the closed heavy-mass box
`|A-1|, |B-1|, |c-1/4| <= 1/500`. Consequently, conditional on the analytic arguments of the
companion, for each fixed triple of primary masses in the box there is an epsilon > 0 such that every light triple
`0 < mu_i < epsilon` has a finite physical planar configuration spectrum.
There is no mutual size-ratio, algebraicity, or p-adic restriction. The
certificate does not estimate epsilon or establish the all-mass conjecture.

## Primary shapes and coverage

For an equilateral triple use side 1, vertices (0,0), (1,0),
(1/2,sqrt(3)/2), and multiplier L=A+B+c. Reflections preserve all tests.
For collinear triples use left/middle/right labels with positions 0,t,1.
Up to reversal there are three mass orders. The cases with a nearly
unit mass in the middle share the same interval enclosure and are
verified by the `endlight` computation; the case with the quarter mass
in the middle is `midlight`. For masses a,b,c let the scalar
primary accelerations be A=b/t²+c, B=-a/t²+c/(1-t)², C=-a-b/(1-t)².
Then L=A-C and the middle equation is B-A+tL=0. The standard Euler–Moulton
uniqueness in each order, together with the strict endpoint signs checked
by rational arithmetic, validates bisection in (1/4,3/4). The new left and right endpoints
are verified by strictly signed interval evaluations on the entire mass
box, so neither bisection requires the nearly unit masses to be equal.
The center of mass is the mass-weighted mean of the three chosen sites.

These positive three-body shapes themselves are nonsingular after
quotienting the rotational mode, with multiplier prescribed. In the
equilateral case the point-mass graph Laplacian is L times the identity
on the centered space; the Hessian there consists of the positive
semidefinite sum of projected edge terms. Their joint kernel is
infinitesimal rigid motion of the noncollinear triangle, hence just
rotation after centering. In the collinear case let K be its weighted
inverse-cube graph Laplacian. The longitudinal Hessian is L I+2K,
positive definite. The transverse Hessian is L I-K, and the collinear
position vector is an L eigenvector. In adjacent-difference coordinates
(v1-v0,v2-v1) the two off-diagonal entries of K are
m2(1-(1-t)^(-3)), m0(1-t^(-3)); both are negative. The eigenvector of
positive gaps thus has the smaller of the two distinct eigenvalues
(equivalently, subtract a large scalar multiple of the identity and apply
the two-by-two positive-matrix eigenvector criterion to the negative).
The other transverse eigenvalue is nonzero.

Write x for a test site, b for the center, d_i=x-q_i, and W_i=m_i/|d_i|³.
The restricted gradient and Hessian in the chosen scale are
F=L(x-b)-sum_i W_i d_i and
H=(L-sum_i W_i)I+3 sum_i (W_i/|d_i|²)d_i d_i^T.
Changing the length normalization to multiplier one does not change
whether either checked invariant vanishes. Interval evaluation checks
that every surviving box satisfies det H != 0 and either H_xy != 0
or H_xx-H_yy != 0, the exact exclusion of a repeated eigenvalue for a
real symmetric 2x2 matrix.

All primary sites and b are in [0,1]^2. Outside [-4,4]^2 the linear
term has norm at least 3L while the summed gravity norm is at most
3/9; the certificate checks L>=1. Within 1/64 of any primary
the primary term has norm at least (1/5)64², each other primary is at
distance >15/64 (pair distances >1/4), and the linear term has norm
<40 (L<20 and |x-b|<2). The other gravity contributions together
have norm <= 3/(15/64)^2 <55. This proves the two non-interval
exclusions, including near the singular sites.

## Replay

Run `python3 verify-quarter-restricted-hessian.py`. The verifier uses
only Python integers, isqrt and Fraction, with outward rounding at
a fixed dyadic precision. Endpoint rounding under addition, product,
reciprocal, square and square root encloses exactly the corresponding
real interval; bisection does not leave gaps. Any uncovered branch
fails rather than being counted as certified. Reported leaves are
(collision-neighborhood exclusion, gradient exclusion, Hessian proof),
respectively (10,1026,198), (12,498,36), (10,470,42) at the central
triple, and (10,1244,388), (12,506,44), (10,486,50) on the closed box. A Hessian leaf is
not a root count and may contain no equilibrium. This is not a Lean check.

## Prior context

Moeckel, *Relative equilibria of the four-body problem*, pp. 419–420,
reviews the five labeled three-primary shapes.
Llibre–Pasca–Valls, *The circular restricted collinear 4-body problem*,
compute restricted equilibria for three equal collinear primaries, not
the mass orders here. Papadouris–Papadakis, *Periodic solutions in the
photogravitational restricted four-body problem*, discuss equilibria
in the equilateral-primary setting (also in the nonradiative case);
the all-equal Hessian may even be scalar by [The number of planar central configurations of four bodies, Section 6.9, p. 38](https://hexagonmath.org/pdf/2611.00378v2#page=38). No equilibrium-count novelty is asserted here. The purpose is to
certify the two Hessian invariants simultaneously in all primary shapes,
to provide the premise required by this particular six-body argument.
