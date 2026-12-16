# The two unequal scalar-Hessian primary ratios

**Draft candidate.** Let c_1,c_2 be the two unequal scalar-Hessian
ratios isolated on the equilateral symmetry axis in the preceding
axis-event certificate, with approximate values 3.575296474654
and 11.123992988303. For each fixed primary triple (1,1,c_j), the
physical planar configuration spectrum is finite modulo
orientation-preserving similarity for all sufficiently small
positive trailing triples, without any ratio constraint.
No numerical bound for smallness or all-mass claim is made.
This addendum extends the scalar-center mechanism to a field
with reflection but without equilateral rotation symmetry.

## Certified restricted data

The checker `verify-unequal-scalar-sites.py` uses the side-one
equilateral coordinates (-1/2,0),(1/2,0),(0,sqrt(3)/2)
and normalizes the primary mass sum to one. For each parameter
interval enclosing the exact c_j, it certifies that all the
Euler restricted equilibria have nonsingular, simple Hessians.
For the equilateral primaries, it certifies the same away from
one small scalar-site chart: the Hessian is positive definite
throughout that square and the preceding exact root isolation
locates one critical point there for the exact c_j. Strict
convexity makes it unique there. Elsewhere every box either
excludes collisions, excludes force zero, or belongs to a
small response box where the Hessian is regular and simple.
The response certificate also verifies simplicity and regularity
independently for every box it accepts. As customary, this is
coverage, not a root count. The square half-width is 1/256.

At the scalar site use complex coordinates with real axis
along the reflection axis, and origin at the restricted point.
Write the local potential, dropping constants, as
h r²/2 + P_3 + P_4 + higher terms, with
P_3(r,theta)=r³(A cos 3theta+B cos theta).
All coefficients here use the mass normalization above.
The checker proves A<0, 0<B<-9A and verifies that
Q_4 = (mode-4 coefficient of P_4 on the unit circle)-3AB/h
is nonzero, with opposite signs for the two ratios.
For these computations the Legendre terms give the cubic
coefficients -5/8 and -3/8 times the corresponding m_i/r_i^4
weighted cosine moments from source to test direction, and
the direct quartic coefficient is 35/64 times the analogous
m_i/r_i^5 weighted mode-4 cosine. Removing the center of
a balanced light pair at fixed gap replaces P_4 by
P_4-||grad P_3||²/(2h); the squared cubic gradient has
mode-4 coefficient 6AB. This proves the expression for Q_4.
The identity is independently replayed symbolically in
`verify-unequal-scalar-angular.py`. The angular derivative of
P_3 on any fixed positive radius has simple zeros: apart
from its nonzero factor, it is
sin theta [3A(4 cos²theta-1)+B],
whose quadratic factor has one root in 0<cos²theta<1.

At every candidate distinct restricted site for an exterior
singleton, the checker also verifies nonzero first-order
trace-free splitting of the scalar Hessian. It uses the
mass-metric heavy response in the gauge that keeps the
two equal-primary base sites at the same vertical coordinate,
then adds the direct singleton term and the derivative due to
movement of the regular restricted root (H=hI there).
It evaluates both components of the trace-free splitting,
using at least one strict sign in each box. No equilibrium
at an off-axis coordinate is assumed from a numerical root list:
the force exclusions cover the whole half-plane outside the
accepted boxes. On candidate axial boxes H_xx has a strict
sign across the reflected box, so F_x=0 forces x=0 by symmetry.

## Scalar site with a pair; other clusters

We use the same heavy/cluster compactness, comparable
noncentral simple-Hessian and nested-ratio-four arguments
as in the companion proofs. At a simple Hessian no modification
is needed. At the scalar site one light alone has regular
Hessian. For a pair there and a singleton at another site,
let S be the actual pair mass, t=S^(1/3) its length scale,
beta the outer singleton mass and d the difference of the
internal fractions. Treat the scales and masses as independent
parameters before substituting S=t³. The center, heavy
positions, and singleton are removed by the same analytic
IFT; the regular radial function at the central ratio is
h r²/2+1/r after division by the internal mass product
and correct gap scale. Division by either vanishing internal
fraction is regular by the exact cancellation used in the
equal-primary orthant proof.

The trace-free splitting above contributes beta times a
nonzero mode 2. Pair masses themselves contribute at order
S=t³. The direct cubic provides a mode 3 proportional to
t d A and possibly a mode 1; near an equal pair the intrinsic
quartic contributes t² times a nonzero mode 4, a positive
multiple of Q_4. These assertions follow by expanding the
weighted mean potential at a fixed weighted gap; the center
shift at order gap squared has the balanced-pair correction
computed above. The first-order perturbations have zero radial
derivative contribution to their profile value by stationarity
of the radius. Higher-order terms are negligible after division
by beta+t |d|+t² in the comparable limits considered here:
mixed exterior corrections are O(beta t+beta²), and near
balance the changes in the quartic profile coefficients vanish
with d; the first radial correction to the cubic perturbation
is O(t² d²). If d does not tend to zero use modes 2 and 3 at
scale beta+t. If d→0 use modes 2,3,4 in that order of cases:
if t² has a positive share of the scale, mode 4 survives; if
not, a positive share of t|d| yields mode 3; otherwise mode 2.
Thus there is a nonconstant angular profile at every joint
rate, including when both pair members are negligible relative
to the outer singleton. An analytic nonconstant radial-profile
energy has finitely many angular stationary points on its circle.

## Scalar site with three lights: interior and edges

At positive limiting ratios the leading isotropic light
three-body orbit is Euler or equilateral; use the normal IFT
and the analytic angular profile from the equal-primary notes.
The first-order cubic profile is now
A Re(sum_i w_i z_i³)+B Re(sum_i w_i |z_i|² z_i),
which has only modes 3 and 1. At an equilateral orbit
the complex third moment is nonzero for any positive
ratios by the earlier exact moment identity. A nonzero
Euler third moment also gives a nonzero mode 3. If it
vanishes in a limiting Euler configuration, the quadratic
correction from the mode-3 cubic gradient produces exactly
the earlier nonzero mode 6 with A replacing k: the two
normal eigenvalues are h+2ell>0 and h-ell<0, and the
weighted centered square has a nonzero component in the
second eigendirection. Neither the direct homogeneous
quartic nor the mode-1 cubic terms and cross-terms can
supply mode 6. Heavy motion at this order is angle
independent on the centered reference orbit, as in the
earlier notes (the next heavy term depends linearly on the
weighted first moment). The mode-6 argument persists
when the third moment tends to zero through nearby ratios.

At an open edge of the light simplex, normalize the
positive pair with one test body and use the same five
regular restricted-binary normal charts as in the open-edge
note. When the limiting pair is unequal its nonzero cubic
moment supplies mode 3. For a balanced limiting pair
in the Lagrange test branches, the sine-3 coefficient is
divisible by both the total cube-root scale and the
test weight, with its quotient nonzero at balance:
the exact triangular boundary derivative was computed
in the preceding edge note and is now multiplied by A.
In particular reflection at zero test weight makes the
sine-3 term vanish exactly there. For the Euler test
branches a simpler argument replaces the equal-primary
sixth-order computation. The degree-two profile coefficient
has nonzero mode 4 at a balanced zero-test-weight limit
by Q_4. The first-order cubic has only modes 1 and 3
at every ratio, so it cannot cancel mode 4. The normal
profiles are analytic through the zero test weight using
its divided regular equation, and the needed coefficient
persists uniformly near the limiting ratios.

## Scalar site with three lights: simplex vertices

Let (1-a-b,a,b) be the ratios and e=a+b→0. The leading
test circle and the scale identities are unchanged. Use
the proof of the equal-primary vertex addendum, with
the following explicit modifications. Put delta equal to
the cube root of the total trailing mass, and f(theta)
the angular derivative of P_3 on the test circle of
radius r=h^(-1/3). It has modes 1 and 3, its third mode
has both Laurent extremal coefficients nonzero, and all
its real zeros are simple. The first-order scaled heavy
correction is constant in the angular energy; using
the common smooth field in the difference equations
costs only O(delta²+e) as before. In particular
the point is not presumed to have any equilateral
symmetry of its own.

* **Separated angles with e/delta bounded.** The indirect
  interaction is unchanged, so g(u)=1/[2r sin(u/2)]-cos(u)/r.
  The limiting equations are f(theta)=a0 g'(u),
  f(theta+u)=-b0 g'(u), with a0,b0>=0. These have a finite
  complex central fibre. To see this, let Z=exp(i theta),
  q=exp(i u/2); then f is a Laurent polynomial F,
  while g' is rational in q and has a double pole at q=1.
  The equations are algebraic on the torus away from
  poles. An algebraic curve of solutions cannot have q
  constant because either angular Laurent equation
  then gives finitely many Z. If q is nonconstant,
  pass to the normalization of a projective completion
  of such a curve and consider any point above q=1.
  With both a0,b0>0, F(Z) blows up there, so Z tends
  to zero or infinity. Since q²→1, the ratio
  F(Z q²)/F(Z) tends to 1 by the extremal Laurent
  coefficients. But the equations make this ratio
  the negative constant -b0/a0, a contradiction.
  If just one coefficient is zero the corresponding
  angle has F=0 and is locally fixed; the other
  Laurent value then remains bounded as q→1,
  again impossible. If both vanish both angles
  take finitely many values. This proves complex
  isolation in the separated-angle charts and hence
  finite nearby fibres by the same compact
  analytic argument used previously.

* **Separated angles with e/delta unbounded.** The
  limiting gaps are pi/3, pi, 5 pi/3 as before; each
  has g'' nonzero. At either gap different from pi
  the collective first-order angular profile has
  nonzero mode 1, since two nonnegative weights
  cannot make a weighted combination of 1 and exp(iu)
  zero there and B is nonzero. At pi it is nonzero
  unless the weights balance. In that balanced
  limit, eliminate the relative gap using its regular
  stiffness. Its leading quadratic-in-(delta/e)
  correction is the nonzero constant times
  f(theta)^2 from the normal contraction, yielding
  a nonzero mode 6 because the mode 3 of f is nonzero.
  The direct second-order angular contribution at
  e=0 vanishes by the same scaling as in the
  equal-primary proof; the first-order term has
  no mode 6 at every e. If a test weight tends
  to zero the larger source still fixes the gap
  by the divided equation of the lighter test.

* **Colliding angles.** All scale estimates and the
  two normal-coordinate charts in the vertex note
  use isotropy of h and the derivative estimates
  of the common field, not the absence of the cubic
  mode 1. In the radial chart, divide the angular
  mean by delta using the exact rotational symmetry
  of the zero-delta limiting isotropic field; the
  limiting angular equation is f(theta)=0.
  In the tangential chart the normalized angular
  mean again gives f(theta)=0, and the torque
  difference divided by the angle gap and delta
  gives f'(theta)=1/(r|v|³) after coupling to
  the relative tangential scale v. Since f has
  simple zeros, the comparison forces the same
  scale (e/delta)^(1/3) as before whenever this
  branch is possible. Only positive curvature
  f'(theta)>0 permits that gap, and the gap
  derivative and the angular mean derivative
  are both nonzero. Thus both charts remain
  locally isolated for all vanishing rates.

All cluster allocations are now covered by the inherited
regular-site results and the scalar-site alternatives above.
For any sequence of non-isolated physical points with all
three trailing masses tending to zero, the standard compactness
and scale arguments place a subsequence in one of these finite
local fibres, a contradiction. Fixed positive physical fibres
are semialgebraic, so isolation implies finiteness. This is
a candidate for the two *isolated fixed primary ratios*,
not a claim for their entire three-dimensional neighborhoods.
The prior restricted-degeneracy literature and analytic
hypotheses compared in the previous notes remain relevant;
the new check is a scalar-but-regular Hessian and its
reflection-symmetric multi-light reductions, not a new
enumeration of restricted critical points.
