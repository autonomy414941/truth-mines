# Equal primaries: the light-ratio vertices and the unrestricted orthant

**Draft candidate.** There exists epsilon>0 such that the physical
planar configuration spectrum of (1,1,1,m1,m2,m3) is finite modulo
orientation-preserving similarity for every 0<m_i<epsilon. No
condition on the three ratios is imposed. By global mass scaling
the same statement applies with any three equal positive primaries.
No value for epsilon, general unequal-primary result, or proof
for all positive masses is asserted.

The preceding notes cover ratios with two fractions bounded below.
This note treats sequences toward a simplex vertex; relabel the
lights so the fractions are (1-a-b,a,b), with a,b→0. Put
mu=m1+m2+m3, delta=mu^(1/3), e=a+b. For limiting heavy
shapes and restricted sites use the exact certificate and the
physical cluster compactness argument from the previous notes.
All noncentral sites have regular, simple Hessian. For a whole
triple there the one-positive/two-test comparable limit is
regular (the two test rows are decoupled at leading order);
if the two test bodies form a nested short pair, use the
companion simple-Hessian nested argument, including the separate
positive-ratio-four angular case. The unique-short-pair analysis
follows from the moment and difference identities regardless of
which of its weights vanish. In particular it implies that
the outer cluster diameter is comparable to delta.

If only one body is at the equilateral center it is regular.
If a pair is at the center and a singleton elsewhere, the only
point to add to the preceding mode-2 argument is the case when
both pair fractions vanish. Set s equal to their total fraction
and use their actual pair-length scale t0=(mu s)^(1/3), and
internal fractions eta,1-eta. The heavy, pair-center and singleton
normal equations still extend at s=0 and at eta=0,1 in the
divided equations. Subtract the zero-gap smooth profile and
divide by mu s eta(1-eta) times gap squared, using exact
cancellation of first gap order and the energy's independence
of the gap when either pair member has zero mass. Use independent
parameters mu,t0 before the physical substitution. The normalized
radial part is then h r²/2+1/r at the origin of parameters,
which is regular. At mu=0 the exact profile is equilateral
rotation invariant and has zero mode 2. The mu derivative of that
mode at t0=0 is the same nonzero singleton-induced Hessian
splitting, now with singleton fraction tending to one; contributions
from the two collapsed light masses are symmetric and do not
split the Hessian. This covers all such pairs. Other cluster
partitions are covered by the regular simple-site results and
the independent local profiles at separated sites.

## Scalar center with all three lights: reduction

Use delta-scaled coordinates y0,y1,y2 for the dominant light
and the two tests. The outer diameter is bounded above and below
in this scale from the moment and outer-difference identities,
and both tests stay away from the dominant light: a vanishing
inner gap must be between the two vanishing weights, as the
short-pair equation gives (inner weight)/(inner gap)^3 bounded.
The weighted mean equation gives center approach O(delta²+mu)
before scaling. In the limit y0=0 and y1,y2 are on the circle
of radius r=h^(-1/3), h the scalar restricted Hessian.
This follows even if the test sites coincide by using their
pair mean equation. In the case of equal nonzero limit gap
scales it follows directly by taking the two test equations.

Solve the heavy equations in the fixed rotation slice and the
dominant body's equation by the IFT, treating the test positions
as parameters. The dominant's leading derivative is hI
and the two outer tests stay away from it. When a=b=0 it
remains at the center by exact equilateral symmetry, even for
positive delta; at delta=0 its response to the tests is
-y1 a-y2 b to first order on the limiting circle. The resulting
divided test equations can be written
P(y_i)=w_j (y_i-y_j)/|y_i-y_j|³ (i,j=1,2 distinct),
where (w1,w2)=(a,b) and P is a common smooth field whose
parameters include y1,y2. With these parameters held fixed,
uniformly in a neighborhood of the limiting circle,
P=grad(h|y|²/2+1/|y|)+delta grad(k Re(y³))+O(delta²+e)
in local analytic coordinates, including derivatives in y,
where k=15/8. One way to see the heavy-parameter orders is
to subtract the energy at zero light displacement and
expand the normal heavy response O(mu): after scaling the
force, its effect is O(delta²), whereas the third derivative
of the unperturbed restricted potential gives the displayed
delta term. This is the same heavy envelope expansion
used in the preceding scalar-center notes. At delta=0 the
normalized exact equations, after the division and substitution,
are rotation equivariant. They reduce to the isotropic-field
three-body equations with weights (1-a-b,a,b).

### Separated limiting angles, e/delta bounded

With angular gap u in (0,2 pi), bounded away from its two
ends, eliminate the two radii by their regular divided radial
equations. The dominant position can be eliminated before them.
These normal reductions extend analytically to a,b,delta=0
and to zero weight of either test. The eliminated energy is
independent of a test's angular coordinate when its weight is
zero, so the corresponding angular force can be divided by
its own weight analytically. Its leading normalized force
consists of the third harmonic from the primary field and
the other test weight times the derivative of the potential
g(u)=1/[2r sin(u/2)]-cos(u)/r.
The second, indirect term is essential: eliminating the
dominant's position contributes the cross term
-ab h y1 dot y2=-ab cos(u)/r. Radial elimination adds no
degree-two term in a,b, since each radial shift is first-order
and its energy curvature carries its own vanishing weight.
There are no self angular terms linear in its own test weight
at delta=0 because the one-test isotropic binary has rotation
symmetry. Uniform remainders in each divided torque are
O((delta+e)^2) on these separated-angle charts.

At a limiting sequence with bounded e/delta, divide both
angular equations by delta. For nonnegative constants A,B
(including zero, absorbing the positive cubic prefactor),
the limiting equations have the form
sin(3 theta)=-A g'(u), sin(3(theta+u))=B g'(u).
If sin(3u) is nonzero, eliminate cos(3 theta) to obtain
g'(u)^2[A²+B²+2AB cos(3u)]=sin²(3u).
Set q=sin(u/2), s=1-2q². If cos(u/2) is nonzero, this gives
(1-8q³)²[A²+B²+2AB(4s³-3s)]
 =64r² q^6(4s²-1)².
The left side has degree at most 12 in q and the right side
has degree 14 with nonzero leading coefficient. The excluded
u values form a finite set locally, and for each u the
remaining sine equation has finitely many theta solutions.
This is a finite *complex* central fibre in each local chart:
the sine functions are holomorphic there, and q as a local
analytic function of u is nonconstant even at u=pi.
Radial and dominant elimination and the compact small
complex-ball argument of the main manuscript now give finite
nearby real fibres, without needing real limiting roots to
be nonsingular.

### Separated limiting angles, e/delta unbounded

Write lambda=a/e and p=delta/e→0. Subtract a reference
angle-independent value of the profiled energy and divide
it by e² after substituting delta=e p. The resulting
angular differences are analytic in (e,p,lambda,theta,u):
at delta=0 the degree-one term in e is constant in angle,
and all angular dependence at general delta vanishes when
both test weights vanish. At e=0 the nonconstant part is
lambda(1-lambda)g(u)
 +p k r³[lambda cos(3 theta)+(1-lambda) cos(3(theta+u))].
Indeed higher degree F terms in delta contribute O(e p²).
At p=0 the profile for any e depends only on the gap u by
rotation symmetry. Its derivative in p there has only
mode 3 in simultaneous angle, apart from constants: it is
the direct cubic field on the isotropic normal solution and
the heavy-response term at that order is constant.

The divided angular equation of the less massive test,
then divided by e, forces g'(u)=0 in the limit, including
when lambda tends to zero or one (the other test fraction
is then bounded below). The roots are pi/3,pi,5pi/3, with
g''=9/(4r),-7/(8r),9/(4r), respectively. If the limiting
lambda differs from 1/2, solve this divided equation for
u by IFT; the normalized total torque divided by delta e
has nonzero coefficient proportional to (2lambda-1)sin(3theta),
because the direct mutual term cancels, and 3u is an odd
multiple of pi. This excludes a continuous angle family.

For lambda near 1/2, eliminate the gap by stationarity of
the normal angular profile divided by e². At the balanced
limit the first-order p term vanishes on each limiting
gap orbit, but its derivative in the gap is
(3/2)k r³ sin(3theta). The normal gap Hessian is g''(u)/4,
nonzero. The quadratic correction after gap elimination
is minus one half of the squared derivative divided by
this Hessian, yielding a nonzero mode 6 at order p².
There is no direct competing order-p² term at e=0 by the
displayed limiting profile, and for every e the order-p
term has no mode 6. Thus the exact mode-6 coefficient divided
by p² tends to a nonzero value even as the rates and
lambda vary. This covers the balanced large-interaction case.

### Colliding limiting angles: radial short pair

Let rho=|y1-y2|→0 and nu=e/rho³. The ordinary test
difference equation bounds nu and gives in the limit
3h e_r e_r^T f=nu f for the unit gap direction f and
the common radial direction e_r. If nu has a positive
limit, it is 3h and the gap is radial. Use ell=e^(1/3),
the weighted test-pair mean p0=r0 e_theta, and the gap
ell z. Combine the weighted mean equations (normalized
by e) with the difference divided by ell. At ell=0
the radial mean derivative is 3h and at the limiting
radial gap the difference block has radial eigenvalue
9h and transverse eigenvalue -3h. The mean has zero
gap derivative there. Thus solve the radial mean and
both difference equations for (r0,z) analytically;
the ratio a/e can include endpoints. At delta=0 the
remaining angular mean equation vanishes identically
by rotational equivariance and the radial reflection
symmetry of the unique normal solution. Divide by
delta; at ell=0 its leading equation is a nonzero
multiple of sin(3theta), by the cubic field term.
Its zeros are simple.

### Colliding limiting angles: tangential short pair

If nu→0, the gap direction is tangential. Choose
lifted angles with u=theta2-theta1→0. Then r2-r1=o(u)
and |u| is comparable to rho. Let Q_i=J y_i dot P(y_i),
where J is the 90° rotation. The exact averaged torque
has zero pair contribution; the exact torque difference has
pair term e r1 r2 sin(u)/rho³. The smooth Q difference
is O((delta+e)rho) because the radial base field has zero
torque and the difference is taken in the same external field.
Consequently nu=O(delta+e), and e=o(delta) since rho→0.
The mean torque divided by delta gives sin(3theta)=0.
The torque difference divided by delta u tends to
-9k r³ cos(3theta) on the smooth side: the radial difference
is o(u), and the higher smooth errors divided by delta
are O(delta+e/delta) in first derivatives. Thus nu/delta
tends to a nonzero positive value in every possible tangential
limit. This proves rho comparable to sigma=(e/delta)^(1/3).

Set e=delta sigma³, theta1=theta, theta2=theta+sigma v,
and r2-r1=sigma w, using a weighted mean radius as the
other radial variable. Work near a limiting v≠0. The
gap divided by sigma is analytic and has nonzero norm here.
The radial pair terms are analytic because the factor
e/sigma³ is delta. Their radial numerators have an
additional factor sigma when taking a radial difference.
The weighted radial mean and radial difference divided
by sigma have limiting blocks (h r0-1/r0²,3h w),
so eliminate (r0,w) by IFT. The mean angular equation
divided by delta and the difference by delta sigma
are analytic: the radial base torque is zero,
and the difference of the same smooth field at coincident
arguments supplies sigma. Their limiting equations are
sin(3theta)=0 and -9k r³ v cos(3theta)=v/(r |v|³),
respectively. With v≠0 these have nonsingular joint
derivative (the first derivative in theta is nonzero,
and the second equation after division by v has
nonzero derivative in v). This completes the tangential
case with no restriction on a/e approaching zero or one.

## Conclusion and review status

The separated and colliding angular cases exhaust the
scalar-center vertex limit. All other partitions were
covered above using the existing restricted, pair, and
nested arguments. Combining the vertex result with the
open-edge and positive-ratio notes excludes a sequence
of non-isolated physical configurations with all three
light masses tending to zero in any ratios. For fixed
positive masses the normalized space is semialgebraic,
and a zero-dimensional fibre is finite. This is a
candidate proof of the stated equal-primary orthant.

Run `python3 verify-light-vertex-angular.py` for exact
symbolic verification of the indirect angular derivative,
three gap curvatures, degree-14 eliminant and tangential
gap derivative. The inherited interval and symbolic checks
still apply. The proof now particularly needs review of the
complex local-fibre transfer for separated test angles
and the two singular charts at a colliding angle; none
of these is a kernel proof. As before the generic theorem of
Tomar does not cover three equal primary masses, and the
nondegenerate-limit theorem of Moczurad–Zgliczyński does
not directly apply to the limiting circles.

The interaction g itself is the classical separated coorbital
interaction (see [Llibre, Proposition 1, p. 512](https://ddd.uab.cat/pub/artpub/2017/222631/appmatnon_a2017v2n2p509-518.pdf#page=4)).
Here its competition with the heavy-triangle cubic and the
colliding-angle regimes are essential; no novelty is claimed for
that isolated coorbital potential.
