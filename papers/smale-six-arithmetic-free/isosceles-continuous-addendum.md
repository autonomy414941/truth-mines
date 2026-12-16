# Continuous isosceles-primary range and a large-ratio tail

**Draft corollary.** For each fixed primary triple (1,1,c) with
1/32<=c<=64, the spectrum of physical planar configurations with
three additional positive masses is finite modulo orientation-preserving
similarity once those three masses are all sufficiently small.
There is no restriction on their mutual ratios. The same candidate
holds for all sufficiently large c (non-effective), as well as the
sufficiently small c case already covered by the binary-intermediate
argument. These are fixed-primary conclusions, not a threshold
uniform in c; in particular no claim is made yet that the three
certified ranges join across both tails.

## Exact bridges for the five finite gaps

The previous band proof covered six closed bands when the two near-equal
primary masses could differ; here take them exactly equal. In each
omitted interval use the chart listed below for the equilateral
primary shape. The intervals are closed and overlap the certified
bands at their endpoints.

| Gap in c | Chart | Verified mass slabs |
|---|---|---:|
| [53/200,3/10] | pitchfork | 4 |
| [99/100,101/100] | equal scalar | 1 |
| [73/50,37/25] | fold | 1 |
| [353/100,181/50] | first unequal scalar | 1 |
| [11,56/5] | second unequal scalar | 1 |

Outside the indicated chart, the positions and restricted force/Hessian
are enclosed by the same outward-rounded dyadic checks as for the
previous bands. All Euler orders are regular and simple without
any exceptions in these gaps. The equilateral shape uses
side-one coordinates (-1/2,0),(1/2,0),(0,sqrt(3)/2).
Its reflection symmetry permits a half-plane search.

- **Pitchfork chart.** The accepted inner rectangle has 0<=x<=1/16
  and |y-y0|<=1/64, where y0 is the documented approximation
  to the singular site's axial coordinate. On the larger rectangle
  with |y-y0|<=1/20, the vertical Hessian is positive. Wherever
  the vertical force can vanish, the implicit slope satisfies
  |dy/dx|<1/2 and the one-variable fourth derivative after
  eliminating y is negative. The larger vertical margin exceeds
  (1/16)/2. Hence from any candidate critical point in the
  inner box, the graph solving the vertical equation extends
  back to x=0 without leaving the larger rectangle.
  Its reduced energy is even by the uniqueness of the
  implicit graph and reflection. If the critical x>0,
  its second derivative is negative: its first derivative
  vanishes at both 0 and x, while its second derivative
  is strictly decreasing for positive x by evenness and the
  negative fourth derivative. With the positive vertical
  Hessian, the full Hessian is indefinite and nonsingular,
  and therefore simple. Any exception in this chart is
  exactly on the axis.

- **Fold chart.** The horizontal Hessian is strictly positive
  throughout a rectangle symmetric in x. For each fixed y
  the horizontal force vanishes at x=0 by reflection and is
  strictly increasing in x. Every critical point in this
  chart is therefore on the axis.

- **Scalar charts.** The full Hessian is positive definite
  throughout each symmetric chart. Strict convexity and
  reflection imply that any critical point in the chart
  is unique there and on the axis: a nonaxial root would
  have a distinct reflected critical point.

The intervals on c and spatial checks are complete:
collision-neighborhood and outer exclusions are those of
the previous band and singular-site replays. The
`verify-isosceles-gap-bridges.py` leaf counts, reported as
(collision, force, Hessian, chart), are respectively
(68,4566,643,129), (17,1179,148,8), (16,1110,147,4),
(20,1275,129,8), (16,1773,190,1) in table order.
Unlike the site-by-site certificates at the five special
ratios, each chart test here covers its entire mass slab.
The axis-event algebra isolated every axial singular or
scalar Hessian at positive c. All five numerical roots
are already treated at their exact c values by the
previous addenda (one equal, two regular scalar unequal,
one pitchfork, one fold). Thus there are no other
exceptions to regularity and simplicity between 1/32 and 64.
The ordinary regular-simple criterion plus the five
exception-specific analytic candidates give the stated
fixed-primary result over the whole closed interval.

## Sufficiently large c: two tiny primary masses

Rescale the primary masses to (1,eps,eps) with eps=1/c and
normalize the multiplier to one. Translate the strong mass
to zero; the primary barycenter b then equals
eps(q1+q2)/(1+2eps), where q1,q2 are the two other sites.
For the equilateral shape both minor primaries tend to
radius one with angular separation pi/3. For the axial
shape with the strong mass in the middle their limiting
radii are one and their angular separation is pi. Indeed
the normalized radius there has cube 1+eps/4.
If the strong mass is an endpoint, let the other two
sites have coordinates 0<x1<x2. Their equilibrium
equations imply (x2-x1)^3<=2eps by subtraction (the
strong-field difference is negative), and by summation
(x1+x2)/(1+2eps)=1/x1²+1/x2². Hence they both converge
to radius one on the same ray. This includes all primary
shapes, with reflections and permutations as appropriate.

Every restricted equilibrium is uniformly bounded and
uniformly away from the strong mass: near that mass its
single inverse-square force dominates the bounded other
terms, and the centrifugal term dominates far away.
A subsequential restricted limit either reaches a
limiting minor-primary site or is on the strong body's
unit test circle away from those sites.

### Separated test positions

In polar coordinates away from the minor sites the radial
force has limiting derivative 3 and can be eliminated
uniformly. Divide the reduced angular force by eps. Its
limit is the derivative of the sum of the two potentials
g(theta-phi_j)=1/(2|sin((theta-phi_j)/2)|)-cos(theta-phi_j),
where the indirect term is exactly the linear centrifugal
shift -x dot b divided by eps. This convergence includes
the first angular derivative uniformly away from the poles.
This classical coorbital function is the same one appearing
in the previous scalar-center notes and in
[Llibre, Proposition 1](https://ddd.uab.cat/pub/artpub/2017/222631/appmatnon_a2017v2n2p509-518.pdf#page=4), without a competing
outer cubic field here.

For equal limiting directions (strong endpoint) the
derivative is twice g', with simple zeros at
pi/3, pi and 5pi/3. For separation pi/3 (equilateral)
or pi (strong middle), `verify-dominant-primary-ring.py`
certifies all angular zeros simple by rationalizing
sin(theta/2), cos(theta/2) with t=tan(theta/4)>0.
The two signs of sin((theta-phi_2)/2) give rational
functions over Q(sqrt(3)) or Q, respectively. Norm
polynomial root isolation with interval filtering
checks each positive root, discards the source poles
and false conjugates, and checks the numerator
derivative nonzero. The roots counted on the two
sign branches are (1,3) for the equilateral limit and
(1,1) for the strong-middle limit. Hence the
restricted Hessian is regular near each separated
test limit: the radial eigenvalue tends to 3 and the
Schur complement in the angular direction is
asymptotic to eps times a nonzero constant. The
eigenvalues are consequently distinct. Only simple
angular limits are needed here, not existence of
each finite-eps equilibrium.

### Tests near a minor primary

In the equilateral case a test can limit to only one
minor primary at a time. Subtract the minor primary's
own equilibrium, using the exterior field with its
self-force removed. If r is the test-primary gap, the
difference is the exterior average Hessian applied to
the gap equals eps times its inverse-square vector.
Thus nu=eps/r³ stays bounded, and the limiting
exterior Hessian has a stiff radial eigenvalue 3 and
a zero tangential eigenvalue. A positive limit of nu
forces the radial direction and convergence to 3;
the test Hessian then has limiting radial/transverse
eigenvalues 9 and -3. If nu tends to zero the gap
is tangential. Project the exterior field on the angular
torque about the strong mass: it is O(eps) in C^1
near this primary, since both the dominant field and
the unshifted centrifugal force are radial. Its
value at the minor primary is zero. Hence the test
exterior torque is O(eps r), while the near-primary
term for a tangential gap is bounded below by a
constant times eps/r². This is impossible as r→0.

For collinear primaries let a_i be the axial locations
and r_i the test distances. A nonaxial equilibrium
requires sum m_i/r_i³=1 and
sum m_i a_i/r_i³=b, by its two force components.
The latter equality alone rules out approaching a
minor-primary site: in the strong-endpoint case both
minor a_i tend to +1 and division by eps yields a
bounded positive weighted inverse-cube sum; in the
strong-middle case equality forces the two minor
distances equal even though their limiting sites are
opposite. So any test near a minor site is axial.
If its transverse Hessian vanished the same two
identities would hold and give the identical
contradiction. For an axial test the Hessian entries
are 1+2 sum m_i/r_i³ and 1-sum m_i/r_i³, always distinct.
Thus the Hessian is regular and simple for tests near
any minor site as well.

For every sufficiently small positive eps all
restricted Hessians are consequently regular and
simple; otherwise a contrary sequence would
have one of the above limits. Apply the same
fixed-primary analytic criterion as in the band
argument. The large-ratio threshold is non-effective
and need not coincide with the finite-band endpoint.

Both the integer/symbolic certificates and these
analytic inferences are included for review. The
finiteness corollaries still depend on the analytic
six-body local-fibre arguments in this Draft, not on
a formal verification or a new enumeration of full
configuration spectra.
