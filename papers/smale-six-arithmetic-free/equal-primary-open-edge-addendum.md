# Equal primaries: uniformity up to an open light-ratio edge

**Draft candidate.** Fix any kappa>0. For sufficiently small mu>0,
the physical planar spectra of (1,1,1,mu a,mu b,mu c) are finite
up to orientation-preserving similarity, uniformly for positive
a+b+c=1 such that at least two of a,b,c are >=kappa. This strengthens
the fixed-light-ratio addendum: one light fraction may now tend to
zero arbitrarily fast with mu. No uniform bound towards a vertex
of the simplex, and no numerical threshold in mu, is claimed.

Take any limiting sequence, permute labels so a,b are bounded
below, and consider c→0 (positive limits were already treated).
Use delta=mu^(1/3). The restricted-equilibrium certificate and
physical compactness arguments from the preceding addenda apply.
In a triple at the same restricted site, the scale comparison
still works: the moment lower bound uses the a,b pair, and any
short pair includes at least one of a,b. Subtraction within a short
pair with r=o(R) gives mu/r³ bounded, since the pair total weight
is bounded below and the quotient from the third body is bounded
by mu/R³. The outer difference then contradicts invertibility
as before. Thus triple distances stay comparable to delta, even
at the open-edge limit. For pairs in separate clusters one weight
may vanish, but pair total weights stay bounded below since there
is only one vanishing weight in the whole sequence.

At noncentral restricted sites the previous simple-Hessian
results apply, including the comparable two-positive/one-test
triple in the complex-isolation argument of the main manuscript.
The rest concerns the equilateral heavy shape and its scalar
restricted Hessian hI at the center.

## Central pair with a singleton at another restricted site

Use the independent external parameter beta from the fixed-ratio
addendum; denote the two weights in the pair temporarily by A,B
and the singleton weight by C. The smooth-energy profile after
normal elimination is analytic in beta, weights, vector gap t e,
and the three variables eliminated before treating the radius:
heavy configuration, weighted pair center, and singleton. Their
normalized equations extend even at a vanishing pair member or
singleton, and the heavy/site diagonal blocks at beta=t=0 are
invertible. The pair center equation divides by A+B, not A B.
After subtracting the no-gap profile the value is divisible by
beta A B t². The factors beta and t² follow as before; the other
two follow because removing either pair member makes its profile
independent of the gap, for all small t and beta. Near each
allowed boundary at most one weight vanishes, so no IFT through
A=B=0 is required. Divide the smooth profile by beta A B t² and
the final radial energy by A B: it now has limiting radial
function h r²/[2(A+B)]+1/r with positive nondegenerate radius r_0
and remains regular at either zero pair weight.

At beta=0 the mode-2 Fourier coefficient of the resulting angular
profile vanishes by equilateral symmetry. When C=0 it vanishes
by the same symmetry at every beta: the singleton affects no
other variables, the pair plus heavy equations are equivariant,
and the chosen slice is invariant under the cyclic primary
permutation followed by rotation. The analytic mode-2 coefficient
is consequently divisible by beta C near a zero singleton weight.
Its mixed coefficient at (beta,delta)=(0,0) is the nonzero
first-order singleton splitting from the exact interval
certificate, times the positive factor r_0²/[2(A+B)]. If C
stays positive the identical formula holds after the single
division by beta, uniformly at a zero pair fraction. This
proves nonconstancy for beta=delta³ under all joint rates
in the open-edge problem.

## Central triple: normal charts at the restricted-binary orbits

At c=0, in delta-scaled central coordinates, the first two lights
are a binary in the isotropic field h with gap L satisfying L³=1/h;
the test light is a restricted equilibrium of that binary.
There are precisely five such test sites. The x-axis force has
derivative h+2 sum w_j/r_j³>0 on each interval between its poles
and tends to opposite signs at the two ends. Off-axis, the y
equation gives sum w_j/r_j³=h and the x equation then gives equality
of the two test distances by the primary barycenter identity.
Those distances are L and the off-axis triangles are equilateral.
At an axial root, W=sum w_j/r_j³>h: for an interior root both
distances are less than L; for an exterior root the nearest
primary gives the sign of the weighted axial force correction
sum w_j q_j/r_j³, using the primary barycenter. Off-axis the
Hessian is the positive definite sum of the two nonparallel
rank-one edge-direction terms. Thus all five test Hessians
are invertible (on the axis the entries are h+2W and h-W).

At each of these zero-weight orbits the two-positive binary
normal block is invertible once rotation is removed (translations
have Hessian h, the radial gap has nonzero Hessian), and the
normalized test equation has the above invertible Hessian with
the converse coupling absent at c=0. There are normal analytic
profiles through c=0: use the mass-metric slice perpendicular
to the limiting light rotational vector and solve the
shape equations, dividing the test equation by c before IFT.
For clarity one may use the two test coordinates as slice
coordinates and eliminate one positive-primary tangential
coordinate with the linear slice equation. The coefficient
of that elimination in each test direction is O(c), so the
divided test normal equations extend; at c=0 their test
derivative is unchanged. The heavy coordinates were
already removed by their regular slice IFT. The limiting
Euler and Lagrange configurations at positive c supply
the continuously analytic reference rotations; their c=0
extensions also follow from this same normal IFT before
the external inhomogeneous terms are turned on. These
profiles are analytic and periodic in angle, locally
uniformly with the ratios. Write d=b-a.

The order-delta mode 3 is given by the mass-centered cubic
moment as in the fixed-ratio addendum. If a,b are unequal at
the limit and c=0 this moment is nonzero, since the other
light has weight zero. It remains to treat d,c→0.

## Noncollinear test branches at the balanced edge

Orient the first two uncentered vertices at -1/2,+1/2 and the
test vertex at i tau, tau=±sqrt(3)/2, with actual side scale L.
In the weights a=(1-c-d)/2,b=(1-c+d)/2,c, the derivative with
respect to c of the imaginary part of the mass-centered
complex cubic moment at c=d=0 is -3 tau/2, before multiplying
by L³. At c=0 the angular energy is the profile for a
two-light cluster with no test contribution, hence it is even
in angle (reflection across the axis of the first equilateral
primary and the reference light-pair axis). Its sine mode 3
vanishes identically there, including for d≠0. It also
vanishes identically at delta=0. Divide the sine-3 coefficient
by delta c. The derivative just computed makes the limit
nonzero, so this mode excludes a constant angular profile
for every joint rate (delta,c,d)→0 with delta,c positive.

## Collinear test branches at the balanced edge

For Euler branches the first-order cosine-3 coefficient at
c=0 comes from the binary cubic, is zero at d=0, and has
nonzero derivative in d there. For c=d=0 the cosine-3
coefficient vanishes identically in delta by exchange of the
two equal lights (angle period pi). Therefore if the exact
cosine-3 coefficient vanishes at positive delta, the analytic
coefficient divided by delta and the implicit function
theorem give |d|=O(c), uniformly as delta→0. It suffices
to exclude zero mode 6 in this range.

Write x for the centered axial positions of the positive-c
Euler reference. For the order-delta² mode-6 term, the
order-delta gradient after translation removal has components
3k(x_i²-M_2), where M_2=sum w_i x_i², times
(cos 3theta,-sin 3theta) in axial/transverse coordinates.
Decompose the centered vector into the axial x component
and its weighted orthogonal component g. The x contribution
to the normal quadratic contraction is O(M_3²): the transverse
direction x is the omitted rotation and the axial inverse has
eigenvalue 1/(3h). The g direction has the two inverse
eigenvalues 1/(h+2ell),1/(h-ell), with ell>h the other
weighted Laplacian eigenvalue. Hence the coefficient B(d,c)
of cosine 6 at this order equals
-9 k² ||g||²/4 [1/(h+2ell)-1/(h-ell)] + O(M_3²).
Translation, the direct quartic, and heavy response are
angle-independent at this order on the reference orbit.
The expansion is in the perpendicular mass-metric slice,
as required for the displayed normal Hessian contraction.

For |d|=O(c), M_3=O(c), and ||g||²/c approaches
(x_test²-R²)²>0, where ±R are the limiting balanced pair
positions. Indeed both pair components of g are O(c), and
its test component approaches x_test²-R². The normalizations
x and weights extend analytically, the pair is separated
from the test, and ell tends to W>h, the restricted
inverse-cube sum at the test, because the divided Laplacian
at c=0 is block triangular. Thus B(d,c)=-b_0 c+O(c²)
in this range, with b_0>0.

The balanced binary at c=d=0 supplies the other sign.
At beta=0 in the central field, use half-gap t and remove
the center by the IFT. Along gap angles 0 and pi/2, the
center displacement is along the x-axis by reflection;
write its leading displacement as A t². The averaged
external potential is obtained from
P(x,y)=L_0(x²+y²)/2 + sum_j |(x,y)-v_j|^{-1}, L_0=1/sqrt(3),
with the equilateral primary sites of circumradius 1.
At each angle determine A by stationarity of the quartic
coefficient. The order-t⁶ profile does not depend on the
center coefficient at order t⁴ because of this stationarity.
The difference between the two sixth-order values, divided
by two, is the cosine-6 coefficient
(-167054193+82104300 sqrt(3))/778688 <0
(verified by the exact SymPy replay). Terms of degree less
than six have only angle-independent components by reversal
and the 120° rotation symmetry. Allowing the heavy positions
to move does not alter this leading coefficient: the
normalized two-light profile is analytic in beta and the
vector gap, is reversal and 120° invariant at every beta,
and beta=delta³ makes the coefficient at t⁶ tend to its
fixed-heavy value. The stationary leading radial gap is
positive and its lower-order radial corrections are
angle-independent. Therefore the order-delta⁴ coefficient
C_0 of cosine 6 after radial elimination has the same
strictly negative sign.

In the analytic full Euler angle profile, the cosine-6
coefficient has no term at orders 0 or 1 in delta for any
ratios. Its order-3 coefficient vanishes at c=d=0 by the
balanced-binary computation and is O(c+|d|) near there.
Its order-4 coefficient tends to C_0. Hence when |d|=O(c)
the coefficient is
delta²[-b_0 c + O(c²+delta c) + delta²(C_0+o(1))],
strictly negative at all sufficiently small positive
delta,c with no restriction on their relative rate.
The two terms of opposite possible scales do not cancel.

## Outcome and replay

Every allowed boundary sequence is covered by analytic
profiles with nonconstant angular energies for positive
masses and sufficiently small mu, or by the pre-existing
simple-Hessian local-fibre arguments. This excludes
non-isolated physical points along any counterexample
sequence, yielding the stated uniform candidate.
Run `python3 verify-open-edge-angular.py` for the exact
balanced-pair and triangular-edge coefficients (SymPy),
as well as the already supplied restricted-Hessian interval
checker. No mechanized proof of the analytic steps, or
extension to two simultaneously vanishing fractions,
is claimed. The prior-art comparison with Tomar's
three-equal-mass exceptional set and the nondegenerate-limit
continuation of Moczurad–Zgliczyński is unchanged.
