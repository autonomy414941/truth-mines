# Pitchfork primary ratio: the remaining two regimes

**Draft candidate.** Let c_P be the exact pitchfork ratio isolated
in the axis-event verifier, c_P approximately 0.271686396094.
For fixed primary masses (1,1,c_P), the six-body physical planar
spectra are finite modulo orientation-preserving similarity for all
sufficiently small positive trailing triples, without any ratio
condition. No effective smallness threshold, finite-count formula,
or corresponding claim at the fold ratio is made.

The preceding singular-primary addendum has already treated the
regular restricted sites, singletons at the pitchfork site, pairs
of positive limiting total fraction, and triples with stiff outer
scale. This note treats the two remaining regimes at c_P.
Every other heavy shape has only regular simple restricted sites
by the preceding exact certificates. All analytic arguments
remain Draft and depend on the companion local-fibre results.

Work near the exceptional point in coordinates x (soft, horizontal),
y (stiff, vertical, measured from the point). The fixed heavy
external potential is even in x. Put y=psi(x)+z, where
psi is the exact stiff critical graph for the fixed heavy potential,
with psi(0)=0, psi'(x)=O(x) and psi even. In these coordinates
write the unperturbed reduced soft potential as g(x).
The chart certificate gives g''''<0 and g''(0)=g'''(0)=0.
Consequently near the origin g'(x)=-K x³+O(x^5),
K>0, and the signed difference of g' at two separated soft positions
x_1,x_2 is negative with magnitude at least a constant times
|x_1-x_2| (x_1²+x_2²). The residual soft force in flattened
coordinates differs from g' by O(|x| z²), using evenness in x
and stationarity in z at z=0. The heavy motion and any satellite
at a distinct restricted site produce a smooth field
perturbation O(M), also in derivatives, where M is total trailing mass.

## Three satellites: no soft outer scale

Suppose all three approach this site, with diameter R much
larger than delta=M^(1/3) and with lambda=M/R³→0.
At scale R the satellites form either three singleton groups,
or a unique short pair of gap r=o(R) and a singleton.
Between groups the attraction coefficients are O(lambda).
In the short-pair case write S for its total mass and
nu=S/r³. The difference equation bounds nu since the
outer field has bounded derivatives. Its internal force in any
individual stiff equation is at most nu r <= C S^(1/3)<=C delta.

Let X=max |x_i|, Z=max |y_i-psi(x_i)|. The stiff equations give
Z<=C[M+lambda (X R+Z)+delta].
Indeed outer stiff differences are O(XR+Z) by the bound on
psi', and the last term allows the inner pair force.
Absorption gives Z=O(delta), since lambda R=delta³/R²=o(delta).
Thus outer gaps are almost horizontal; their horizontal
component is comparable to R. Project each force onto
(1,psi'(x_i)) and compare the two extreme groups' mass-weighted
means. Every cross-group force points outwards and gives a
difference of magnitude at least c lambda R: vanishing
mass fractions are immaterial, because the sum of
the opposite weights in the comparison is M. For three
singleton groups, each outside label contributes at one
or both extreme endpoints and all horizontal gaps are
comparable to R.

In the projected exterior force the difference of g' across
outer groups has opposite sign and magnitude at least
c R (X²+R²). Its sign survives pair averaging because
both pair members lie strictly on the same side of the
third body and their gap is o(R). The smooth errors
are O(X delta²+M), negligible compared to R(X²+R²):
use 2XR<=X²+R², delta/R→0, and M=delta³.
It remains to account for the failure of exact inner-force
cancellation when projecting in different directions for the
two short-pair members. The weighted residue is bounded by
C nu |d_x d_y|. In the original coordinates the short-pair
difference block tends to diag(0,h), so nu has limit 0 or h.
Its off-diagonal coefficient is bounded by
C[X+M+lambda(X+delta/R)].
Here the fixed field is reflection invariant, hence its
mixed derivative is O(X); primary motion costs O(M);
the outer singleton contributes a mixed derivative
bounded by lambda times its vertical slope
O(X+delta/R). In either eigenvalue branch the component
transverse to that branch is bounded by the displayed
off-diagonal coefficient times r (use the other diagonal
equation with denominator bounded from zero).
Therefore the residue is
O[delta² X+delta² M+lambda delta³/R],
using nu r²=S/r=O(delta²). The first two terms are
o(R(X²+R²)) and the last is o(lambda R).
The two opposite signed differences cannot agree.
This contradicts a soft outer scale, including a nested
short pair. The earlier stiff-outer charts therefore
cover all triple clusters at this site.

## Two negligible satellites, with a singleton elsewhere

Only a soft pair not handled by the preceding singular note
requires proof. Let S=o(M) be its total mass, r its gap,
nu=S/r³→0, and let `z0` be the distinct restricted site
of the external singleton of mass M-S. The earlier
soft-pair difference comparison is strengthened by keeping
the negative cubic secant in the inequality. In its notation:
Z<=C(M+nu(X+M)r) and |delta z|/r<=C(M+nu(X+M)).
The transverse gap is o(r), so the mean-value bound
for g' costs -c X² r in the signed soft difference.
Consequently nu+c X²<=C M+o(nu), in particular
nu=O(M) and X=O(sqrt(M)). This also implies
r=O(sqrt(M)). Removing the negligible pair entirely
leaves a regular heavy-plus-singleton solution in a fixed
rotation slice, analytic in the remaining satellite mass:
the heavy and distinct singleton blocks are regular.
Putting the tiny pair back changes its smooth external
field by O(S), in derivatives, with analytic dependence
on small light positions. This is the regular IFT before
either of the two nearby test forces is imposed.

### Certified first-order perturbations

The exact response checker covers every candidate singleton
site outside the exceptional chart. There are five certified
boxes in a symmetry half-plane, three on the reflection axis
and two away (it is not a root-count certificate).
All other boxes exclude force zero. For each possible site
away from the axis, the first-order soft force of the ideal
heavy-plus-singleton solution at the pitchfork point is nonzero.
It includes the displacement of the three heavy bodies,
not just the direct singleton field. For each axial box,
F_x=0 forces the site exactly onto the axis: H_xx has a
strict sign throughout the reflected box, and F_x(0,y)=0.
Its first-order correction A to the soft Hessian on the
stiff critical graph is strictly positive.

The checker solves the mass-metric heavy Hessian response
in the fixed slice with equal vertical velocities for
the equal-mass base sites. For an equilateral triangle
of side one this is the Hessian with diagonal multiplier
term and edge terms m_i m_j(3 d_ij d_ij^T-I).
Its five-dimensional matrix is invertible; interval
Gaussian elimination encloses the response with all pivots
bounded away from zero. For the axis derivative A the
vertical shift of the restricted critical graph is
minus its first-order vertical force divided by H_yy.
The direct singleton contribution and the heavy shifts
are evaluated at that shifted graph. Normalization to
primary mass sum one is used in the checker. The
off-axis first-order forces in its half-plane lie
respectively in [-7,-6] and [2,3]; the axial A bounds
are [6,7], [3,4], [10,12] in increasing axial position.
Replay `verify-pitchfork-singleton-response.py`.

If the singleton is off-axis, the pair mean force
contradicts the nonzero coefficient of M: at X=O(sqrt(M))
the cubic term is O(M^(3/2)), and the pair-projection defect
is O(nu r²)=O(M²)=o(M). The change from the ideal
singleton field is O(S)=o(M). Thus no such soft pairs
are possible there.

### Axial singleton: finite soft pair charts

When the singleton is on the axis, the ideal
heavy-plus-singleton branch is reflection symmetric
in the same slice. Let t=sqrt(M), where M is the total
trailing mass, and parameterize S=t^5 kappa.
The preceding bounds give kappa bounded, since
S=nu r³=O(M^(5/2)). In the ideal branch remove the
stiff coordinate along its analytic critical graph,
denoted psi_M in this proof (the singleton has mass M-S).
There, scaling the soft position by t and the force
by t³ yields the limiting cubic
f(X)=A X-K X³, with A>0 and K>0. The graph shift is
O(M); its slope is O(|x|) by reflection. The difference
between the actual heavy and singleton exterior field
and the zero-pair ideal field is O(S), smooth and analytic.
The remainder in the flattened soft force is quadratic
in the stiff defect for the ideal field.

If kappa has a positive limit, the scaled soft gap D=r/t
is bounded away from zero because nu/M is bounded.
For a nonzero limiting scaled gap, eliminate the two
stiff equations in y_i=psi_M(x_i)+M Z_i after dividing
by M; their limiting blocks are hI. The scaled
soft equations are the two cubic-force equations with
mutual parameter kappa and fixed limiting weights.
Order the pair so its scaled signed gap D>0. Let u be its
unweighted midpoint and let l be the difference of its
mass fractions (each fraction may limit to zero or one).
Then subtracting the equations gives
A-3K u²-K D²/4=kappa/D³.
Their weighted mean, after substituting this equality, is
u(2A D³-2K D^5+kappa)+(3/2) l kappa D=0.
Consequently D satisfies the degree-15 equation
(2A D³-2K D^5+kappa)²(A D³-K D^5/4-kappa)
 -3K D³((3/2) l kappa D)²=0,
with leading coefficient -K³. Near any nonzero real D
these identities apply also to the holomorphic germ
(using the signed analytic physical distance branch).
They give a finite central fibre: D has finitely many
roots, then u² fixes finitely many u. Degenerate real
roots cause no problem by the compact complex-ball
argument. The displayed elimination is checked by
`verify-pitchfork-tiny-pair.py`.

If kappa→0 but D has a nonzero limit, the limiting
points are distinct simple roots of f, so IFT instead.
If kappa→0 and D→0, both members tend to a root U
of f, and nu/M tends to f'(U). To check this last assertion,
use the ideal profile psi_M and let Z_i be the actual
stiff defects. The normalized difference estimates give
|delta y|=O(t r), max |Z_i|=O(S+nu t r), and
|delta Z|/r=O(S+nu t+max |Z_i|). The flattened force
error divided by M r is o(1), using S=O(t^5),
nu=O(t²), r=O(t). The same holds for the O(S) field
derivative of the actual exterior correction. Thus the
difference quotient divided by M is indeed f'(U).
All three roots of f are simple and only the center
has positive derivative, so U=0 and nu/M→A.

Put eta=kappa^(1/3) and use soft mean t U and signed
gap t eta v, where v has a nonzero limiting value.
Parametrize stiff positions by psi_M(x_i)+t² Z
plus a mass-centered difference t² eta w.
The two divided stiff equations (mean divided by t²
and difference by t² eta) are analytic with limiting
derivatives h in Z,w: the soft gap length divided by
t eta is bounded away from zero, and S/(t eta)^3=t².
The perturbations caused by the tiny pair are O(t^5 eta³),
and the difference supplies the additional eta; the
residual stiff defect error in the soft force is quadratic.
The projected soft mean divided by t³ and the soft
difference divided by t³ eta have the limiting equations
f(U)=0, f'(U)v=v/|v|³.
The first is simple, and the second has nonzero derivative
in v at its nonzero limiting root. Thus this final short-pair
chart is regular as well, including zero limiting internal
mass fractions.

Combining these regimes with the preceding regular and
singular-site reductions excludes all converging sequences
of non-isolated physical configurations at fixed c_P.
Semialgebraicity then yields finite cardinality for each
sufficiently small positive trailing triple, as claimed
in the candidate. The parallel fold ratio and the other
scalar-Hessian primary ratios are not settled here.
