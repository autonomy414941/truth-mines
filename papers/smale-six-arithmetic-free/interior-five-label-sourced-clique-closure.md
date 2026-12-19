# Generic five-label sourced four-clique detector

Author proof candidate, conditional on the inherited strongest-depth
classification and cited generic exclusions. The profile is connected
K4+A4: ordinary O,A,B,C, an auxiliary-only E sharing far row A, and one
exterior label. This does not treat intersections of mass divisors.

Use W=1, z=(0,1,t,s) on the clique, masses o,a,b,c, and m_E=e. The
far centroid is a+e+b*t+c*s=0. The shared-column ordinary forces are
f=(−(a+b+c+e),a+e,b,c); the exclusive force in the other column is
zero. Write U for the ordinary edge weights and D_i for their degree
sums. Then N_E=e/2, D_i=N_i-m_i*z_i/2. The quadratic shared moment is

    sum_i (N_i-m_i*z_i/2)*z_i = (a+e)+b*t^2+c*s^2.

The previous proper-image proof shows that at fixed four ordinary
masses the possible e are finite; the sixth mass is free. As always
for a detecting generic real divisor the leading conormal is real up
to scale. The normalization by N_E=e/2 makes every N_i real at
a generic positive point, and makes all normal entries constant along
an orbit scaling just an ordinary mass if its conormal component is
zero. This orbit exists by the Euler tangency argument. The leading
solutions on such an orbit may be evaluated as algebraic Puiseux
branches at scale zero; a physical family along the orbit is not used.

## What a zero ordinary normal entry forces

Let a scaled ordinary mass be m=lambda*m_base, with all other masses
fixed, and suppose N at that label is zero. We use both the shared
force sum U_ij/(z_i-z_j) and the exclusive force sum
U_ij^3*(z_i-z_j)/(m_i*m_j)^2, the latter equivalent to the
w force with the metric identities. The usual metric
w_ij=(m_i*m_j)^2/(U_ij^2*z_ij) is used below only where the
original leading clique has distinct rows and nonzero weights.

If O is scaled, the moment quadratic and all z rows are fixed and
distinct along a branch, independent of o. The opposite forces at
whichever other row contains a maximal order weight to O have
a single o^{-2} term (with a fixed nonzero z difference). Thus if
weights blew up, after dividing by their maximal scale every
O-incident coefficient would have to vanish. The remaining triangle
cannot have a nonzero edge vector with all degree sums zero; the
D_i are bounded. This rules out unbounded weights. The same force
comparison now gives U_Oj tending to zero on every edge, contrary
to the nonzero shared force at O.

If A is scaled, b,c stay positive, so the coefficient of t^2 in
the moment quadratic is a nonzero constant and all rows stay bounded.
At scale zero the centroid is e+b*t+c*s=0, so if A collides it
can meet only one of B,C, and the other three ordinary rows remain
distinct. If it does not collide, or only other rows collide, all
its own z differences are bounded away from zero. Dividing by a
supposed maximal edge pole scale, the unique a^{-2} term at each
other vertex forces every A-incident coefficient to vanish (all
the other z differences are bounded, even if some vanish). The
degree sums exclude a remaining nonzero triangular vector. Hence
weights are bounded, all A-incident weights tend to zero, and
f_A tends to e, a contradiction unless A collides.

In that collision case, say z_B approaches z_A, the two nonmatching
edges AO,AC again have coefficients zero at any proposed maximal
edge pole scale. The bounded D_A then forces AB's coefficient
zero too, which with the degree sums proves boundedness. The
w equations at O,C give U_AO,U_AC=O(lambda^{2/3}), and the
shared force at A gives U_AB/(z_A-z_B) tending to e. By D_A,
U_AB=O(lambda^{2/3}), hence Delta=z_A-z_B=O(lambda^{2/3}).
The additional w-force term at B from A now tends to zero, having
magnitude O(Delta^4/lambda^2). The two other additional terms
have finite limits. If both are nonzero, both w_AO and w_AC
tend to zero by the metric formula, forcing w_OC to tend to zero.
But U_OC and z_OC are bounded and both masses are fixed nonzero,
so the metric forbids this. Since the three additional terms
sum to zero (sum all remaining w equations), neither O nor C
has a nonzero limiting correction. Thus the remaining O,B,C
w forces are identically zero in the limit. Their shared forces
are -(b+c+e), b+e, c: in the B equation subtract the lost AB
term, of limit -e.

If B is scaled (C is symmetric), N_B=0 and s=-(a+e+b*t)/c.
The moment quadratic has t^2 coefficient proportional to b
with a nonzero first coefficient, t coefficient O(b), and
bounded constant. Thus a pole of t would have order 1/2
(at worst, and exactly 1/2 if a pole occurs); then z_C
tends to -(a+e)/c, and the other three rows are bounded
and distinct. The w-force comparison at each non-B row
has a unique B term with factor of order lambda^{-5/2}.
The D_i stay bounded (b*t tends to zero), so the same
maximal-scale argument forces all weights to be bounded
and U_Bi=O(lambda^{5/6}). The shared force at B is then
O(lambda^{4/3}), contradicting f_B=lambda*b_base.
Therefore all four rows are bounded and the three core
rows O,A,C stay distinct.

In this bounded case at most one B edge can have z
difference tending to zero. Each noncolliding B edge
has zero coefficient at any maximal pole scale, by the
w equations at its other endpoint. If there is a colliding
edge BJ, the shared B force then bounds its coefficient
after division by that scale by O(z_B-z_J), so it too
vanishes. Again bounded degree sums contradict any remaining
unbounded triangle. Now the noncolliding B weights are
O(lambda^{2/3}). At a colliding edge they satisfy
U_BJ=O((z_B-z_J)*lambda^{2/3}) by the shared B force,
so the exclusive correction at J tends to zero as the
fourth power of the gap. In the absence of a collision
all three corrections are bounded directly. At most one
correction can have a nonzero limit: two would make both
of the corresponding ordinary w differences to B tend
to zero, again contradicting their bounded core weight
and nonzero z difference. These corrections sum to zero,
so the remaining triangle's exclusive forces vanish.
Its shared forces are -(a+c+e), a+e, c. In the collision
case the lost shared force from the colliding edge tends
to zero (the displayed bound divided by the gap), so
the row equations remain the same.

In both far-mass cases this is the sourced O3+A3 triangle
on the four surviving masses (including E), with one far
row containing E. The remaining three z rows are distinct,
the ordinary weights cannot all vanish because the shared
forces do not, and the zero exclusive force forbids
only one or two edges remaining. Their cyclic weight sum
is zero: if desired take the same fact from the exclusive
force and metric at finite limiting weights; since all
three weights are now nonzero and all differences finite
nonzero, the limiting ordinary w differences exist and
remain nonzero. The limiting degree sums are real because
N and the surviving z rows are real, so all three weights
are real (the opposite weight is minus the incident degree).
Thus the positive-branch cubic ray condition is exactly the
one already derived for the sourced O3+A3 mass surface,
with a,b relabeled as needed. The surviving four masses
are genuinely constrained by that proper detector. The
scaled zero-normal coordinate and the original unused mass
are free on the divisor; hence the divisor coincides with
this O3+A3 surface, as opposed to merely meeting it on a
proper intersection. Its generic exclusion has already
been proved in the earlier triangle audit. Among the
still-unexcluded divisors this leaves full support on all
five labels of the K4+A4 detector.

## Rivals under one freely varying mass

The sixth mass of a five-label K4+A4 detector is free,
and its logarithmic conormal has a single zero entry.
K4+A5/A6 generic detector branches have full support and
are separately excluded. All pure and smaller sourced
profiles are excluded by the prior generic arguments,
or by their smaller support. A pure split O6 cannot
persist upon varying a single mass: its unsourced local
cube condition at fixed conormal has one term of scale
exponent zero and two of exponent two on the affected
triangle. The mixed ten six-mass irreducible cubic and
mixed eleven six-mass cube equation genuinely depend
on each variable (see the prior path analysis). The
remaining five-mass mixed-ten formula is the O3+A4 one-row
mass surface, already excluded if identical. An isolated
auxiliary quadric would likewise be an already excluded
pure auxiliary detector. Other geometrical/disconnected
reductions are as in the depth-shape classification. One
five-label rival needs a separate calculation: O3+A5 with
a W triangle without origin and an exterior V pair in two
of its rows. Its other label is unused in the leading
equations. The W/V centroids and w centre yield precisely
the two-row rational detector of the O3+A6 3+3 audit with
the split auxiliary row merged: use the same a,d,z,k
formulas, but b_1,b_2 are each represented by a single
label. Both normal components of the merged split column
are replaced by their sum. This gives the rational
parameterization of every divisorial branch, since its
exception with equal c_i imposes codimension two as in
that audit. The companion verifier uses these rational
samples to test the K4+A4 conic-and-cubic system in all
60 assignments to its five roles, with no boundary
division. All checked conics and cubics preserve full
degrees and their necessary polynomials have joint gcd
one. Thus the no-origin five-label detector cannot share
a generic K4+A4 divisor. The variants with an origin
are already rank-one or geometrically excluded, as in
the mixed-eight analysis.

For O6+A6 split at one ordinary depth, three shared rows
give a contradiction by the linear row-difference
coefficients: scale a_1 only, then d_1 has a nonzero limit
while d_2,d_3 vanish to at most order one, so the first
cyclic cube uniquely dominates. For exactly two shared
rows the other triangle has constant common row ratio
rho. The one-mass expansions from the split-triangle
scale audit give either a divergent rho or a nonzero
linear coefficient in each bounded branch; both contradict
constancy.

For a shared-label O3--A6--O3 path use the earlier
notation and coupling (e+V)*Y=e*(S-V). If x alone
scales, a divergent wing cannot balance a bounded
positive wing or another divergent wing. With two bounded
wings their limits are y,v and their linear corrections
are both zero, unlike the nonzero linear term on the
right of (e+Y)*(e+V)=e*(e+S). If a single nonshared arm
scales in the first wing, V is fixed and Y affine (the
case V=-e is impossible by the coupling). For bounded
Y its slope is the scaled base mass times 0 or 1 (1
for an attached arm); for divergent Y the affine formula
is impossible. A zero slope cannot match e/(e+V) times
the base mass. A slope of 1 forces V=0; then Y=S
contradicts the positive smaller limit of the affected
wing at zero. The other wing is symmetric.

If e alone scales, the finite shapes Y,V are constant,
and the coupling yields Y*V=0 and Y+V=S. These are
codimension at least two: Y=0 is a proper relation on
x,y,h since alpha=-y/h fails its cubic as x tends to zero
at fixed y,h. On that relation V=S depends nontrivially
on the independently variable second wing (take v tending
to zero: V either diverges or tends to j, while S tends
to x+y+h+j). The symmetric V=0 case is the same. Thus
the shared-label path cannot support a generic divisor
with one freely variable mass. This argument only
excludes it as a competitor here.

## One exterior distance obstruction

At the surviving K4+A4 poles the sixth label is always
the same, since its conormal is the unique zero and all
five detector labels have nonzero conormal. No uniqueness
of internal roles is required. The same coefficient
argument as for O3+A4 applies verbatim: the five core
w leading sites are common, the sole exterior w leading
site is opposite by total mass centre; its z site is
deeper than the core far rows by the auxiliary order
bound. A positive exterior ordinary order would have
to use the unique origin endpoint. At that pole the
exterior fixed-A identity would force a matching
auxiliary order, and the z-force coefficients would
require w_p/(w_p-w_O)=-2, incompatible with the actual
core-mass/total-mass ratio in (0,1). Thus no exterior
distance vanishes at any positive strongest pole.
At a selected pole there is an exterior-to-far squared
distance pole (the sum of z and w depths is -gamma).
On the complete fixed-mass curve that exterior distance
would have no zeros, hence be constant, a contradiction.
This completes the generic K4+A4 detector subject to
the inherited enumeration. This does not address
lower-dimensional exceptional intersections.

## Corollary: the five-label O3+A5 triangle without an origin

The same rival classification also applies when the first
detecting pole is the no-origin O3+A5 type. Its rational
parameterization above has a unique zero log-normal entry
generically, by the all-five-nonzero samples, and its sixth
mass is free. The K4+A4 rival is excluded by the same 60
nonidentity witnesses; other profiles are covered exactly
as for a free-mass five-label divisor. Thus any remaining
strongest pole has the same unused label p and the
no-origin O3+A5 structure, even if the internal row
matching changes.

At every such pole, in the usual normalization, the five
core labels occupy nonzero far z sites at depth gamma
and their two distinct w sites have depth -2*gamma.
Because the ordinary triangle has no origin-row endpoint,
the auxiliary origin residual in its shared z column
must vanish. That residual is minus the sum of the core
m_i*w_i at leading order. The w centre then forces p's
w absolute depth strictly greater than -2*gamma. Therefore
all five w_p-w_i differences have depth exactly -2*gamma.
If s is the maximum ordinary order among the five p
edges, then s<gamma since p is absent from strongest
support. Its physical z force sums ordinary weights
divided by those w differences, so every term has order
at most s-2*gamma. The absolute z depth of p is consequently
at least 2*gamma-s>gamma. Every p distance then has
(z,w) depths (gamma,-2*gamma), and hence a squared-distance
pole, never a zero. This is even stronger than the one
exterior argument for the sourced clique. A nonconstant
exterior distance on the complete fixed-mass curve must
have a zero, which was just excluded at every possible
positive strongest pole. Thus this five-label no-origin
detector is also generically excluded, subject to the
same earlier classification and rivalry caveats.
