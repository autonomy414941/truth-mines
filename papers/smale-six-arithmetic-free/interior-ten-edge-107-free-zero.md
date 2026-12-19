# Type 107: zeros of the free point's distance to the unused anchor are finite

Author reduction, not a full exclusion. A,F,G are the
fixed real triangle at labels 0,1,2. The remaining fixed
bars are AS and FT (S=4,T=3), and Q=5 is free. Place G
at the origin in the fixed triangle frame, and use
multiplier one. On the complete physical curve consider
a zero of GQ. At this place q_z*q_w→0. The other
coordinate of each radial pole mover S or T tends to
the corresponding nonzero coordinate of its own
anchor, by its fixed positive radius. At the two
other fixed vertices the radial pole's distances
diverge. In particular no radial pole creates a
singular interaction at G.

If Q poles, its other coordinate tends to 0 and it
has diverging distances to both A and F. The G
strong row shows that the centre's pole has the same
column as Q's pole and strictly larger rate than Q:
a force from a coordinate pole divided by the vanishing
GQ cube exceeds that coordinate pole. If Q is finite,
it can coincide in one column with at most one of
A,F at this GQ zero, since it has a zero limiting
coordinate and A,F are nonzero and distinct in both.

Suppose both S,T pole. If their pole columns are
opposite, the centre has poles in both columns:
for finite Q this is immediate, and a pole of Q has
strictly lower order than the G strong row requires,
so its own pole column still has a larger radial
pole. Choose one of A,F where Q is regular (any if
Q poles). Its only unbounded force can come from
its own radial pole mover, which has a bounded
complementary column, contradicting one centre pole.
Thus both radial poles must share one column, say z.

If Q is finite, G has bounded weak w row apart from
Q, so Q has a unit z limit and zero w limit (if both
coordinates vanish, both GQ force components diverge).
At A and F the weak centre is bounded, as is the
weak force of each radial pole (the own fixed-radius
force has bounded weak component, the cross force
is regular). If Q were singular at an anchor, the
finite Q interaction has both force components
diverging there. The weak row forbids it. Thus Q is
regular at both A and F, as it also is when Q poles.
In all cases Q's complementary w limit is zero, so
its distances to both radial poles diverge. The G
row requires a centre z pole. The A and F leading z
rows now show that S,T have the same pole order and
that, with leading quantities after division by a
common pole,
    c_z = m_S z_S/r_AS^3 = m_T z_T/r_FT^3 .
Their weighted pair sum of the strong rows cancels
their mutual force identically, regardless of ST's
metric or their relative leading coefficients. All
the external forces of S,T except their own anchor
forces are lower order. Thus this pair sum gives
    (m_S+m_T)*c_z = m_S*z_S+m_T*z_T-(m_A+m_F)*c_z .
Since Q is finite or has lower pole order, also
M*c_z=m_S*z_S+m_T*z_T. Thus M=m_A+m_F+m_S+m_T,
impossible with positive G and Q.
Thus both radial movers cannot pole.

Suppose exactly one radial mover poles, say S in z.
The centre has its z pole coming from S alone (if
Q poles it has strictly smaller order and must be
in this same column). If Q finite, the G weak row
makes w_Q tend to zero and z_Q a unit as above.
The anchor F opposite S cannot balance its centre
pole unless Q is singular there, since S-F diverges
and the F-T radius is fixed with T finite. In particular
Q cannot pole in this case, and Q is regular at A.
At A, T cannot be singular: its force components between finite points would diverge in both columns, and
the weak row has no other singular term or centre
pole. This also makes w_T distinct in the limit from
w_A. Therefore ST diverges, as does SQ since w_Q→0
and w_S→w_A≠0. The A strong row now gives r_AS^3=M,
since c_z comes from S alone. The S strong row, with
all other forces of lower order, gives
m_A/r_AS^3=1-m_S/M, again impossible.

Finally if neither S nor T poles, Q cannot pole at a
GQ zero by its own strong G equation, which would
demand a centre pole faster than Q. Therefore all six
positions are finite at every GQ zero. Further force
conditions at the finite collision supports, where G
may also collide in one column with S or T, are still
needed to exclude this graph.

## Finite-support reduction on the noncollinear, unequal-bar regime

Assume in this section the fixed triangle A,F,G is not
collinear, and the fixed AS and FT lengths each differ
from both other distances out of their own anchor.
The latter hypothesis excludes a radial mover actually
coalescing with any fixed vertex at the finite place.
These are restrictions on fixed bars, not on the masses.

At a finite place, equality of limiting z respectively w
coordinates gives two partitions of the six vertices.
A zero link belongs to one or both partition classes.
No fixed edge may occur. A vertex of zero degree one
is impossible since every finite vanishing link has both
force components divergent. A vertex of zero degree two
must have both incident links of the same type (z-only,
w-only, or both). Indeed cancellation in each column
requires matching force orders, hence matching distance
orders and the two coordinate difference orders, by
adding the force equations for the orders first.

Furthermore a radial mover cannot have its two limiting
coordinates taken from two different fixed anchors:
neither can be its own anchor, and the product of the
two vectors from its own anchor then has nonzero imaginary
part from the noncollinear fixed triangle, contrary to
its positive fixed squared radius. If both radial movers
share a G coordinate, they cannot also coincide in the
other: with G=0 and, say, the common z coordinate zero,
we have
    w_S=w_A*(1-AS^2/AG^2),
    w_T=w_F*(1-FT^2/FG^2).
The factors are nonzero real and w_A,w_F are noncollinear
over the reals.

The exact partition inventory `verify-107-finite-support.py`
leaves eleven possibilities up to column exchange under
these geometric conditions: two single triangles, two
pairs of triangles meeting only at Q, three pairs of
triangles sharing an actual-coincidence edge, three
four-cliques with one actual-coincidence edge, and one
pure one-column four-clique. The following eliminates
all but the single triangles and the pure four-clique.

For two triangles meeting only at Q, the one not
containing G consists of another anchor, the mover
attached to the third anchor, and Q. In the orientation
with common z coordinate, write them A,T,Q (or exchange
A,F), with z=z_A and w_Q=0. Each triangle's internal
forces are bounded at its unshared vertices, and hence
at its shared vertex by antisymmetry. Their strong/weak
leading balance therefore forces their three distinct
off-column w positions to lie on a real line, by the
finite three-body comparison. Here w_A,w_T,0 must be
real-collinear. Rotate A to a real positive coordinate
and write F=x+iy with y≠0. Then
    w_T=conj(F)+FT^2/(A-F).
Its imaginary part vanishes only for FT^2=AF^2, in
which case w_T=w_A. This is impossible for the pure
triangle, and was already forbidden by the bar hypothesis.

For two triangles sharing an actual pair, their two other
vertices have degree two with opposite coincidence columns.
The two links at each have equal distance orders k,h>0,
respectively, and unit off-column differences. Thus
the shared pair's coordinate difference orders are at
least 2k,2h. Its force in the column in which the first
triangle's unshared vertex has unit differences exceeds
the forces on both its external incident links: it grows
at least 3k+h, as opposed to 3k and h (or exchange
columns). This cannot be balanced.

For a one-column four-clique with exactly one actual pair
X,Y, call their common-column difference order u and
their other-column difference order v, both positive.
The XY force in the common column has growth (u+3v)/2.
Therefore X and Y each need another vertex whose
common-column difference order is at least u+3v>u,
since all their other off-column differences are units.
These must be different vertices by the ultrametric
inequality, producing two separate closest pairs.
At either of these other vertices, the force from its
close endpoint in the common column exceeds both
remaining forces, whose difference orders are exactly
u and whose off-column differences are units. Contradiction.

## What the pure four-clique forces

All four off-column limits are distinct. Three of them
G,S,T are noncollinear over the reals by the displayed
radius formulas. The four common-column difference
orders must all be identical. Indeed at the fastest
order no closest component can contain exactly two
vertices (the sole fastest force at its endpoint cannot
cancel); if orders differ, the only alternative is a
proper closest triple and an outsider. The triple's
own strongest forces in both columns dominate the
outside forces (off-column differences are units).
They satisfy the source-free triangle equations, so
their three off-column positions are on a real line.

Normalize that line to the reals, writing its three
distinct positions as w_i and the outsider as W.
From the outsider, the three common-column displacement
leading coefficients agree because the triple is
strictly closer internally. Its two source-free leading
force rows give
    sum_i t_i = sum_i w_i*t_i = 0,
where t_i is a common nonzero factor times
m_i times a signed choice of (w_i-W)^(-3/2).
Thus all nonzero ratios t_i/t_j are real. After squaring,
the ratios (w_i-W)/(w_j-W) have cubes positive real.
If W is not real, the three arguments of w_i-W are
all in an interval of length less than pi, with no
two on the same ray (the w_i are distinct). Three
distinct rays separated by multiples of 2*pi/3 cannot
fit there. Therefore W is real, contradicting the
noncollinearity of G,S,T. This excludes a proper
closest triple.

At the common order, let Z_i be the distinct rescaled
common-column positions, W_i the distinct off-column
positions. The signed inverse-cube force matrix, with
mass weights m_i*m_j on its off-diagonal entries and
chosen diagonal for zero row sum, annihilates the
constant vector, Z, and W. If these are independent
over C, the matrix has rank one since all off-diagonal
entries are nonzero. Opposite two-by-two products of
off-diagonals coincide. Cubing the corresponding
ratios of squared metrics gives equality to 1.
Equivalently for cross ratios
    u=(Z_1-Z_2)*(Z_3-Z_4)/((Z_1-Z_3)*(Z_2-Z_4)),
    v=(W_1-W_2)*(W_3-W_4)/((W_1-W_3)*(W_2-W_4)),
one has uv=alpha and (1-u)*(1-v)=beta with
alpha^3=beta^3=1. Thus v is on an explicit finite
list (quadratics with u+v=1+alpha-beta). If those
three kernel vectors are dependent, the two scaled
columns are related affinely, a different case not
eliminated by this rank argument.

Consequently the remaining generic-geometry GQ zeros
are two isolated resonance triangles, or the common-
order pure four-clique with the rank conditions
above. Collinear anchors and the reserved equality
bars were not excluded by this finite inventory.

### The affine-dependent four-clique also has finite cross-ratio support

If the constant, Z and W vectors are dependent, then
Z_i=a*W_i+b with a≠0. For each pair the leading squared
metric is a*(W_i-W_j)^2, so choose one square root of a
and write the signed metric root as
epsilon_ij*sqrt(a)*(W_i-W_j), with epsilon_ji=-epsilon_ij.
The source-free strong force equations therefore become
a skew-symmetric 4-by-4 linear system
    K*m=0,   K_ij=epsilon_ij/(W_i-W_j)^2,   K_ii=0,
after cancelling a common nonzero scalar and a possible
overall sign. Its determinant is zero since m is nonzero.
The determinant is the square of its Pfaffian. In terms
of the same off-column cross ratio v, its Pfaffian
condition is
    +/- (1-v)^2 +/- v^2*(1-v)^2 +/- v^2=0.
Indeed the three Pfaffian terms are signed inverse squares
of the three opposite edge products; multiply by their
common denominator and use the Plucker relation. Each
sign choice yields a nonzero polynomial (its constant
coefficient is +/-1). Hence this case also has only
finitely many possible off-column cross ratios.

In the pure four-clique, the off-column limits at G,S,T
are already fixed by the bars. The finitely many
cross-ratios therefore give finitely many limits for
Q there (a fractional linear transformation of its
off-column position). This includes both affine rank
possibilities, and is only a support restriction, not
the exclusion of either set of signed force equations.

## No GQ poles for a triangle with unequal relevant sides

This section is separate from the finite collision inventory.
Assume the fixed side AF differs from both AG and FG.
This argument permits collinear anchors and places
no restriction on AS or FT.

Suppose GQ has a pole. Q is unbounded. If both radial
movers pole, choose a column and a coordinate with
largest pole order N among all the movers. At G the
radial forces are bounded, and the Q force is of lower
order than N because GQ diverges. Thus the centre has
no order-N coefficient. The largest coordinate order
must be attained by a radial mover: otherwise a largest
Q coordinate gives a nonzero centre coefficient in its
column. At the anchor of a radial mover of that order,
its own fixed-radius force has order N, the cross
radial force is bounded, and the centre has lower
order. Hence Q's distance to that anchor cannot
diverge, since its coordinate orders are at most N.
This forces Q to have just one pole column and the
other coordinate to tend to that anchor's nonzero
complementary coordinate. Consequently QG has squared
metric of exact pole order equal to Q's growing
coordinate, and its force at G is bounded; the
centre is now bounded in both columns. At the other
radial anchor, the Q force and the cross radial
force are bounded, while its own radial force
poles. Contradiction.

If neither radial
poles, Q certainly cannot have two pole columns:
all of its pair distances would diverge, making its
own force too small to balance its displacement
from the centre. If it has a single pole column,
the centre's other column is bounded. At least
one of A,F has regular Q, since only one fixed
anchor can match the bounded complementary coordinate.
There the lone finite other radial mover cannot
balance that centre: its force is bounded if its
distance does not vanish, or has both components
diverging if it vanishes. Thus neither-radial-pole
places are impossible.

Now let exactly S have a pole, in z (interchange A,F
for the other case). If Q poles in both columns, F
has only bounded forces and cannot balance its w
centre pole from Q. If Q poles in the opposite column, the centre has
both poles. At F the only possibly unbounded force
comes from Q. Its strong w force must match the Q
centre pole, so the inverse cube of QF must tend to
the unit 1/M (after dividing by its mass and large
coordinate). But then this Q force is bounded in z,
where Q has a bounded coordinate, and cannot match
the independently diverging z centre from S.
This excludes opposite pole columns in any geometry.

Thus S and Q both pole in z. At G and F, Q does
not in general have a bounded strong force merely
because its distance diverges. At G however its
weak force is bounded. Therefore GT cannot vanish,
since T is finite and a zero would have both
force components divergent. Then the G z equation
shows that the centre is strictly lower order
than Q's pole. The order and weighted leading
coefficients of the two poles S,Q consequently
agree up to the negative real ratio -m_S/m_Q.
At A, Q-A cannot diverge: if it did, T-A cannot
vanish in the bounded weak row, and no force could
balance S's strong fixed-radius force at its leading
order. Thus Q and S have the same complementary
limit w_A. In particular Q distances to F and G
diverge with their squared metrics of exact pole
order that of z_S, so both Q forces there are now
bounded. This also bounds the centre using G.

Subtract the fixed triangle rows at F and G. Their
constant fixed-anchor contributions drop out after
subtracting the value at the limiting T (as all
the pole contributions there tend to zero). The
weak residual from S,Q is O(z_S^(-3/2)). The strong
residual has exact order z_S^(-1/2): at either anchor
j=F,G the leading strong coefficient is a common
factor times
    (w_A-w_j)^(-3/2)*( +/-m_S +/- i*m_Q*|-m_S/m_Q|^(-1/2) ).
Its absolute magnitude is a positive constant times
|A-j|^(-3/2), regardless of signs. Since AF≠AG,
the two coefficients cannot agree. Thus the weak
T contribution to the force difference vanishes
to at least three times the order of its strong
contribution. Both are analytic functions of its
local coordinate on the FT circle at the limit,
since GT does not vanish. The strong contribution
is nonconstant on the germ by its nonzero order.
Therefore the weak function at the limiting point
must have first and second derivatives both zero.

But this never happens. Scale and rotate F to
(1,1) with G=0, and write T as x=1+y, w=1+r/y,
where r=FT^2/FG^2>0. The weak function, up to an
overall fixed factor, is
    g-h = w/(x*w)^(3/2) - (w-1)/r^(3/2),
where the first power uses the actual signed root.
Its logarithmic derivative L=g'/g is independent
of that sign. If its first and second derivatives
both vanish, g*L=h'≠0 and
    L^2+L'+2*L/y=0,     r*y^4*L^2=x^3*w.
The second is from squaring the first derivative
condition and uses g^2=1/(x^3*w).
The exact script `verify-107-pole-weak-critical.py`
takes the resultant of these polynomial numerators:
it is a nonzero constant times r^6*(r-1)^4 times
the degree-ten polynomial P stated in the script.
P is positive for all r≥0 by three positive-coefficient
fractional-linear charts on [0,1] and a positive
Taylor shift at 1 for r≥1. At r=1 cancel the
denominators first and the two numerators have gcd 1.
Thus the critical derivative condition is impossible.
This excludes a GQ pole in every case. A nonconstant
meromorphic distance must have a pole on the complete
curve. Hence type 107 is impossible under the stated
unequal relevant side hypotheses, including collinear
anchors. No equality assumption on the radial bars
was used. The remaining anchor regimes AF=AG or
AF=FG need separate arguments.

In a remaining isosceles regime, the leading coefficient
comparison gives a further explicit necessary condition.
If the pole radial is S attached to A, put
a=m_S, b=m_Q*(m_S/m_Q)^(-1/2), and
v=w_A-w_F, u=w_A-w_G. Then the strong leading
coefficients can agree only when
    (v/u)^3 belongs to
    {1, ((a+i*b)/(a-i*b))^2, ((a-i*b)/(a+i*b))^2}.
This follows immediately by squaring the strong
coefficients at F,G, removing their overall signs.
Without membership in this set, the same derivative
certificate excludes that pole despite the equal
lengths. Reflect for a pole attached to F.

## At an isosceles pole the other radial bar is forced equal to a base edge

Use the only possible GQ pole from the previous section:
S and Q have opposing mass-weighted z poles anchored
at A, their complementary limits w_A coincide, and the
centre is bounded. Suppose the exceptional strong
coefficients at F,G cancel, so AF=AG=R. Translate A
to zero and retain all signs of the finite variable
distances.

First AQ and AT are both units at this place. AQ cannot
diverge by the preceding leading A-row argument. If AQ
vanishes with order k>0 and z_S has pole order N, then
w_Q has order N+2k. Q's weak force at A has growth k-N
and its strong one growth N+3k. If k≤N, the weak force
is bounded and finite T cannot have a zero AT (both
its force components would diverge). Then Q's strong
force is unmatched. If k>N, the finite T force would
have to match growth k-N in the weak column and have
a strong component of growth N+3k. The growth of
either component of a finite collision force is at
most three times that of the other, since its two
coordinate-difference orders are nonnegative. Thus
the strong T growth is at most 3(k-N)<N+3k, again
impossible. So AQ is a unit, and the weak A row
then also excludes AT zero.

Write tau=z_S^(-1/2) for orders in a square-root
extension. Boundedness of the centre gives
z_Q=-(m_S/m_Q)*z_S+O(1). Fixed AS and the unit AQ give
w_S,w_Q=O(1/z_S). Thus the strong force contributions
from S,Q at F,G have their displayed nonzero leading
coefficients at order tau, followed by O(tau^3).
Their weak contributions start in order tau^3.
The exceptional equality of the strong coefficients
is consistent with this estimate; when it fails the
previous derivative contradiction already applies.

By the weak F-minus-G equation, the weak analytic
force difference of the finite T varies by O(tau^3).
At its regular limit this function has a nonzero
first or second derivative by the exact critical
certificate above. Its circle parameter therefore
varies by O(tau^(3/2)), hence so do both T coordinates.
The individual F rows now give
    c_z-c_z(0) = C*tau+O(tau^(3/2)),  C≠0,
    c_w-c_w(0) = O(tau^(3/2)).
Here C is nonzero because the two opposite pole
coefficients have perpendicular phases and positive
magnitudes. At A, combine the strong row with the
bounded weighted sum of the two pole coordinates.
Since AS is fixed and AT a unit, dividing by z_Q gives
    r_AQ^(-3) - r_AS^(-3) = O(tau^2).
This fixes the limiting signed inverse cube and
gives AQ^2-AQ^2(0)=O(tau^2) as well.

But the constant inertia is
    I = sum_i m_i*z_i*w_i - M*c_z*c_w.
In the A frame all its first-sum terms except T and
Q are fixed, and the T variation is O(tau^(3/2)).
The displayed nonzero order-tau term forces
c_w(0)=0. (The multiplier-one inertia is constant
on the physical algebraic curve, by the usual
stationarity and homogeneity identity.) Therefore
    m_F*w_F+m_G*w_G+m_T*w_T=0
at this limit. The weak A equation and AF=AG now
give (r_AT^(-3)-R^(-3))*w_T=0. Because AT is a unit
and T is bounded, w_T≠0, so the signed r_AT^(-3)
equals R^(-3).

If A,F,G are noncollinear, w_F and w_G are linearly
independent over the reals in this A frame. The
weak F equation, substituting the preceding mass
sum, has coefficient of w_G equal to
    m_G*(r_FG^(-3)-r_FT^(-3)).
The other coefficient, on w_F, is real because
all adjacent lengths in this F limit are fixed
positive, except collapsing force corrections
that tend to zero. Consequently FT=FG and the
coefficient of w_F also gives
    m_A/R^3+(m_F+m_G+m_T)/FG^3=1.
The weak G equation then similarly gives
r_GT^(-3)=r_FG^(-3): its residual factor is
m_F*w_F+(m_G+m_T)*w_G≠0. These equations constrain
the isosceles candidate in addition to its signed
strong phase condition. In particular the generic
type 107 exclusion extends to isosceles noncollinear
anchors unless the *other* radial bar equals FG
(for an S pole, FT=FG), or its reflected alternative.
They do not yet exclude an equilateral or collinear
balanced limit.

### Only one nonequilateral noncollinear angle can remain

Scale the equal side R to 1 and rotate F to (1,1) in
the A frame. Write G=(g,g^(-1)) with |g|=1, g nonreal,
and put D=FG^2=2-g-g^(-1). If the signed cube conditions
from the preceding section hold, there are cube roots
alpha,beta of 1 such that for T=(z,w),
    z*w=alpha,  (z-1)*(w-1)=D,
    (z-g)*(w-g^(-1))=beta*D.
Set C=2-D, S=1+alpha-D and P=1+alpha-beta*D.
Then z+w=S, z/g+w*g=P, and multiplying these two
linear identities gives
    C*S*P-S^2-P^2=alpha*(C^2-4).
The exact nine-case script `verify-107-isosceles-limit.py`
takes the gcd of the real and normalized imaginary
polynomials for D. Apart from D=0 it leaves only
    alpha=beta=1, D=3;
    alpha=beta a nontrivial cube root,
        D=(3+sqrt(21))/2.
Here D must be real positive and less than 4.

The actual equilateral case alpha=beta=1 is impossible.
Indeed T is the third equilateral point on the same
real circle, determined uniquely by the two linear
identities, and the weak mass-centre sum with
w_F+w_G+w_T=0 forces m_F=m_G=m_T (the two basis
vectors are independent over the reals). The F strong
row at the limit and the prior scale relation give
    c_z(0)=(m_F*z_F+m_G*z_G+m_T*z_T)/FG^3=0.
Consequently in z_Q=gamma*z_S+c0+o(1),
gamma=-m_S/m_Q, one has c0=0, since the bounded
T and fixed F,G strong contributions have zero
weighted position sum in the limit.

For clarity, the next comparison uses the original
length normalization, with F and G at radius R.
Let Z=z_S, tau=Z^(-1/2), and put A0=AS^2, so
w_S=A0/Z and w_Q=A0/z_Q+O(z_Q^(-2)) by the
AQ unit estimate above. For j=F,G denote the
coefficients of tau in the strong S and Q forces
by A_j and B_j, including the masses and the
signed inverse cubes. Because w_G/w_F is a primitive
cube root, their common factor (-w_j)^(-3/2) differs
by a real sign. The leading cancellation condition
A_F+B_F=A_G+B_G then makes A_F=A_G and B_F=B_G:
the two pair terms have perpendicular phases.
Let D0=A_F+B_F/gamma, which is nonzero for the same
reason. Expanding the S squared metric
    (Z-z_j)*(A0/Z-w_j)
shows that its strong tau^3 coefficient, relative
to its own tau coefficient, is (3*A0+R^2)/(2*w_j).
The Q coefficient has the additional factor 1/gamma
by z_Q=gamma*Z+o(1); there is no constant-offset
correction because c0=0. Therefore the coefficient
of tau^3 in the difference of strong pole
contributions is
    (3*A0+R^2)/2 * D0*(1/w_F-1/w_G),
and in the weak difference it is
    -D0*(w_F-w_G).
Their ratio is (3*A0+R^2)/(2*w_F*w_G).

On the other hand signed inverse cubes GT and FT
agree exactly at the limit (this includes the
actual signs). Hence the derivative of the
T contribution to the two-row difference is parallel
to T-G: the derivatives of the vector differences
cancel, leaving only the derivative of the GT
inverse cube multiplying T-G. That derivative
is nonzero. In the G/F normalized chart with
FT^2/FG^2=1 it could vanish only if the derivative
of x*w=(1+y)*(1+1/y) vanished, equivalently
y=±1; neither value belongs to a point with
GT^2=FG^2 and GT a unit. The first nonvanishing
weak forcing above therefore makes T vary at
order exactly tau^3, and the two force coefficients
must have ratio (z_T-z_G)/(w_T-w_G) =
-R^2/(w_T*w_G). Equating these ratios would make
w_T/w_F a negative real number, impossible for
the two distinct equilateral directions.
Thus D=3 is excluded in this noncollinear setting.

The remaining noncollinear isosceles candidate
has the explicit angle D=(3+sqrt(21))/2, both
nontrivial cube phases equal, and the fixed
radial bar FT=FG. The collinear anchor regime
was not addressed by this calculation.

## Completion of type 107

In the noncollinear nonequilateral candidate, the first
derivative of the weak T force difference is nonzero.
The same derivative check used in the equilateral case
applies: in the F/G normalized chart FT^2/FG^2=1 and
the derivative of GT^2 can vanish only at y=±1,
with squared metric 4 or 0, instead of a cube root
of unity. The weak force difference derivative is
that nonzero inverse-cube derivative times the unit
w_T-w_G, since the two signed inverse cubes agree
at the limit. Hence the T variation is O(tau^3).

At the actual pole, write a=AS>0 and gamma=-m_S/m_Q.
The weak A force from S and Q now has order-tau^2
coefficient
    a^2*a^(-3)*(m_S+m_Q/gamma).
All finite forces at A have variations O(tau^3),
whereas the centre has order-tau^2 coefficient
a^2*(m_S+m_Q/gamma)/M. This uses the equal limiting
positive inverse cubes of AS,AQ and
w_S=a^2/z_S, w_Q=a^2/z_Q+O(z_Q^(-2)).
Thus at the original fixed multiplier lambda,
    (m_S+m_Q/gamma)*(a^(-3)-lambda/M)=0.
If m_S=m_Q, the leading strong phase condition would
require the angle's g^3 to be 1 or -1. But the
nonequilateral value D=(3+sqrt(21))/2 is not a
squared chord from any sixth root of unity at radius
one. Thus m_S≠m_Q, implying a^(-3)=lambda/M.

In the strong S row, the only leading forces are
its fixed A force and the Q force: the distances
to F,G,T diverge since their complementary coordinates
are nonzero in the A frame. Meanwhile
    SQ^2 -> -a^2*(gamma-1)^2/gamma >= 4*a^2.
This is a positive real finite unit. Dividing by
z_S and using the weighted opposite pole ratio gives
    (m_S+m_Q)*r_SQ(limit)^(-3)
       = lambda-m_A*a^(-3) = (M-m_A)*a^(-3).
It is impossible: the right side exceeds
(m_S+m_Q)*a^(-3), while the absolute value of the
left side is at most (m_S+m_Q)*a^(-3)/8. This
finishes the last noncollinear isosceles case.

For collinear isosceles anchors at a remaining pole
of the S type, rotate the A frame so F=(R,R) and
G=(-R,-R). The weak centre limit is zero by the
inertia calculation, so w_T=-(m_F-m_G)*R/m_T is
real and nonzero (AT is a unit). The signed AT
inverse cube equals R^(-3), so its squared distance
is R^2 times a cube root of unity. But w_T-R is
real and nonzero and FT^2=(z_T-R)*(w_T-R)>0 real,
forcing z_T real. It follows that AT^2=R^2, since
1 is the only real cube root of unity. With u=w_T/R,
the FT and GT squared distances are respectively
    R^2*(2-u-1/u),       R^2*(2+u+1/u).
The first is positive only for u<0, and then the
second is nonpositive. Since GT was a unit, the
second is negative. The weak G row nonetheless
forces the signed GT inverse cube real: the other
terms and the weak centre are real, and the
coefficient w_T+R is nonzero. This is a contradiction
to negative GT squared. Reflection covers the
opposite attached pole.

Therefore GQ has no poles anywhere, even in the
equal-side regimes. It cannot be a nonconstant
distance on the complete normalization, closing
type 107 for arbitrary fixed positive six-body
masses. This makes four fully excluded types
(31,47,103,107) in the fifteen-type inventory of
ten varying distances; eleven remain. The proofs
and exact calculations are author-side only.
