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

## GQ pole restriction for a noncollinear triangle with unequal relevant sides

This section is separate from the finite collision inventory.
Assume the fixed triangle is noncollinear and AF differs
from both AG and FG. There is no restriction on AS or FT.

Suppose GQ has a pole. Q is unbounded, and its direct
force at G has lower order than a same-column Q pole,
since the inverse cube of GQ tends to zero. If both radial
movers pole, all forces at G except possibly Q are
bounded, and its leading equation cannot support a
centre pole from Q alone. More directly, the Q force
at G need not be bounded when Q has one pole and GQ
grows slowly, so the centre may have subleading growth.
But every leading Q coordinate pole is then either
dominated by a radial pole or cancelled exactly. In
either event the largest radial pole order is at least
the Q pole order. At that largest order, the G forces
from S,T are bounded and its Q term is lower order,
so the centre's coefficient vanishes. Each radial
mover attaining that order needs cancellation of its
own fixed-radius force at its anchor; the cross radial
force there is bounded. Q can be nonregular at at most
one fixed anchor, since it either has both coordinates
pole or a single bounded complementary coordinate.
If just one radial mover attains largest order,
centre cancellation requires Q in the same column
at the same order, and its corresponding weak limit
is that radial mover's anchor. At the other radial
anchor its own pole force is the sole unbounded
external force. The G row then forces the centre
at that secondary order to match Q's subleading
contribution, not necessarily bounded, so this
case requires an additional analysis below.

We first give the complete result for places with
exactly one radial pole (the only case where the
critical-point test is needed). If neither radial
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
centre pole from Q. If Q poles in the opposite
column, the centre has both poles, and F forces Q
to be nonregular there since its other terms are
bounded. Hence Q distances to A and G both diverge.
The w centre pole at A and G then requires the
finite mover T to have zero distance to both (the
own AS force has bounded w, and S-G diverges).
Its limiting coordinates must be a crossed pair
of real anchors A and G. Fixed FT squared would
then be nonreal by noncollinearity. This is impossible.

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
This proves that at a GQ pole both radial movers
would have to pole. The unequal relevant sides
and noncollinearity hypotheses are used only to
exclude the one-radial case (and its reflection).
