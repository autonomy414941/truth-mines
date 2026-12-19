# Conditional closure over a pure ordinary triangle divisor

Author proof candidate; no independent review claimed. This
is separate from the purely auxiliary route and the boundary
candidate. Work generically on a positive vertical mass
divisor with a physical fibre curve and a purely ordinary
single literal triangle strongest pole. Write its support T.
Its nonzero log-normal is supported exactly on T, in
proportions sigma_i/sqrt(m_i). This follows from both
cyclic force balances and the fourth-power residue law.
Three nonzero terms on the two axes of fourth-root phases
can sum to zero only on one line. The squared identities
then fix their magnitudes. After permutation the mass
equation is x_3=x_1+x_2 for x_i=1/sqrt(m_i).
All masses outside T are freely variable over this surface,
and each other pole's leading normal is either zero or a
common complex multiple of this fixed vector.

Three-variable nonidentities below are used as follows. A
different three-label resonance cannot hold on this surface
if it actually constrains a free outside mass. On the same
three labels, the sourced opposite-pair triangle condition
m_O=(m_A*m_B)^(3/2)/(m_A+m_B)^2 is not the source-free
relation: its inverse square root is generically larger than
1/sqrt(m_A)+1/sqrt(m_B), with equality only at m_A=m_B
(by x^2+y^2>sqrt(x*y)*(x+y) for unequal positive x,y).
A four-cell auxiliary mass binomial cannot be an identity
on T (at least one constituent outside T can vary, with
nonzero derivative). An irreducible cubic depending on
outside masses cannot contain the triple surface (take its
prime ideal as extension from the three variables). In
several sourced cases the origin mass d is forced to be
an explicit function with d^2 in a nontrivial cubic
extension of the other masses. This is incompatible:
if d belongs to T, solving the resonance for d places
it in at most a quadratic extension of the other masses;
if outside T it varies freely.

## Universal support and the pure cases

We use the coarse-class, path and six-label arguments in
interior-vertical-component-audit.md and the physical clique
exclusions in interior-auxiliary-divisor-closure.md.
One correction is useful independently of the auxiliary
mass divisor. The O5 group is impossible universally:
a split has to be a literal triangle outside and a two-edge
path inside a sourced origin coarse class (six actual labels).
If the other column does not split, overlap forces the
outside labels to produce a stronger auxiliary pole.
If both split, the same actual path must be inside both
origin coarse classes by the unsourced parallel-pair rule.
Then the auxiliary group with depths (a,b-3 gamma) has no
label at all: the path has w depth at least b, and the
other triangle is outside the z origin class, so its z
depth is strictly less than a. Thus O5 is impossible without
a different-resonance assumption. Together with the
universal O2/O4/O7 exclusions this leaves ordinary group
sizes 3,6,10,15. A split O6 rules out any further ordinary
group; a literal K4 permits at most one more O3, and
three distinct O3 are impossible by the ultrametric
argument. Pure ordinary K5/K6 and sourced K5 are
excluded by the physical proof independently of Q.
Any auxiliary depth group isolated in both columns
gives the purely auxiliary rank-one necessity on its
labels alone; that binomial is incompatible with T.
Thus there is no isolated auxiliary group at any pole.

A pure O3 must have support T. A pure O6 split into
two triangles has all six log-normal entries nonzero
(the residues sum to zero on each triangle in its
isolated column), impossible. For a pure literal K4
with nonzero normal, it includes T and one outside
label. The force second moments give both
sum N_i*z_i=sum N_i*w_i=0. Hence the T points in
both columns normalize to (0,1,x_2/x_3).
The exterior degree sum is zero, so the three
internal T residues sum to zero. Their magnitudes
are proportional to 1,x_1/x_3,x_2/x_3. The signs
must oppose the long edge to the two short edges,
making the T triangle satisfy the forces by itself
in both columns. The remaining K4 edge incident to
each T vertex would be an unmatched force. A zero
normal in pure K4 encounters the Möbius rank-two
system from interior-auxiliary-divisor-closure.md:
for each finitely many projective and sign choices
there is a relation sum c_i/m_i^2=0 with all c_i
nonzero. At least one of the four K4 masses is
outside T and free, so none is an identity.
For pure O9 (K4 plus O3), the literal triangle
imposes its source-free resonance so is T. It
shares one label with K4 and fixes the common
normal scale at its other two labels. Consequently
the K4 degree sums are all zero, again impossible
by the zero-normal mass relation.

## One ordinary triangle, with auxiliary groups

With two adjacent auxiliary groups each has at least
two labels, and one is small (two/three). Its three
sources force the ordinary labels into the origin
coarse class in that shared column. The remote aux
labels are disjoint by height, excluding a remote
end of at least four. If both ends are small the
ordinary triangle is disjoint from both, too many.
Thus O3 can have at most one neighboring aux group.

For O3+A2, overlap puts the two far ordinary labels
in the same aux pair and gives the sourced triangle
resonance, not T. Its origin component is nonzero,
so if the entire support is these three labels they
are precisely T. Without overlap the w-centre and
aux residual moment argument for mixed five gives
the incompatible four-mass binomial plus the
outside-origin normal component. The binomial
already cannot be an identity here.

For O3+A3, disjoint label sets contradict the w
centre of mass (all six labels used). With overlap
all three aux share one leading w value, and the
ordinary triangle has O,A,B, with extra E in, say,
A's far row. Write z_A=a,z_B=-b and x=a/(a+b)>0;
L_A=m_A+m_E, L_B=m_B. Put
(u_OA,u_AB,u_BO)=(-theta*U,U,-(1-theta)*U).
Then N_O=-U and N_E nonzero, and

    theta^3=m_O^2/(m_B^2*x),    x=m_B/(L_A+m_B),
    N_A/U=(1-theta)+(m_A/(2*L_A))*(x-theta),
    N_B/U=theta-(x-theta)/2.

One of N_A,N_B must vanish to have support three.
If N_B=0 then theta=x/3, forcing
m_O^2=m_B^2*x^4/27, not an identity in the free
outside mass m_B. If N_A=0, theta=(1+s*x/2)/(1+s/2)
with s=m_A/L_A. As the free m_A tends to infinity
this stays in [0,1], whereas theta^3=m_O^2/(m_B^2*x)
diverges. Clearing the denominators makes these
tests of a rational identity on the surface.

For O3+A4 in one aux w class, there are two
aux-only labels and an ordinary origin, whose
three entries are nonzero. Thus both ordinary
far components must vanish. With the notation
above and arbitrary L_B, the ordinary B component
becomes theta-(m_B/(2*L_B))*(x-theta).
The A component can vanish only for x-theta<0,
the B component only for x-theta>0. With two
aux w pairs, the ordinary triangle uses one
pair and origin, and the other pair has opposite
equal aux-only normal components. Together with
nonzero origin this is incompatible with support
three and sum zero. For O3+A5 with an
origin there are three aux-only labels plus
the nonzero origin. Without origin, the ordinary
triangle is an entire w subgroup of three,
leaving an aux-only pair with opposite equal
normal components, again incompatible.
For O3+A6 all labels are auxiliary. The ordinary
triangle is within an aux w class of size
three or four; another w class is required
by centre of mass, and it needs at least
two labels. In 4+2 the three aux-only
components are nonzero and include the
opposite equal pair; their sum cannot vanish.
In 3+3 the outside trio is T. Its three
z positions are proportional, after common
scaling, to sigma_i/m_i^(3/2), and are
generically distinct and nonzero. They must
be the three supported z rows of the ordinary
triangle, since each outside row has a
nonzero defect. The barycentre condition of
the ordinary auxiliary w group is therefore
a nontrivial linear equation on its three
masses, all outside T and freely variable.
This excludes all single-O3 mixtures.

## Two ordinary triangles with auxiliaries

We use the exact ordinary support count and height
constraints from the preceding partner classifications.
Here are the needed replacements for statements that
previously used an auxiliary mass quadric.

For O3--A2--O3 both active columns were geometrically
impossible. If one is unsourced, the other ordinary
triangle touching its own aux would give a sourced
opposite-pair resonance on a different set (and is
not the same identity even on T). The unsourced T
triangle also cannot touch: doing so fixes its
opposite nonzero leading value, and thereby requires
both aux labels in two distinct far rows of its
shared column, whose aux source is zero and whose
aux labels have the same value there. Both triangles
then avoid the two aux and need at least five more
labels. For O3--A3--O3 with both triangles touching,
the earlier L-shaped moment proof gives the
nonidentical three-mass identity. If only one touches,
the previously derived source-free other triangle
is T; touching exactly two leaves a nonzero
aux-only normal outside T, and touching all three
leaves an unmatched origin source. Neither touching
exceeds six labels. For O3--A4--O3 with both columns
active, the mixed-ten analysis gives a geometric
contradiction, an irreducible cubic on all six
masses, or a nonrational cubic extension for the
squared origin mass. Those latter identities are
incompatible as explained above. If a column is
inactive, its far subclasses each need at least
two labels. With a single common value the
unsourced triangle cannot touch aux (that would
require two distinct far subclasses), and the
active triangle uses only the two aux in its
two far rows plus the origin, hence all labels
would exceed six. With two pairs the active
triangle must touch its own pair, producing the
incompatible three-mass identity.

For O3--A5--O3 with both columns active, the mixed-
eleven analysis applies using the same cubic versus
quadratic field argument. With a source-free side,
that triangle is T. In the inactive shared column
the aux far groups have sizes five or 2+3. In the
first case T cannot touch, already needing 3+5
labels. In the second, the active triangle uses
one w group. If it uses the group of size two
it gives the sourced opposite-pair condition.
If it uses two aux from the size-three group
and the origin, its origin is not in T (a shared
origin would fix T's entire exclusive z depth
higher than the aux leading depth, making T
avoid all five). This origin has nonzero normal,
impossible. If the active triangle is the whole
group of three, T touches both aux groups and
can take at most one from each (distinct
leading w rows). Thus there is an extra
aux-only label outside both triangles, whose
normal is nonzero outside T.

For O3--A6--O3 the disjoint case contradicts the
leading centres of mass as already proved,
and there is one shared label X and aux-only E.
If either triangle is source-free it is T, so
E would have nonzero normal outside T. With
both active, use the one-variable normalized
missing-cell equations of verify-interior-o3a6o3.py,
but now set n_i=sigma_i*x_i on T and zero outside,
with m_i=x_i^(-2) on T and the negative-signed x_i
equal to the sum of the other two. E is
necessarily in T. The replay
verify-interior-triangle-resonance.py checks
all 10 choices of two other support labels and
all three negative labels, at finite-field
parameter values avoiding the mass denominators.
The first cleared force polynomial attains the
universal degree three and its gcd with the
other five polynomials is one. The quotient rank
argument lifts to the generic triple surface.

For longer connected paths with two ordinary
triangles, consider O3--A_j--O3--A_k. The
first triangle cannot touch the terminal
aux (the inherited shallower opposite
leading value makes its far shared rows
stronger than gamma). If the inner group
has size two it cannot touch that pair
either (the opposite pair resonance, or
no active source with two coincident
leading rows). This gives a label excess.
For inner size at least three and terminal
size at most three, the second triangle
lies in the terminal origin coarse class
and avoids inner aux. If the inner shared
column is active on this triangle it
also avoids terminal aux, exceeding
six labels. Otherwise it must touch
terminal aux, so its opposite leading
value is shallower than that inherited
by the first triangle, which must touch
inner aux. Thus the triangles are disjoint
and use all six labels. All inner aux
belong to the first triangle, impossible
for size four, and for size three they
all have the same opposite leading value
and require a z origin row missing from
the all-aux triangle. A terminal size four
requires inner size two, already excluded.
A five-group alternating path has three
size-two aux groups and every label
auxiliary; the terminal origin source
requires an ordinary label of higher
shared depth than all available aux.
For two disconnected mixed paths, if
one pair has size two its triangle
avoids its own pair. With at least five
aux labels it meets at least two in
the other pair, forcing equality of
aux depth pairs (their depth in the
shared column must equal the source
depth). With four aux both triangles
avoid their own pairs and touch the
other; the earlier opposing depth
inequalities or stronger-pole proof
applies. For A3+A3, all six labels
are aux, and each triangle must touch
its own group (the other group alone
has one fixed depth in the shared
column and cannot supply both origin
and far rows). Each origin belongs to
the other group. If shared columns
are the same, the two origins give
opposite strict depth inequalities;
if opposite, an origin inherits an
aux leading depth strictly below the
ordinary triangle's already shared
leading value. Impossible.

Finally consider an isolated ordinary
triangle T and an active O3+A. If
T touches aux, use (a,b) for the
active ordinary depths (shared z),
and (c,d) for T. If c<a its w
coarse class inherits the common
aux leading depth b-3 gamma from
the touched label, causing each z
depth to be at least a, impossible.
If c>a, its common nonzero z leading
value at depth a implies d cannot
be below b-3 gamma (stronger aux)
and equality is not isolated. Thus
all T labels have the same leading
aux z and w values. The active
triangle has at least one aux
overlap if the aux group size is
at least four; if they intersect,
it inherits this same leading w
value, and cannot have a nonaux
origin (N_O nonzero outside T).
Its three far rows would need
two additional aux in the same
w class, hence at least five in
one class and no possible other
class. Then the origin source is
nonzero, contradiction. If the
triangles do not meet, the
ordinary active triangle also
has no origin (outside T) and
uses the three other aux labels.
The two w classes of size three
cannot balance in the exclusive
aux column because T's labels
all have the same nonzero z.
If T avoids aux, size at least
four exceeds six, and size two
is impossible (both triangles
avoid aux). In size three, the
active triangle touches two aux
and has an origin shared with
T, because T plus the aux already
account for all six. Its shallow
w value W then forces all of T
to have that same leading w;
for c<a this produces a stronger
aux pole outside the shared
origin class, for c>a their
common z leading value at depth
a is zero (the shared origin),
so all T labels have z depth
at least c>a and w depth
b-3 gamma. Their N entries, all
nonzero, are possible in principle,
but the two other T labels are
now at the same high z coarse
class as the shared origin, and
their ordinary z-depth c=a+delta
and w-depth d=b-delta must satisfy
d>b-3 gamma. The active mixed
origin has raw ordinary contribution
and receives no auxiliary; the
two other T labels have only
the ordinary T contributions.
Those two components fix the
global normal scale to the
source-free triangle's own
scale (same mass law on T and
same residue magnitudes there).
Hence the mixed O3+A3
contribution must vanish on
the whole support. In particular
its origin contribution
-u_AB is nonzero, contradiction.
This closes the isolated case
also in the higher-z-depth
subbranch without a height claim.

## Ordinary six-edge group with auxiliaries

If this is the only ordinary group, two aux neighbors
are impossible: a small end forces its origin
coarse class (or a 3+3 split using all six);
a remote size four cannot fit in a split outside
triangle or overlap the origin class. With both
ends small, a split needs all six labels and both
columns split; its literal triangles each serve
one origin side, requiring two far auxiliary
labels and the origin on each. A size-three aux
cannot fit; with both size two each triangle has
a sourced opposite pair, already excluded.
Without splitting the K4 avoids both aux groups
by height. A detached auxiliary group is
incompatible as before.

For a single neighboring aux group and split
ordinary triangles, counts two through five
have the previous geometric exclusion or
one literal component with its full aux
pair and origin and thus the sourced
three-mass resonance. In count six the
split uses two complete 3+3 aux classes
with zero z first moments and each
triangle's normal sum zero, because each
has ordinary residue sum zero and
its own aux sum zero. The supported
set T must belong to one triangle:
otherwise one of the two would have
just one nonzero normal entry. The
other triangle has log-normal zero.
For zero/one shared z row the usual
force moment contradiction applies.
For two shared rows use normalized
z=(1,t,-(a+bt)/c) and the unique-row
force polynomial of degree two in
interior-auxiliary-divisor-closure.md
for the zero-normal triangle. The
other unique-row force is affine in
the normal scale. Substitute it
formally in the cubic equations
(after clearing powers of the
affine coefficient). The replay
verifies gcd one modulo the
full-degree first quadratic at
three specializations (one per
choice of negative T sign). For
three shared rows, the z positions
are the cross product of the mass
triples; the cubic equation on the
zero-normal triangle fails on each
of the same three choices. This
also covers a potentially
vanishing affine coefficient in
the other force, as the formal
substitution gives a necessary
polynomial, not an implication
using its nonvanishing.

In the connected ordinary K4 case
with a single aux neighbor, size
two is geometrically impossible.
Size three is the sourced K4 with
support four inside the clique;
if its normal is nonzero then
all T distances are internal
and vanish. If the leading
normal is zero and T has an
external label, the active four
masses vary independently
on T. The existing unrestricted
zero-normal sourced K4 rank
witness excludes this generically.
If T is contained in K4 there is
no T-distance pole anyway.
Thus in every admissible
case of this support all T
distances vanish. Size four
must be a single aux w
leading class and has one
aux-only label E in one of
the three ordinary far z
rows. N_E is nonzero, so T
contains E and two of the
four ordinary labels. In
the rational conic system
of verify-interior-four-aux-k4.py
replace normal cell fractions
by sigma_i*x_i on T, and
the masses on T by x_i^(-2).
The replay checks quotient rank
at one modular specialization
for all 18 choices of T and
negative sign. This removes
the case. Size five or six
must have a 3+2 or 4+2 aux
w split; a common w leading
value would violate centre
of mass on all six labels.
The exterior aux pair has
opposite equal normal entries,
incompatible with total normal
sum zero and support exactly
three.

## K4 and ordinary triangle at the same mixed pole

The two literal groups cover all six labels with exactly
one intersection. A pure split O6 cannot coexist with
another ordinary group (each of its two triangles
would share at most one actual label with the other
triangle). A literal K4 cannot have two adjacent aux
groups here. It touches at least one (the adjacent
aux sets are disjoint and total four or more);
say its leading exclusive coordinate is fixed by
A_z, so it contains three far aux from A_z.
The A_w group with the other, shallower, depth is
disjoint from K4, hence has size two and consists
of both exterior labels. Its shared w origin
sources cannot be received by K4, because every
K4 label has the same shallower nonzero leading
w. Therefore its w sources vanish, forcing its
two w values to agree and z values to be opposite.
It must have the O3 neighbor on the z side
(otherwise the w exclusive z coefficients would
coincide too, impossible). If that O3 touches
the pair it gives the sourced opposite-pair
resonance, and otherwise shares too many
labels with K4. Thus K4 has at most one
neighboring aux group.

If O3 is isolated, it is T. The K4 shares
one T label and the other two T labels are
its exterior labels. For K4+A2, touching
would need three aux in K4, and without
touching w centre of mass fails on all six.
For K4+A3 the aux labels are all in K4,
and comparing the exterior normal entries
with the source-free T degree vector
forces the entire K4+A3 normal contribution
to be zero. Its active four masses are
free (T includes both exterior labels),
so the existing zero-normal sourced K4
certificate excludes it. For K4+A4, one
exterior label is auxiliary and one not.
The latter fixes the T scale and the
former has a nonzero auxiliary component
contradiction. With A5/A6 there is an
exterior pair with opposite equal aux
contributions, or an impossible common
w leading value. The pair cannot have
opposite equal values of the difference
of two normals both proportional to T,
whose third component is nonzero. (Their
opposite equal sum would force its
scale zero.)

If K4 is isolated, it must touch the aux
group of the mixed O3: for size two the
O3 avoids its own pair, for size three
at least one auxiliary lies outside O3
(the origin source requires an origin
label), and for larger size the count
suffices. The earlier mixed-thirteen/
fourteen depth argument now shows it
inherits all four aux labels in one
common leading z,w cell. For size 2/3
this is impossible. For 4/5 the
exclusive auxiliary w balance requires
all auxiliary values in that one class,
and all six ordinary labels then have
one common nonzero leading w, violating
centre of mass. In size six the four
same z,w aux labels cannot balance in
their exclusive w column even if
there is a separate pair.

If both ordinary groups connect to the
same aux group, the earlier geometric
size-specific O3--A--O6 exclusions
apply: sizes two/three/five/six are
the height or two-centre-of-mass
contradictions; size four reduces to
the three-mass sourced condition
of mixed thirteen, nonidentical on T.
If they connect to distinct aux groups
in disconnected paths, K4 needs at
least three in its group. With an
O3+A2 path, the ordinary triangle
avoids its own pair and intersects
the other aux in at least two
labels; this makes the two aux
depth pairs equal. With O3+A3 and
K4+A3 all six labels are aux and
each ordinary origin label belongs
to the other aux set; as for two
triangles this gives contradictory
depth inequalities (same shared
column) or the forbidden shallower
exclusive leading depth (opposite
columns).

The only remaining connected path
with distinct aux groups is K4--A--O3--A,
because K4 cannot have two neighbors.
The first aux has size at least three
and the second size at most three.
Share z on the K4 side: the first
aux has depths (a,b), the K4
(a,b+3 gamma), middle O3
(a+3 gamma,b), last aux
(a+3 gamma,b-3 gamma). The
last aux labels are disjoint
from K4 because they are
shallower in w than all four
K4 labels (which inherit
leading w at b). So there are
exactly two, and they are the
two external labels. The shared
third O3 label is in the K4.
The O3 has the terminal pair's
two far opposite z values plus
its origin, giving the
incompatible sourced resonance.
This covers all such poles.

## Consequence and scope

Over a generic pure-ordinary-triangle vertical mass
divisor, every allowed strongest pole has all T distances
vanishing: the pure literal triangle does, and for the
not-excluded sourced K4 size-nine case the same holds.
All other ordinary/auxiliary patterns are excluded above.
A chosen T distance vanishes at the original pure
triangle pole, is nonconstant because it is nonzero
at a physical point, and therefore must have a pole
on the same projective curve. At a pole of a distance
there is some strongest edge of positive pole order:
if neither the inverse distances nor the auxiliary
products had a pole, regularity of all distance
functions need not follow directly from that assertion,
but here the normalized force equations give it.
Indeed if all inverse distances are bounded and some
z,w coordinate is unbounded, the centre-of-mass gauge
makes the leading z or w form nonconstant. If both
coordinate scales grow or their product grows, the
pairs with maximal differencing have r poles and
drop out, so otherwise one needs a separate proof
that a pole of a distance is detected by the
selected maximum. For the particular distance
chosen on T we may instead use its inverse on the
normalized affine variety: as the distance tends
to infinity its inverse goes to zero. We flag the
properness/detection issue here rather than
assuming every pole of a distance has a positive
strongest pole order. The local and finite
exclusions above are complete conditional on
that detection at the required other point.
Mass divisors with no pure ordinary triangle
pole, and lower-dimensional mass exceptions,
are not addressed by this proof candidate.

## Eliminating the last positive-order partner

The nonzero-normal sourced K4+A3 with T inside the
clique can also be excluded. In the earlier sourced-K4
notation use the appropriate N_i from the three-mass
resonance, with the fourth entry zero. The far z ratios
are (1,t,r), where r=-(a+b*t)/c, and the scale is
L/D with L=2*(N_A+N_B*t+N_C*r) and
D=3*(a+b*t^2+c*r^2). L is not identically zero (the
far N-vector cannot be proportional to the positive
far-mass vector), and L and D are relatively prime
for generic positive masses because a real root of
the real affine L has D>0. The usual cubic Sylvester
resultants R_i in p have degree at most 69 and carry
the universal H^9 factor with H=D*(t-r), as in the
auxiliary-divisor certificate. No admissible t annuls L.

There is an additional universal boundary factor.
At L=0 the normalized coordinate values on T
satisfy both the T normal moment and the triad's
mass resonance. They are the source-free triangle's
affine ratios, so the residues equal to -N_i on
its opposite edges and zero on edges off T
have all exclusive w force cubics zero. Their row
sums are the degree sums N_i there and the
origin z-force equation cleared of the L scale is
satisfied. This gives a common p-value and hence
L divides each resultant. If the origin label
does not lie in T, N_0=0. In that case substitution
p=L*x makes its three incident residue numerators
divisible by L. Thus the origin w force is divisible
by L^3, while each of the other w force rows is
divisible by L (at L=0 the supported triad has
the same three source-free residues regardless
of x). The degree-three resultant acquires
L^9 from the variable substitution, and contains
L^12 by the polynomial factors. Hence the true
resultant has factor L^3. These are factors
in the universal mass function field, coprime
to H at generic masses.

The updated exact replay verifies all twelve sign
and support choices over F_1009 with the accepted
resonance parameterization. After dividing by H^9
and, respectively, L or L^3, the first polynomial
has the applicable full degree 41 or 39 and the
gcd of the three reduced resultants is one.
Quotient rank and the proved degree bounds give
generic coprimeness over the mass field. Thus the
positive-maximum-order conclusion is now stronger:
every pole with a positive strongest order on
this putative divisor is the original literal
ordinary triangle on T, with no auxiliary or
other ordinary term of that maximum order. This
does not yet imply that the pole of a distance
r_ij, as opposed to its zero, occurs at positive
maximum order. The maximum-zero issue above
remains relevant to that attempted shortcut.

## New global bridge through exterior collisions

It is unnecessary to classify every pole of
distance infinity. Instead, it suffices to rule out
zeros of all exterior distances at the pure T
poles just classified. Here exterior means at
least one endpoint outside T. A nonconstant
exterior distance must have a zero on the complete
curve; that necessarily gives positive maximum
order and hence occurs at a pure T pole, at
strictly smaller order than the three T zeros.
If no exterior distance has such a secondary
zero, all exterior distances are constant.
The distances to any two exterior anchors
(including their nonzero mutual distance) then
fix the remaining positions up to finitely many
choices in the rotation slice. That is the
required contradiction to a physical curve.

### Both-coordinate-separated local contraction

One secondary regime can be excluded by the
composite-valuation argument of Liu--Liu,
sections 3.1--3.3,
https://arxiv.org/html/2612.21783v1#S3.SS1 .
At a pure T pole take its common internal
ordinary coordinate depths (a,b) and let
(z_C,w_C) be the mass-weighted centre of T.
Assume for each exterior label j that
v_0(z_j-z_C)<a and v_0(w_j-w_C)<b.
Then the three exterior differences to T in
each coordinate share the same leading term as
the corresponding difference to C. Signed
exterior distances share it up to signs:
after choosing a square root r_Cj in a finite
cover, each r_ij/r_Cj for i in T tends to
+1 or -1. Thus, at leading primary order,
the cross potential weight between C and j
is kappa_j*m_j/r_Cj with
kappa_j=sum_(i in T) eps_ij*m_i.
These signed subset sums are nonzero and
units for the generic three-mass resonance:
none is identically zero in the two free
inverse-square-root mass parameters.
When the equations at the three T labels
are added, their interior force terms cancel
exactly. The combined auxiliary term is
the mass of T times its centroid coordinate
(so the contracted auxiliary weight is
-M_T*z_C*w_C). The outside equations and
the aggregated T equation have the same
signed coefficients on their cross edges.
The errors on each cross term in either
column have strictly higher primary
valuation than its contracted term.
The conclusion concerns these leading
balances only: the contracted object is
not asserted to be a new exact physical
central configuration.

Use now the composite valuation with the
three outside masses independent and
positive basis valuations and the T mass
field assigned valuation zero. Suppose
that the maximum order gamma_e of the
contracted weights has positive first
coordinate, as would hold at any exterior
distance zero. Apply the subclass force
sums to the contracted equations. The
strictly higher primary errors do not
contribute after multiplying by the
normalizing factor and the subclass
depth factor (for edges crossing a
subclass the depth is at most that
subclass depth). Thus the usual depth
graph circulation holds for the selected
contracted weights. Its degree sums
are those of Liu--Liu Lemma 2 with
one distinguished unit C and three
independent mass entries: every kappa_j
is a unit, and the ordinary formulas
a+b=2*gamma_e+2*d_i+2*d_j are unchanged.

At every simple cycle the primary depths
force equal sign counts of ordinary edges
and equal sign counts of auxiliary edges.
In the mass entry of a free label, a
selected auxiliary edge contributes odd
parity whereas ordinary incident edges
contribute even parity. Therefore none
of the three free auxiliaries can lie
on a simple cycle. The one unit auxiliary
cannot lie alone in a cycle because of
the equal sign counts. Finally an ordinary-
only cycle is impossible by Liu--Liu's
least free label argument: two consecutive
opposite occurrences of its incident
ordinary edges in the cycle, after
truncating the lexicographic coordinates
through this mass, have equal projected
z and w depths. The connecting third
side, whose two labelling masses have
zero projected valuations, would have
strictly larger projected ordinary
weight. (There must be a free label, as
we have only one unit.) Thus there are no
cycles, contrary to the nonzero circulation.
This establishes no positive exterior
maximum in the both-coordinate-separated
regime, and in particular no exterior
distance zero there. It does not apply
when even one exterior label resolves
the T cluster in a coordinate at the
secondary pole.

### A one-column contact filter

As a separate necessary check, suppose one outside
label resolves the T shape in z and is coarser in
w, with its three T-edge terms supplying alone both
the leading singular part of its fixed log-mass
gradient and its dominant w-force. In coordinates
z_T=(0,1,x_2/(x_1+x_2)), if its z limit is distinct
from these three sites, the two cancellations are

    V(zeta)=sum_i eps_i*m_i/sqrt(zeta-z_i)=0,
    V'(zeta)=0.

The w differences share one leading value, so the
cube-root force signs are the same signs as in
the inverse-distance potential, giving the
derivative condition. This is only a filter under
the stated dominance assumptions, not an
exhaustion of the partial-contact cases.
Set B_i=m_i^2*(zeta-z_j)*(zeta-z_k), where j,k
are the other two indices. The quartic
P=sum B_i^2-2*sum_(i<j) B_i*B_j must have a
repeated root: clearing the square roots, their
three signed terms give precisely its four
signed-sum factors up to common denominators,
one factor zero there and its derivative zero.
At the positive resonance specialization
x=(1,2,3) an integer normalization of P is

    1432417*t^4 - 5003180*t^3 + 6436516*t^2
                  - 3611520*t + 746496.

Its rational gcd with its derivative is one,
so a repeated root is not a generic identity on
the triangle mass surface. This rules out the
single-label, single-column contact regime with
the stated dominance, but not coupled external
labels or a contact at a T site itself.

The remaining proof obligation for this branch is to
handle partial contacts and coupled weak exterior
zeros at the same pure triangle pole, or supply a
different global bridge. Neither this note nor the
auxiliary closure proves full six-body finiteness.

### Zero-normal sourced K4 on the active resonance

If all three resonance labels lie among the four sourced K4
vertices, active masses are not algebraically independent and
the generic free-mass witness is not sufficient. In the same
quadratic centroid quotient and cubic force resultants as in
the auxiliary audit, specialize the signed inverse square
roots to (2,3,-5) in the resonance triple and the fourth mass
to 7, modulo 1009. The centroid quadratic has full degree and
its joint gcd with the three force resultants is constant in
all 12 choices of triple and opposite-sign label. Consequently
the ideal is generically the unit ideal in the quadratic
quotient on each labeled resonance; the witness is replayed in
`verify-interior-zero-normal.py`. If a resonance label lies
outside the active four, their masses are generically free and
the earlier free witness still applies.

### Two exterior vertices resolving the same column

No external vertex can have both coordinate differences to the
triangle centroid at or deeper than the corresponding triangle
depths: every one of its triangle edges would then be at least
as singular as an edge of the strongest pure triangle. Thus
contacts resolve at most one column per exterior label.

Consider two exterior labels p and q at the common triangle z
depth and at a common shallower w depth, with limiting z sites
s,t distinct from each other and from the three T sites, and
limiting w differences u,v from the T centre distinct and
nonzero. Assume that their mutual edge and their six edges to
T alone supply the leading terms of their two fixed A
equations and the two w-force equations (the force right sides
are lower order as well). Put R^2=(s-t)(u-v), using the signed
square root inherited from their mutual edge, and set
F_p(s)=sum_{i in T} eps_{pi} m_i/sqrt(s-z_i) and similarly for
F_q. The square roots of u and v and the signs can be chosen
consistently in these expressions. The normal equations are
F_p/sqrt(u)=-m_q/R and F_q/sqrt(v)=-m_p/R. Their z derivatives
at fixed w sites are exactly the leading w forces up to a
common nonzero factor; consequently

    F_p'/F_p=-1/(2(s-t)),    F_q'/F_q=-1/(2(t-s)).

Both F values are nonzero. In particular t=s+F_p/(2 F_p').
The two ratio equations have only finitely many allowed site
pairs for fixed T masses, on any of the finite square-root
covers. Otherwise s is nonconstant (a fixed s fixes t), so
some point over any T site z_i lies on the compactified curve.
Write delta=s-z_i there. The coefficient of delta^(-1/2) in
F_p is nonzero, and the other summands are regular. Therefore
F_p/(2 F_p')=-delta+O(delta^(3/2)), and t-z_i vanishes to
strictly higher order than delta. It cannot vanish identically,
which would give a forbidden T-site contact. The second ratio
then has pole order ord(t-z_i) on the left, because the
corresponding coefficient of F_q is nonzero and no other
summand is singular, but pole order ord(delta) on the right.
This contradicts the second ratio equation on the curve.

Finally, squaring the two normal equations and substituting
R^2=(s-t)(u-v) requires
1=(s-t)(F_p(s)^2/m_q^2-F_q(t)^2/m_p^2). This is not an identity
in the two free masses for any of those finitely many site
pairs. It rules out the stated coupled, same-column pair at
generic masses. The argument does not cover site coincidences
or a third exterior label or auxiliary term at dominant order.

### Three-label contact: dimension bottleneck

In the analogous all-three same-column model with six distinct z
sites and no subleading or auxiliary term in the chosen balances,
consider the open branch F_i nonzero and all three exterior edges
present. Put d_ij=1/(s_i-s_j). Define L_ij, L_ik by the two linear
equations L_ij+L_ik=-1 and d_ij L_ij+d_ik L_ik=2 F_i'/F_i at each
outer site i. They are uniquely defined there and are the two
signed outer potential terms divided by F_i/sqrt(u_i). Symmetry
of the weighted edge requires nonzero eta_i with
eta_i L_ij=eta_j L_ji. The first necessary site equation is the
cycle identity L_12 L_23 L_31=L_21 L_32 L_13. Where it holds, take
h_i=eta_i^2 for any consistently scaled eta, and A_i^*=F_i^2/h_i.
Squaring edge terms and eliminating u gives

    Y_j-Y_i=1/((s_i-s_j) h_i L_ij^2 A_i^* A_j^*),
    Y_i=1/(m_i^2 A_i^*).

In particular the three oriented right sides sum to zero. This
is a second necessary site equation, before imposing the two
independent affine conditions on Y. If the two site equations
have common locus of dimension at most one on the relevant
square-root cover after discarding all excluded sites and zeros,
the mass projection has dimension at most two: at each site
triple the displayed differences leave one free Y parameter.
This would exclude this fully coupled open contact case at
generic free exterior masses. I have not proved this dimension
bound: a shared surface component of the cycle and compatibility
equations has not been excluded. This is a separate requirement
from treatment of the F_i=0, missing-edge, auxiliary-dominant,
and coincident-site strata.

### Saturated dimension bound for the fully coupled open model

For the two site equations of the preceding section, put
k_i=2F_i'/F_i and H_i(x)=1+k_i(s_i-x). Then
L_ij=(s_i-s_j) H_i(s_k)/(s_j-s_k). Consequently the cycle
equation is

    H_1(s_3) H_2(s_1) H_3(s_2)
      = H_1(s_2) H_2(s_3) H_3(s_1).                 (E)

In the orientation (12,23,31) the squared-distance compatibility
equation is B12+B23+B31=0, where, with eta_1=1,
eta_2=L12/L21 and eta_3=L13/L31, we have

    B_ij=eta_j^2 / ((s_i-s_j) L_ij^2 F_i^2 F_j^2). (B)

Choose each F sheet on its compact square-root curve; the site
space is the product of three such curves. All limits below are
on the normalization of a branch at a generic point of the
specified boundary. At a triangle site a, if delta=s_i-a, then
F_i has order -ord(delta)/2 and
k_i=-1/delta+O(delta^(-1/2)).
At infinity, F_i=s_i^(-1/2)(K_i+O(1/s_i)) with K_i a nonzero
signed mass sum, generically on the resonance. For some finite
mu_i we therefore have H_i(x)=(x-mu_i)/s_i+O(s_i^(-2)) at
bounded x. Generic signed mass sums are nonzero as established
in the separated regime.

A surface component with s_1 constant would contain an entire
product of sheets 2 and 3. Send their positions to any ordered
pair of distinct T sites b,c. From (E) the limiting condition is
2 k_1= -1/(s_1-b)-1/(s_1-c). The three pair choices contradict
one another; s_1 is offsite and k_1 finite on the model.
Thus s_1 varies on a hypothetical surface component. Its
projective closure must have a curve over s_1=a for a fixed T
site a. Indeed the latter fibre is nonempty by properness and
has dimension at least one by the principal ideal theorem.
At least one of s_2,s_3 varies along any such curve, since
all maps from the sheet curves to their site lines are finite.
Interchange 2 and 3 if needed so that s_3 varies.

First suppose s_2 stays at infinity on the boundary. Taking
leading coefficients in (E) gives, with b=s_3 and mu=mu_2,

    -(b-a)(a-mu) k_3 = (b-mu) (1+k_3(b-a)).

This would express k_3 as a rational function with poles only at
a and 2*mu-a, impossible because k_3 has a pole at all three T
sites. The expansion at infinity can be used even when a=mu:
the left leading term then vanishes and the limiting equality
still holds.

If s_2 stays at a finite b distinct from a with a pole of k_2
(a different T site or a zero of F_2), (E) gives
2 k_3=-1/(s_3-a)-1/(s_3-b). This again allows at most two of
the three poles. A finite site outside T where F_2 is nonzero
has no pole of k_2 and is dealt with below.

Suppose next s_2 approaches a. Write delta_i=s_i-a for i=1,2.
Since s_3 is generic on the boundary curve, H_3(a) is a unit:
an identity H_3(a)=0 would contradict the poles of k_3 at
the other T sites. Also F_3 is a unit. Rewrite (E) as
H_2(s_1)/H_1(s_2)=(H_2(s_3)/H_1(s_3)) (H_3(s_1)/H_3(s_2)).
If delta_1 and delta_2 have unequal orders, take for example
delta_1 deeper. Then H_1(s_2) is asymptotic to delta_2/delta_1,
H_2(s_3)/H_1(s_3) to delta_1/delta_2, and H_2(s_1) would
have to be a unit, but it tends to zero. For equal orders, the
same equation shows delta_1/delta_2 tends to 1. Hence
e=s_1-s_2 is strictly deeper than either delta_i. Writing d
for ord(delta_i) and f for ord(e), L12,L21 have order f-d,
L13,L23 are units, L31,L32 have order -f, and eta_3 has
order f. In (B), B12 has order 4*d-3*f and the other two
have order 2*f+d, so B12 cannot cancel.

It remains that s_2 is finite, away from T, with F_2 nonzero.
If s_2 and s_3 tend to the same site b, put e=s_2-s_3.
L12,L13 have order -ord(delta_1)-ord(e), L21,L31
tend to -1, and L23 vanishes with at least ord(e). Thus
B12 and B31 have order ord(delta_1), whereas B23 has order
at most -2*ord(delta_1)-5*ord(e), again impossible.

Finally take the three boundary sites a,b,c distinct, with
F_2,F_3 nonzero, c variable. H_3(a) is a unit generically.
H_2(a) must also be a unit: otherwise (E) at the boundary
forces H_2(c)=0, implying c constant because the same affine
function would have two distinct roots, or, if b varies,
contradicting that H_2(a)=0 is a nonidentity on its sheet.
If H_2(c) or H_3(b) vanishes, then both vanish by (E);
the two-site ratio argument above gives finitely many
(b,c), contradicting c variable. All four expressions are
therefore units; the two L entries of row 1 have order
-ord(delta_1) and all four other L entries are units.
B23 has order -2*ord(delta_1), while B12 and B31 have
order ord(delta_1). This last noncancellation excludes the
boundary curve and completes the saturated dimension bound.

This excludes the fully coupled equal-depth open model at
generic exterior masses. It does not treat missing edges,
vanishing F_i, auxiliary terms, or coincident leading sites
in the original secondary balance, as distinct from the
compactification boundary of the open model considered here.

### Exact zero values in the same full edge model

The case F_i=0 at an allowed site does not require a separate
force balance. Use Q_ij=F_i L_ij, defined everywhere off
coincident sites by replacing H_i(x) with
G_i(x)=F_i+2F_i'(s_i-x) in the expression for L_ij. All Q
entries are nonzero because all mutual edges are present.
The cycle equation is (E) with G, and the squared-distance
equations can be rederived with eta_i=m_i/sqrt(u_i):
taking the eta ratios from Q and fixing their common scale,
the two independent prescribed differences of the three
numbers eta_i^2/m_i^2 leave one free affine parameter. In
detail, with projective eta fixed and u_i proportional to
m_i^2/eta_i^2, the edge-square identity after eliminating
the common proportionality is
eta_j^2/m_j^2 - eta_i^2/m_i^2
   = eta_j^2/((s_i-s_j) Q_ij^2).
Here all denominators are nonzero.

For generic triangle masses a zero of F_i offsite is simple
by the one-column quartic squarefreeness test. If F_1=0
fixes s_1 on its sheet, a site surface would fill the product
of the other two sheet curves. Sending s_2 and s_3 to
distinct T sites b and c in the cycle, and normalizing their
G rows by their derivatives, would force
(b-s_1) G_1(c) + (c-s_1) G_1(b)=0.
Since G_1(x)=2F_1'(s_1-x), the left side is
-4F_1'(b-s_1)(c-s_1), nonzero. Therefore the site dimension
is at most one also on the exact-F-zero locus. The affine
difference equations again make the mass projection at
most two-dimensional. This removes the exact-F-zero
exception only for the same full-edge, distinct-site model.

### Homogeneous one-column contact: deeper exterior edges

Suppose all three exterior labels have primary depths
v_0(z_j-z_C)>=a and v_0(w_j-w_C)=c<b, with the same c.
No distinctness among their scaled sites is assumed.
The centre-of-mass conditions imply v_0(z_i)>=a and
v_0(w_i)>=c at every label (apply the identities for a
coordinate as the mass-weighted sum of its differences).
If a+c>0 this contradicts the fixed nonzero physical I
because every term m_i z_i w_i has positive valuation.
In particular the earlier open, equal-depth model with
positive shallow order does not need its explicit site
elimination in this strictly homogeneous physical regime.

More generally, assume that the maximum positive order
s of an exterior ordinary edge satisfies
s>(a+c)/2 and s>-(a+c).
Then no such configuration exists. In particular, when
a+c=0 there can be no exterior zero at all under the
specified homogeneous depths. Here exterior edges mean
all ordinary edges with at least one endpoint outside T,
excluding only the three internal T edges.

First exclude any primarily maximal exterior edge of z depth a.
Such an edge joins two exterior labels and has w depth
beta=2*s-a>c. At that depth its entire w coarse class is
exterior because each exterior w difference to T has
depth c. The primary w subclass balances and depth sum thus
hold, from the exterior z-force equations only. A single
maximal edge at beta in its coarse class is impossible.
There are at most three exterior labels. If all three edges
are maximal at beta then all three exterior z differences
have depth a. If there are exactly two maximal edges at beta,
write them jh,jk. The w subclass equations at that depth force
h,k into the same finer w subclass: otherwise the subclass
containing h sees exactly one maximal edge crossing. Thus
v_0(w_h-w_k)>beta. If v_0(z_h-z_k)>a or even equals a with
that w strict inequality, the hk edge has order strictly
greater than s. At the same time the ultrametric inequality
gives v_0(z_h-z_k)>=a, since the jh,jk z depths are a. This is
already a contradiction. Hence only the three-edge possibility
requires a further check.

In the three-edge possibility, a maximal exterior-to-T edge
at an outer label would have z depth 2*s-c>a. The w-force of
that outer label would then have a single strongest term:
the selected edge to T contributes U/(z_j-z_i), all other T
edges have z depth a, and every exterior-to-exterior z
difference has depth a. The right side is lower order since
s+a+c>0. Thus no maximal T edge exists at any outside label.
The fixed A equations at all three outside labels, scaled by
their masses, have no leading auxiliary contribution by
s+a+c>0. They make the two incident exterior weights sum to
zero at every vertex. The unoriented incidence matrix of the
triangle is invertible in characteristic zero, a contradiction.
This proves that no primary maximal exterior edge has z
depth a. In particular we do not take a z subclass balance
at depth a through a T label: summing just its exterior
equations would not cancel internal T-to-exterior terms.

Refine the primary pole valuation by the three independent
mass coordinates outside T, leaving the three T masses at
zero secondary valuation. Select exterior edges attaining
the maximum composite weight. Use the depth subclasses of
Liu--Liu Lemma 2 after omitting the three internal T edges.
Every subclass containing no T label satisfies the
normalized balance from the full equations at those exterior
labels. The right sides have positive primary valuation after
normalization at any selected z or w depth, since the
products m_j w_j times the z depth factor (or m_j z_j times
the w depth factor) have order at least a+c and s+a+c>0.
All ordinary nonselected exterior crossing terms vanish by
the same subclass valuation inequality as in that lemma.

It suffices to recover the missing subclass balance in each
selected-depth coarse class. If there is only one subclass
with T endpoints, infer its balance by summing the others:
the selected edge terms are antisymmetric within the coarse
class. In the z column every selected primary depth is
greater than a, so every coarse class has at most one T
label. In the w column at primary depth c the three T
labels lie in a single refined subclass since b>c. At primary
depth greater than c a coarse class that contains an exterior
label contains no T label, because every exterior w
difference to T has depth c. The same arguments apply when
partitions are refined by the secondary coordinates.
This supplies all subclass balances,
so the selected exterior depth graph has a nonzero ordinary
circulation.

At primary order greater than (a+c)/2 an exterior label
can have only one selected neighbour in T: its z coordinate
must resolve that particular T site more deeply than a.
Every simple cycle has a free label since all selected
edges are exterior. Apply the least free label proof of
Liu--Liu Lemma 4 to an ordinary simple cycle. Its two
opposite occurrences of the least free label have equal
projected depths in both columns. Their third side is
necessarily exterior (the two other endpoints cannot both
be in T by the one-neighbour fact). The projected
ultrametric bound gives that edge weight strictly greater
than the maximum selected exterior weight, contradiction.

The case a+c<0 with s<=-(a+c) is not addressed: the force
right sides can then remain in the normalized subclass
equations. Mixed depths between exterior labels, or mixed
contact columns, also remain.

### Negative homogeneous contact: the strict lower-order regime

Keep the common-depth hypotheses above, let t=-(a+c)>0,
and suppose the maximum exterior ordinary order satisfies
0<s<t. The maximum order of any exterior auxiliary is
at most s: this follows from the constant exterior A_i
identity even when several ordinary terms cancel. Denote
the leading coordinates at depths a,c by Z_i,W_i, and the
common triangle w site by W. The constant exterior A_i
give Z_j W_j=0 for every exterior j, since s<t.
The constant nonzero physical I gives
W*sum_(i in T) m_i Z_i=0, by the same scaling.
All these statements are prior to composite refinement.

If W=0 all exterior W_j are nonzero (their differences to
the T w site have depth c), so their Z_j are zero. If W is
nonzero, the T z centroid is zero, and none of its three
z sites is zero generically. Indeed, in coordinates
(0,1,x_2/(x_1+x_2)) their positive weighted centroid is
strictly between the outer sites, and equality to the
intermediate site would require x_1^3=x_2^3. Also at least
one exterior W_j is nonzero by the w centre equation.
Consequently at most two exterior Z_j are nonzero, and
any two such sites are distinct: equality to the same
nonzero Z would violate the z centre equation since the
T centroid is zero and the mass sum is nonzero.

No primarily maximal ordinary exterior edge has z depth a.
As before, such edges would lie wholly among exterior
labels, at w depth beta=2*s-a>c. The primary w subclass
balances at beta on its exterior coarse class follow
directly from the z-force equations: their normalized
right sides vanish because s+beta+a=3*s>0.
One selected edge cannot balance and two force the third
edge to exceed s (as in the repaired argument above).
If there are three, all exterior w sites at depth c are
the same and all their z differences have depth a.
If W=0 this already contradicts the fact all exterior
Z_j=0. If W is nonzero their common w site is nonzero
by centre of mass, also forcing all their Z_j=0.
Thus the three-edge case is impossible independently of
the auxiliary terms in the fixed gradients.

No primarily maximal exterior auxiliary has z depth a
either. If W=0 every exterior z depth from zero is greater
than a. Otherwise such an auxiliary would live at an
exterior j with Z_j nonzero and w depth from zero -s-a.
By A_j constancy, some maximal exterior ordinary edge
must be incident to j. Its z depth is greater than a
by the preceding paragraph, so its other endpoint must
be the unique T site at Z_j: all other exterior nonzero
Z sites are distinct. All other z differences from j
have depth a. Thus this one edge dominates the w-force
at j strictly, including the right side m_j w_j with
order -s-a. This is impossible.

Now select the maximum exterior ordinary or auxiliary
weights in the composite valuation as before. The primary
maximum is s. Use the full equations with origin vertex
at all exterior labels and recover missing subclass
balances by antisymmetry wherever the containing depth
coarse class has only one subclass meeting T or the
origin, or where all missing labels belong to the same
subclass. The crossing-edge proof of Liu--Liu Lemma 2
is valid for every exterior-only subclass: in its actual
equation all origin and T crossing terms are retained,
and the omitted T-to-T and T-to-origin edges do not
meet it. Every selected z depth is greater than a, so a
coarse class contains at most one T label. In the w column
at primary depth c all T labels have the same refined
subclass; at deeper selected w depths any exterior
coarse class is disjoint from T.

If W is nonzero, origin and any T label cannot share a
selected z coarse class, because all T z sites are
nonzero at depth a. All z balances are then complete.
The w column can have two separate missing subclasses
only at the single full depth of the origin-to-T
difference (primary depth c; all the T differences to
origin have that same full value). If W=0, the w column
is complete since at c its T subclasses also contain
the origin, and any exceptional z depth must be the
single full depth from the origin to the at most one T
label whose z site at a is zero. The sum of all selected
weights is zero from the complete column. Hence the
depth sum at the single exceptional depth of the other
column is also zero; its individual subclass balances
are not needed for the depth-graph cycle argument.

Every cycle now has alternating ordinary and auxiliary
counts separately balanced, from their primary depth
sums 2*s and -s. In the remaining mass coordinates an
auxiliary at any exterior label contributes odd parity
whereas ordinary contributions are even. Thus no
simple cycle uses an auxiliary. For an ordinary cycle,
each exterior label can have at most one selected T
neighbour (all selected z depths are greater than a).
The least free label argument gives a stronger third
side that is still an exterior edge, a contradiction.
This excludes 0<s<t. Combined with the preceding
homogeneous argument it leaves only s=t when a+c<0,
where the leading exterior coordinate products need
not vanish individually.

### The critical homogeneous negative order

Let t=-(a+c)>0 and s=t. As before no exterior auxiliary
has order above s; an auxiliary of primary order s has
coordinate depths exactly a,c. We first exclude a maximal
ordinary exterior edge of z depth a. Its w depth is
beta=2*s-a>c. On its w coarse class of exterior labels
the normalized force right sides vanish because
s+beta+a=3*s. The repaired argument above again shows
that one or two selected edges at beta are impossible.
If there are three, the exterior z differences all have
depth a; their w differences all have depth beta. A
selected edge from outside to T would have z depth
2*s-c>a and would be the unique dominant w-force term
at that exterior label, since the force right side has
order at least c and s+2*s-c+c=3*s>0. So no such edge
exists.

Write the scaled three exterior positions as Z_i in z,
with common coarse w site Y, and scaled w positions y_i
in their finer depth beta. In cyclic orientation the
three w-site force equations give
U_ij=K (y_i-y_j) for a common nonzero K, where U denotes
the primary coefficient of each edge. Thus the normal
equations at an exterior label k give
-K(y_i-y_j)=-m_k Y Z_k/2. In particular Y and all
X_k=m_k Z_k are nonzero, and X_1+X_2+X_3=0. The
squared metric identity implies the three cyclic values

    (X_i/m_i-X_j/m_j) X_k^3 m_k^2

are equal: use r_ij=m_i m_j/U_ij and
y_i-y_j=Y X_k/(2K), and multiply by the common product
of the three squared masses. There is no generic
nonzero projective triple X on the sum-zero line
satisfying these two quartics. Indeed at m=(1,1,1),
take X_1=1, X_2=u, X_3=-1-u. The two differences are

    f=u^4+2*u^3-4*u-2, g=2*u^4+4*u^3-2*u-1.

The difference g-2f=6*u+3 vanishes only at -1/2, where
f=-3/16. The infinity case has f leading coefficient 1.
Thus the homogeneous resultant is not identically zero
in the free exterior masses, proving the claim.

Every selected ordinary exterior edge now has z depth
greater than a. At such a depth the z-force subclass
equations have negligible right sides
(s+depth+c>0); there is at most one missing triangle
label per coarse class, so its subclass balance is
inferred as above. This argument also holds after
refining by the free mass coordinates. The ordinary
depth sums are complete. In particular at each primary
leading z site, a group with just one exterior label
cannot contain a selected ordinary edge (at most one
T anchor per site). By the fixed A equation it cannot
support a selected auxiliary either.

If no auxiliary is primarily selected, the leading
products Z_j W_j are zero as in the strict regime.
Use the exact exterior force equations including origin
and the subclass argument of that regime: if the common
T w site W is nonzero all T z sites are nonzero, so the
z column is complete; if W=0 the w column is complete.
The at-most-one exceptional depth in the other column
is recovered by the total. The ordinary third-side
argument then excludes this case.

Otherwise a nonzero leading z site Z contains at least
two exterior labels, since some exterior auxiliary
is maximal there. No other site can contain more than
one exterior, so all primary maximal ordinary and
auxiliary terms lie at this z site. Consider first that
all three exterior labels lie there.

If there is a T anchor at Z, the scaled inertia and the
w centre identity give M_T W(Z_C-Z)=0, where Z_C is the
triangle z centroid. Since that centroid does not coincide
with a triangle site generically, W=0. If there is no
anchor, the ordinary z-depth sums give zero total ordinary
weight; summing the three fixed A equations then makes
the total auxiliary coefficient zero. It equals
-Z*sum_(j outside T) m_j W_j. As Z is nonzero, the
w centre equation again gives W=0.

In this three-exterior case W=0, all exterior w sites
are nonzero, so all missing labels in a w coarse class
at primary depth c (origin and T) share one refined
subclass; at greater depth any coarse class meeting
exterior labels misses those missing labels. The w depths
therefore all balance, with auxiliaries included.
In z, all selected ordinary depths balance as above.
All exterior auxiliaries share one full z depth, because
the exterior z differences have primary depth greater
than a while their z distances to origin have depth a.
The sum in this remaining z depth follows by subtracting
ordinary z sums from the total w sum. This gives the full
depth circulation. The primary mass-count/parity argument
removes auxiliaries from cycles, and the least free label
third side is exterior, contradiction.

It remains that exactly two exterior labels p,q share Z.
The third label cannot contribute a maximal exterior term.
There must be a T anchor O at Z, or the sole possible
ordinary edge cannot balance in z. At each selected z
depth in the three-vertex group, one edge cannot balance;
two edges force their other endpoints to have deeper
z difference and at least as deep w difference, making
the third edge strictly stronger. Thus all three ordinary
edges are selected, at one z depth and with common w
depth c. Write P,Q,D for the respective masses of
p,q,O; p,q,h for their scaled w sites (p and q here denote
numbers); x,y,z for the weights Op,Oq,pq. The ordinary z
sum gives x+y+z=0, and the outer A equations give
y=P Z p/2 and x=Q Z q/2. Hence p,q are nonzero as well
as distinct from one another and h. The two equations
in the w-coordinate differences, divided by Z/2, are

    Q q/(p-h)-(P p+Q q)/(p-q)=2P,
    P p/(q-h)+(P p+Q q)/(p-q)=2Q.

Scale q to 1, and put u=p/q and k=h/q. Set
A=3*P*u+Q-2*P and B=(2*Q-P)*u-3*Q. These equations
give k=u-Q*(u-1)/A=1-P*u*(u-1)/B; A and B are
nonzero by the original equations. Hence
A*B-Q*B+P*u*A=0. This is not the zero polynomial
over the independent P,Q: at P=Q=1 it is
6*(u-1)^2. There are finitely many admissible ratios
u,k over the exterior mass field. At p the other
force equation, using the squared distance metric
to eliminate z differences, requires

    x^3*(p-h)/D^2 + z^3*(p-q)/Q^2=0.

Its two terms before division by D^2 are nonzero.
The common scales of weights and sites cancel, so it
fixes D^2 over the field algebraic in the exterior
masses. The triangle anchor mass is not algebraic over
those independent exterior masses, contradiction.

This completes the author argument that no exterior
distance has a zero at a pure triangle pole under the
homogeneous same-column depth hypotheses. A physical
curve may still have nonhomogeneous depths or mixed
contact columns at such poles; neither the full
triangle mass divisor nor the full Smale problem is
settled by this result.

## Mixed contact columns: the 2+1 unequal-depth case

Assume all exterior labels resolve one of the two T coordinate
columns, with two exterior labels p,q resolving z, and the
third h resolving w. Thus the z centroid differences of
p,q have primary depth at least a and their w differences have
depths c_p,c_q<b. The z difference of h from the centroid
has depth d<a and its w difference has depth at least b.
Take an exterior positive maximum ordinary order s. Every
auxiliary at an exterior label has order at most s by its
fixed A equation.

Any p-h or q-h edge is strictly weaker than an edge from
either endpoint to T: its depth pair is respectively
(d,c_p) or (d,c_q), whereas all p-T edges have z depth
at least a and all h-T edges have w depth at least b.
Consequently mixed edges do not attain s. Moreover at the
singleton h, their coordinate depths in either column are
no greater than the corresponding depths of any h-T edge,
so no mixed force can enter at the leading scale of a
selected h-T edge. In the coarse z column the whole
remaining five-label set is deeper than d relative to h.
Centre of mass gives the leading ratio
z_h/(z_h-z_C)=(M-m_h)/M. If h has an auxiliary of order s,
its fixed A equation forces a nonzero leading sum of T
weights, and its w-force (dividing by the common leading
z difference) would require z_h/(z_h-z_C)=-2. This is
impossible for positive masses and is not an identity on
their function field. If there is no maximal auxiliary at
h but a selected T edge, a match at one T site in the
resolved column leaves a unique maximal ordinary term,
contrary to A_h constancy. A distinct site instead gives
the isolated signed potential and derivative equations
V=V'=0: the force right side in the resolved column
has strictly higher order, since the corresponding
coarse coordinate has depth d and s=(d+b)/2>0. Use the
one-column quartic test, with z and w interchanged. Thus
h has no maximal ordinary or auxiliary edge.

Now suppose c_p<c_q, so p is the uniquely shallow exterior
label in w. Centre of mass shows that both w_C and w_h
have depth c_p with a nonzero leading coefficient (at
this scale q,h and T are coincident and distinct from p).
Similarly the uniquely shallow z label h gives z_C depth
d and all absolute z depths at least d. In the expression

    I = sum_i m_i (z_i-z_C) w_i

the h summand has order exactly d+c_p and all remaining
summands have order at least a+c_p>d+c_p.
Since I is a nonzero constant, d+c_p>=0.
Thus both exterior auxiliary terms at p,q are regular,
a+c_p>0, and the ordinary maximum must occur among the
p/q-to-T and p-q edges.

If p-q is maximal, the fixed gradients force each p and q
to have a maximal T edge as well. For p the resolved z site
cannot be distinct from the T sites, since its offsite
order (a+c_p)/2 is strictly below the baseline
(a+c_q)/2 of every q-T edge. Therefore p has a unique
maximal T neighbour i, at z depth 2*s-c_p>a. The
p-q edge has that same z depth because its w depth is
c_p. Hence the q-i z depth is at least 2*s-c_p.
But i is q's only possible maximal T neighbour (the other
q-T z depths are a), and the z depth required at
maximality is 2*s-c_q<2*s-c_p. Contradiction.

If p-q is not maximal, p has no maximal edge: it would
have to match a T site by the same baseline comparison,
and its sole maximal edge could not cancel in A_p. Thus
q must have a maximal T edge, and it must be distinct
from all three T sites, since a unique highest edge
cannot cancel in A_q. In particular s=(a+c_q)/2>0.
If p and q have the same z site then both are offsite,
and their mutual z depth alpha>a. At p the p-q term of
the w-force is strictly stronger than every T term
(which has z depth a and w depth c_p) and the mixed
term (depths d,c_p). It is also stronger than the
right side m_p w_p, since alpha+c_p>a+c_p>0.
This contradiction shows the p-q z depth is a.
At q the p-q edge therefore cannot enter the leading
w force, since it has strictly lower ordinary order and
the same z depth as the three T terms. Nor can it
enter the leading z force, because its w depth is
smaller than c_q. The mixed edge is also lower in both
comparisons. The q w-force right side has strictly
higher valuation because a+c_p>0 and v_0(w_q)=c_p.
The fixed A and leading force now give the same isolated
V=V' test, again impossible at generic T masses.

This excludes the 2+1 mixed-contact case when the two labels
resolving the same column have distinct coarse depths.
When those depths coincide, the moment argument does not
force all auxiliary weights to be regular; a separate
analysis of their leading terms is needed. This section
does not cover an exterior label separated in both columns.

### Mixed contact columns: equal depths on the two-label side

Keep the mixed hypotheses and the singleton exclusion above,
now with c_p=c_q=c. All T and p,q absolute z coordinates have
the same nonzero leading value Z_0 at depth d<a, since h is
the uniquely shallow label in z. Absolute w depths are at
least c. Define s_0=(a+c)/2; the exterior maximum is at least
s_0 since all T edges to p and q have at least that order.

First suppose the auxiliary terms at p,q are strictly below
the maximum s, with s+d+c>0. This includes d+c>=0 and the
strictly supercritical case s>-(d+c) below. If s=s_0>0,
both p and q are offsite (an on-site T edge would be
stronger). Their mutual ordinary edge is also maximal
because both its coordinate depths are at least a,c.
It therefore has exactly those depths, so the two
exterior sites are distinct in each column. This is the
two-label contact case excluded above by the independent
exterior mass relation; all mixed terms are lower and the
w-force right sides are lower because s+a+c=3*s>0.

If s>s_0, each exterior label has at most one maximal T
edge, since only a deeper contact z difference at one
specific T site can give that order. The fixed A equations
then force the mutual p-q edge to be maximal, and both p
and q to have their maximal T edge. If the mutual w
depth is greater than c, its z depth is strictly less
than alpha=2*s-c. The two T anchors cannot then be the
same, since their two z edges of depth alpha would imply
that the p-q z depth is at least alpha. Distinct anchors
give p-q z depth a; at either outer label its selected
T edge is then the unique dominant term in the w force
(denominator depth alpha>a), and the right side is lower
since s+alpha+c=3*s>0. Contradiction. If the mutual w
depth equals c, the mutual z depth is alpha>a and
the two T anchors must be the same. All three selected
z differences have depth alpha, and the two outer A
equations make the p-q weight opposite to each T
weight. The leading w-force equation at p then requires
equality of its two nonzero scaled z differences, so the
anchor and q would coincide at depth alpha, contradicting
the selected anchor-q z depth. This excludes all cases
with s+d+c>0.

Finally suppose d+c<0. The inertia identity used in the
unequal-depth case implies that the triangle w site W at
depth c is zero: otherwise the term from h in
sum_i m_i(z_i-z_C)w_i has order d+c<0 with no other
term at that order (all other z differences from C have
depth at least a). Thus the coarse w sites p,q of the
two exterior labels are nonzero and satisfy P*p+Q*q=0
by the w centre condition, where P=m_p and Q=m_q.
In particular p and q are distinct. Both corresponding
auxiliary terms have order exactly -(d+c); hence
s>=-(d+c) by the fixed A equations. The strict
inequality was covered above.

For equality s=-(d+c), let X,Y be the summed leading
ordinary T weights incident on p,q, respectively, and let
K be their mutual edge coefficient (zero if lower).
All their exterior w differences have the stated coarse
values, and the mixed edge is lower. Their fixed A and
z-force equations at p therefore give

    X+K=-P*Z_0*p/2,       X/p+K/(p-q)=P*Z_0.

The two analogous equations at q give
Y+K=-Q*Z_0*q/2 and Y/q+K/(q-p)=Q*Z_0.
Subtracting the corresponding pairs yields

    K=3*P*Z_0*p*(p-q)/(2*q)
     =3*Q*Z_0*q*(q-p)/(2*p).

Thus P*p^2+Q*q^2=0. Together with P*p+Q*q=0 this
would force P+Q=0, which is impossible on the generic
mass surface (and for positive P,Q). This closes the
equal-depth mixed case as well.

Consequently a pure triangle pole supporting an exterior
zero cannot have all three exterior labels resolving a
column with both contact orientations represented.
The mixed cases that include an exterior label separated
in both columns, and the unequal-depth all-one-column
configuration, remain outside this proof.

## Same-column contacts with three distinct coarse depths

Assume every exterior label resolves z, with w depths
c_1<c_2<c_3<b from the triangle centre. Put t=-(a+c_1)
and let s>0 be the maximum exterior ordinary order.
The absolute w depths of all six labels are c_1.
Indeed at that scale only exterior label 1 differs from
the other five; centre of mass makes both sites nonzero
and the leading ratio w_1/(w_1-w_C)=(M-m_1)/M.
All absolute z depths are at least a. Write Z_i for
their scaled z sites at depth a and W for the nonzero
w site of the five-label block. Put s_i=(a+c_i)/2,
so s>=s_3>s_2>s_1. As always the fixed exterior A_i
identities bound every exterior auxiliary order by s.

If s<t, then all exterior Z_i are zero since their
w sites are nonzero and a nonzero product would have
order t. The z centre identity makes the weighted
centroid of the T sites zero, which generically is
not one of those sites. Thus every exterior-to-T z
difference has depth a. Sum the three exterior
w-force equations (ordinary weights divided by z
differences), multiplying each force equation by its
mass first. The exterior pair forces cancel, and all
remaining terms have order at least -s-a>c_1.
But the right side is -M_T*w_C, of depth c_1,
contradiction.

For s>=t use the leading z-force equations at the
shallow w site of each exterior i. Let B_i be the
sum of primary maximal ordinary coefficients incident
on i going to an earlier exterior label, and C_i
the sum going to T or to a later exterior label.
All differences to the latter group at w depth c_i
have one common nonzero leading value; earlier
differences are shallower, hence their terms disappear
after scaling the z force by the maximal weight and
that depth. For i=2,3 the force right side also
disappears since v_0(z_i)>=-s-c_1 by its auxiliary
bound, and c_i>c_1. Thus C_i=0. At i=1, the same
conclusion holds for s>t since v_0(z_1)>=a.
At s=t a maximal auxiliary would instead give a
nonzero C_1 by A_1, and the ratio
w_1/(w_1-w_C)=-2 by the z force, impossible by the
centre ratio. So that auxiliary is lower and C_1=0
also at equality. By the fixed gradients, B_i is
one half the primary maximal auxiliary coefficient
at i, or zero if that auxiliary is lower.

For s>t all auxiliaries are lower, hence B_i=0.
The 12 edge cannot be maximal, as it is the sole
possible contributor to B_2. If a remaining exterior
pair edge is maximal then both 13 and 23 are maximal
by B_3=0. At exterior label 1 its C_1=0 forces a
maximal T edge as well. Its T edge and the 13 edge
both have z depth 2*s-c_1>a, so label 3 has a T
edge of z depth at least 2*s-c_1 and w depth c_3.
This is stronger than s, impossible.
Thus no exterior pair is maximal. Each of the first
two labels has at most one maximal T edge since
s>s_2; C_i=0 then excludes both labels. Label 3
is therefore maximal and offsite, with s=s_3.
Its fixed A equation gives the signed V=0 at its
z site. To obtain V'=0, sum the mass-weighted
w-force equations over all exterior labels sharing
that same fine z site at a, which is not a T site.
All potentially amplified interior forces cancel
exactly. The crossing subleading weights disappear,
since crossing z differences have depth at most a.
Only the T forces from label 3 survive, while the
right sides disappear by s+a+c_1>0. This gives
V'=0 and contradicts the quartic squarefreeness test.

It remains s=t. The auxiliary at label 1 is lower
as shown, hence Z_1=0. If the auxiliary at label 2
were maximal, B_2 would require edge 12 maximal.
Its z depth 2*s-c_1 is strictly greater than a
because a+c_1=-s<0, so Z_2=Z_1=0, contradicting
the maximal auxiliary. Thus Z_2=0 and 12 is lower.
At label 3 a maximal auxiliary would require at
least one of 13 and 23 maximal. Their required z
depths 2*s-c_1 and 2*s-c_2 are both greater than a
(the second because s>=s_3>s_2); either would imply
Z_3=0, again a contradiction. Therefore all exterior
Z_i vanish. By the z centre equation their common
site is the centroid of T and is not a T site
generically. No T edge at either of the first two
labels can attain s since it has order s_i<s.
Then C_1=C_2=0 exclude the remaining exterior edges
13 and 23. Label 3 must be maximal and its fixed A
requires the signed V to vanish at the T centroid.

This is a nonidentity on the triangle mass surface.
In the quartic normalization already given, specialize
x=(1,2,3) and the triangle z sites (0,1,2/3). The
weighted centroid is 5/21, and at that point the
quartic multiplied by 21^4 is 36672357001, nonzero.
As a zero signed sum would be a zero of this quartic,
generic masses cannot satisfy the required cancellation.

This excludes all homogeneous-contact-column poles
with three distinct exterior coarse depths. Equal
depths for exactly two of these exterior labels, or
a label separated in both columns, are not covered.

### Two equal deeper coarse depths

Keep one-column contacts, with c_1<c_2=c_3=c<b. Absolute w
depths are c_1, with common nonzero coarse site W except at
label 1. Write t=-(a+c_1), s_0=(a+c)/2 and let s>0 be the
maximum exterior ordinary order. The argument summing all
three exterior w forces when s<t still applies, so s>=t,
and clearly s>=s_0. Label 1 has no maximal auxiliary:
for s>t by the depth bound, and for s=t by the isolated
coarse centre ratio in its leading z force and fixed A
equations. In either case its ordinary incident sum is zero.
When s=t its leading z site at a is Z_1=0.

For the two deeper labels p,q let u,v be their nonzero w
sites measured from T at depth c, and let X,Y be their
summed primary maximal ordinary T weights. Let K be the
primary maximal p-q coefficient, or zero when this edge is
lower. The edges from label 1 are too shallow in w to
enter the normalized z force at depth c. Those normalized
right sides vanish since the auxiliary bound gives
v_0(z_j)>=-s-c_1 and c>c_1.

If u=v, a maximal p-q edge, of w depth beta>c, would be
the sole such edge in its exterior coarse w class and fail
the z-force balance there (s+beta+v_0(z_j)>0). So K=0.
Sum those two z forces at depth c rather than taking their
limits separately: a subleading p-q term with a deep
denominator need not vanish separately, but cancels in the
sum. Thus X+Y=0. The case s=s_0 cannot have u=v, since
the p-q z depth is at least a and its w depth >c, giving
an edge stronger than s_0. For s>s_0 each outer label has
at most one maximal T edge. If X and Y are nonzero their
anchors cannot coincide (which would make the mutual edge
stronger than s). With distinct anchors at least one of
p,q has no z coincidence at depth >a with label 1;
in that label's w force its T edge of depth 2*s-c>a
is the unique dominant term, including versus the right
side by s+2*s-c+c_1 > s+a+c_1>=0. This is impossible.
So X=Y=0 and no maximal T edge touches p or q. If both
1-p and 1-q were maximal, their z depth 2*s-c_1 would
force a stronger p-q. If just one were maximal, label 1
would need a maximal T edge to cancel it. That anchor
would then also have a deeper z difference to the
corresponding p or q, producing a stronger edge there.
Hence there is no maximal term, contradiction.

Assume therefore u!=v. If K=0 the two normalized z
forces give X=Y=0; if K is nonzero they give
X=-u*K/(u-v), Y=v*K/(u-v). With K=0 the fixed A
equations require that the leading 1-p or 1-q
ordinary coefficient, if nonzero, gives half the
corresponding auxiliary coefficient. For s>t this
is impossible since auxiliaries are lower. At s=t a
maximal edge to label 1 has z depth 2*s-c_1>a, and
forces that label's other endpoint's z site to be
Z_1=0, so its auxiliary is lower as well. Consequently
neither edge to label 1 is maximal. Label 1 itself
cannot then have a maximal edge: its T baseline is
strictly less than s and a unique deeper site cannot
cancel the ordinary sum. A maximal T edge at p or q
with X=0 or Y=0 must therefore be offsite with
s=s_0 (three T edges). But the p-q difference has z
depth at least a and w depth c, so in that case it
cannot be lower than s. This excludes K=0.

For K nonzero and s>s_0, X and Y require a unique
anchor for each p and q at z depth alpha=2*s-c.
Since the p-q z depth is also alpha>a, the anchor
is the same. There is no maximal edge to label 1:
two would make p-q stronger, and one would require a
canceling maximal anchor edge at label 1, forcing
a stronger edge from that anchor to p or q.
If s>t, the fixed A equations would require
X+K=Y+K=0, contradicting u,v nonzero and the
z-force ratios above. If s=t, the common z site
of p,q and the anchor, denoted Z, must be nonzero
by those same equations, and with P=m_p,Q=m_q and
D the anchor mass they give u/v=-Q/P. Label 1
has Z_1=0, so its w-force terms at p and q have
only z depth a and are lower. The two leading
w-force equations and squared metric give

    X^3*u/D^2 + K^3*(u-v)/Q^2=0,
    Y^3*v/D^2 + K^3*(v-u)/P^2=0.

Thus D^2=Q^2*u^4/(u-v)^4=P^2*v^4/(u-v)^4.
With u/v=-Q/P this requires Q^6=P^6, a nonidentity
in the free outer masses.

Finally take K nonzero and s=s_0. The two p,q z
sites are distinct and offsite, so label 1 cannot
have maximal edges to both; if it has one then it
shares an offsite z site, and would lack a maximal
T edge to cancel it. Hence there are no maximal
edges incident on label 1. If s>t, this is the
previous distinct-site two-label contact proof:
the w-force right sides are lower and the same
auxiliary-free A and force identities apply. A
possibly amplified lower 1-p or 1-q term is handled
by summing the mass-weighted w force over the fine z
site containing p or q; only the T terms of p or q
and their mutual crossing edge survive at scale a.
These fine sites contain no T label.

If s=t, let x,y be the absolute z sites of p,q,
so x,y are measured relative to Z_1=0. The two
fixed A equations and the z-force ratios make x,y
nonzero and give R=u/v=-Q*y/(P*x). If label 1
were offsite, its w-force right side would have
order c_1=-s-a, while all left terms would be
lower: every z difference from it would have
depth a and none of its ordinary edges is maximal.
Thus one of the T sites is at zero. This fixes
the z translation of the leading T shape. Write
S for its mass-weighted z sum, which is nonzero
because its centroid is generically not a site.
The z centre identity is P*x*(1-R)=-S.

Let F_p(x),F_q(y) be the respective signed triangle
potentials on their square-root covers; they are
nonzero since X,Y are. Set f_p=F_p'/F_p,
f_q=F_q'/F_q, Delta=x-y. In the w-force equations
the 1-p,1-q edges have z depth a and lower order
since x,y differ from zero; the right sides have
leading coarse value W. Using X,Y and the fixed A
equations to eliminate all scale factors gives

    2*R*f_p+(R-1)/Delta=2/x,
    2*f_q+(R-1)/Delta=2*R/y.

These equations on the two-site cover and R have
dimension at most one. Where 2*f_p+1/Delta is not
zero, the first solves uniquely for R. Substitution
in the second is not an identity on a product of any
two branches: take x to a nonzero T site with
generic y fixed. Then f_p has a pole and R tends to
zero; the asserted identity would give
2*f_q=1/(x_site-y) for varying y, impossible since
f_q has poles at all three T sites. Where
2*f_p+1/Delta=0, the first equation also forces
2/x+1/Delta=0, so y=3*x/2 and f_p=1/x. The latter
is a nonidentity by the pole at a nonzero T site,
leaving finitely many sites and at most one free R.
In either case R!=1 and the two masses P,Q are
uniquely determined from x,y,R,S by the centre
and gradient ratio equations. Their joint image
has dimension at most one, incompatible with
generic independent exterior masses.

This completes the exclusion for c_1<c_2=c_3.
The reversed two-level ordering c_1=c_2<c_3 and
models involving exterior double separation remain.

### Two equal shallower coarse depths

Let p,q be exterior labels at common w depth c from T,
and h at depth C>c (all resolve z, all have w depth <b).
Set t=-(a+c), let s>0 be the exterior maximum order, and
let s_h=(a+C)/2>s_0=(a+c)/2. Relative w sites at c are
u,v, both nonzero for p,q, with T and h at the same site.
Write W for the absolute w site of T and h, so p and q
have absolute sites W+u,W+v, and

    M W+P u+Q v=0,                                (Cw)
    P Z_p u+Q Z_q v=0  if a+c<0.                  (I0)

Here P=m_p,Q=m_q, Z_i are the absolute z sites at depth
a, and (I0) is the scaled inertia after subtracting W
times the z centre identity. All absolute w depths are
at least c. Auxiliary orders are bounded by s.

Let K denote the primary maximal p-q weight (zero if
lower), and let E_p,E_q sum their primary maximal
ordinary weights to T and h. If u=v, K must be zero
whenever the normalized right side of the z force at
the p-q w depth is lower: that depth is then >c,
and the sole edge in this exterior coarse class could
not balance. This right side is lower for s>=t by the
absolute z lower bound a. If u!=v, the fixed A and z
force at p,q give

    K*v/(u-v)=P*Z_p*(W+3*u)/2,
    K*u/(v-u)=Q*Z_q*(W+3*v)/2                     (G)

when s=t. When s>t the right sides in (G) are zero:
both auxiliaries and normalized force right sides
are lower. If W=0 and s<t write auxiliary
coefficients J_p,J_q instead. Then the same subtraction,
at scale s, gives

    K*v/(u-v)=-3*J_p/2,
    K*u/(v-u)=-3*J_q/2.                           (G-)

Indeed at p the z force normalized by the relative
coarse w difference has left side E_p+u*K/(u-v);
when W=0 that right side equals -J_p by the leading
definition of the auxiliary. The A equation is
E_p+K=J_p/2. Analogous statements hold at q.

If s>t, these observations give K=0 (both for u=v
and for distinct sites). The z force at h, at w
depth C and with the earlier w depths shallower, gives
zero summed maximal T weights at h, since
s+a+C>0. Its fixed A therefore requires either both
or neither of its two exterior edges to be maximal.
If both, their z depths equal 2*s-c>a, so their third
side p-q has z depth at least that, and w depth at
least c. This would make K nonzero or give a stronger
edge. Thus no exterior pair is maximal. The shallow
labels each have at most one T edge at s>s_0, hence
cannot contribute a maximal edge by their fixed A.
The deepest label h must be offsite with s=s_h and
signed V=0. Sum the w force over its z fine site
(which misses T) to eliminate any amplified internal
subleading edges, just as in the preceding distinct
depth argument. The right side is lower by
s+a+c>0, so V'=0, contradiction.

Suppose s<t. If W!=0, the lower bound on the auxiliary
order implies Z_h=0 and Z_j=0 whenever the absolute w
site of j is nonzero. At most one of W+u,W+v can
vanish: if both vanished, (Cw) would give
(M-P-Q)W=0. If exactly one vanishes, (I0) forces its
Z site to vanish too, since its relative site is nonzero.
Hence all exterior Z sites are zero; the T centroid
is zero and differs from every T site generically.
Summing the exterior w-force equations is then
impossible: every crossing edge to T has z depth a
and order at most s, whereas the right side
-M_T*w_C has depth c<-s-a.

If s<t and W=0, (Cw) gives P*u+Q*v=0, in particular
u!=v. Suppose K is nonzero. By (G-) both auxiliary
coefficients are nonzero, so both p and q absolute z
depths are -s-c; their mutual z depth is 2*s-c and
thus their leading absolute z coordinates at -s-c
coincide. This would give J_p/J_q=P*u/(Q*v)=-1,
inconsistent with (G-), which gives J_p/J_q=-v/u.
Thus K=0, both auxiliaries are lower, and E_p=E_q=0.
Also Z_p=Z_q=0 from their nonzero absolute w sites
and s<t. If Z_h!=0, the h-p,h-q terms have primary
order s_0<s, so E_p,E_q can contain only a single
maximal T edge each (and hence none). It remains only
h, treated below. If Z_h=0 all exterior sites are
zero, and the T centroid is zero but not a T site.
Then the p/q-to-T terms have lower order s_0; hence
E_p=E_q=0 excludes the remaining exterior edges too.

For the critical s=t we have a+c=-s<0. If K is
nonzero, then u!=v as above, and its z depth
2*s-c>a makes Z_p=Z_q=Z. By (I0) and (Cw),
W*Z=0. If Z=0, (G) gives K=0. If W=0 use (G-)
(the same formulas apply at equality when W=0);
the two auxiliary coefficients must be nonzero,
and J_p/J_q=P*u/(Q*v)=-1 because the two z sites
coincide, again inconsistent with -v/u. Thus K=0.

When u!=v, (G) then implies Z_p=Z_q=0: at most one
of W+3*u and W+3*v can vanish, and (I0) rules out
the surviving nonzero Z. When u=v, (I0) gives
P*Z_p+Q*Z_q=0. If both sites are nonzero they are
distinct (P+Q!=0); moreover W+u=(M-P-Q)*u/M is
nonzero by (Cw), so both auxiliaries are maximal.
At least one of these two sites differs from Z_h.
For the corresponding shallow label the edge to h
is not maximal since its z depth is a and w depth
is c. Its fixed A therefore requires a maximal T
edge, unique at a depth 2*s-c>a. This would dominate
its w force strictly: its exterior differences in z
both have depth a, its other T differences also have
depth a, and the right side is lower by
s+2*s-c+c=3*s>0. Thus p and q both have Z=0
also when u=v. Their auxiliaries are now lower and
their fixed A equations give E_p=E_q=0.

At equality, if Z_h!=0 then neither exterior edge
to h can be maximal (z depth a, w depth c), and
as before the shallow labels have at most one
candidate T edge each, so E_p=E_q=0 excludes both.
Only h can be maximal. If Z_h=0 all exterior sites
are at the T centroid, which is not a T site. Now
E_p=E_q=0 rules out the exterior edges just as in
the strict subcritical zero-site case. The h
auxiliary is lower since Z_h=0; its A equation
would require the same nonidentity signed potential
at the T centroid. The same last test covers
Z_h=0 in the preceding s<t case, because then
s=s_h and a+C=2*s>0. An auxiliary tied at h
would give a nonzero leading signed sum, hence
w_h/(w_h-w_C)=-2 from the z force. It would require
absolute w depth C, but the absolute z depth of
h is greater than a, so its auxiliary would
instead be regular. This contradiction justifies
the use of the fixed A potential test.

In the outstanding isolated h case with Z_h!=0,
all crossing p/q edges have z depth a and w depth c,
and ordinary order s_0<s. If h is on a T site, its
required sole maximal T term can only cancel in A
against a maximal auxiliary. Comparing the z force
using its common leading T w difference with A
would force w_h/(w_h-w_C)=-2, in particular
v_0(w_h)=C. But then the selected T edge of
z depth 2*s-C>a uniquely dominates its w force,
whose right side is lower by 3*s>0.
If h is offsite then s=s_h>0 and a maximal auxiliary
would again force v_0(w_h)=C by that ratio, impossible
since v_0(z_h)=a and a+C=2*s>0. Hence A yields V=0,
and the w force yields V'=0: if the auxiliary is
below s and v_0(z_h)=a, then s+a+v_0(w_h)>0, and
the p,q terms have no amplification beyond the
common T z depth a. The quartic test contradicts this.

The two-level same-column exclusion is complete.
Together with the other depth patterns and the mixed
orientation exclusion, any remaining exterior zero at
a pure triangle pole must include at least one exterior
label separated in both columns (but not all three,
by the separated contraction).

## A doubly separated label: two same-orientation contacts without alignment

Let N be the doubly separated exterior label, with centroid
coordinate depths d<a,e<b, and p,q resolve z with w depths
c_p,c_q<b. Put c=min(c_p,c_q). Assume neither p nor q is
aligned with N in their coarse w column, meaning
v_0(w_N-w_j)=min(e,c_j) for j=p,q.
We reduce this case to a single critical offsite configuration.

Indeed both N-to-contact edges are strictly below the
corresponding contact-to-T baseline (their z depth is d<a
and w depth at most c_j). The three N-to-T edges have one
common leading signed distance up to signs, with nonzero
effective sum of T masses generically. If they attained
the exterior maximum, their summed coefficient would
therefore be nonzero. Comparing the fixed A_N equation
with its w force (all the z differences from N to T have
the same leading value) would then give
z_N/(z_N-z_C)=-2. In forming this comparison the
lower N-to-contact weights have the same z denominator
depth d and disappear; if the auxiliary were lower,
the fixed A_N would already be impossible. But N is
the unique z outlier, so the centre ratio is
(M-m_N)/M, not -2. Thus no maximal ordinary or auxiliary
edge touches N.

All other bodies have the same nonzero absolute z site
Z_0 at depth d, because N is the unique outlier in z.
The inertia identity is
I=m_N(z_N-z_C)w_N + sum_(j!=N) m_j (z_j-z_C)w_j.
If e<c, the first term has order d+e and the rest
have order at least a+e>d+e; hence d+e=0.
All absolute w depths are at least e, so the remaining
auxiliaries are lower. The two-contact force analysis
below applies, with right sides lower since
s+d+e>0 and s+a+e>0. Otherwise e>=c, and all
absolute w depths are at least c. Whenever s+d+c>0
the auxiliaries are lower and the corresponding
normalized force right sides are lower since a>d.
The N-to-contact terms cannot be amplified in the
relevant exterior leading equations: their z depth
is d<a and their w depth at most the T baseline
for either contact label.

For completeness in this lower-auxiliary case:
if c_p<c_q, a maximal mutual edge would require a
maximal T edge at p by A_p, and p would have to be
at an anchor since its offsite baseline is below
the q baseline. Then the z depth of p-q and p-anchor
is 2*s-c_p, forcing q-anchor at least as deep,
which is stronger at w depth c_q. So the mutual
edge is lower. Only q can be maximal, offsite.
Its fixed A gives V=0 and summing the w force over
the contact labels in its fine z site gives V'=0,
with the lower N terms negligible. If c_p=c_q,
write s_0=(a+c)/2. At s=s_0 both sites must be
offsite and mutually distinct in both columns, the
mutual edge must be maximal, and the offsite coupled
two-label test applies. At s>s_0 each label has at
most one T edge, so both and the mutual edge must
attain s. If the mutual w depth is greater than c,
the anchors must be distinct (or the mutual edge
is stronger); a unique deep anchor term then
dominates the w force at each outer vertex. If
the mutual w depth is c, its z depth is 2*s-c>a,
so both anchors coincide. Its weight is opposite
to both anchor weights by A, so the leading w
force at p would force equality of the two scaled
z sites of q and the anchor, impossible at the
selected depth. Thus the lower-auxiliary case is
excluded.

Now suppose e>=c and d+c<0. The first inertia
summand forces w_N to have zero leading site
at c, because all other summands have order at
least a+c>d+c. Let W be the absolute w site of
T at c. If e>c this gives W=0; for distinct
c_p,c_q this is itself impossible by the w centre
condition, since just one contact has a nonzero
relative site at c. If e=c and c_p<c_q, only p
has a nonzero relative site u, and since N is
zero at c the centre condition gives
W=-P*u/(M-m_N). Both contacts have nonzero
absolute w sites, hence auxiliary order t=-(d+c).
Necessarily s>=t; equality would force the z-force
and A ratio (W+u)/u=-2 at the shallow p.
This contradicts the displayed centre formula.
These arguments leave equal c at the order s=t,
since in that case at least one of the two absolute
w sites is nonzero (otherwise the centre condition
and the T mass would force W=0 and both relative
sites zero).

Write u,v for the two nonzero relative w sites at
depth c, P,Q for their masses, C for the total T mass
and M'=P+Q+C. Then M'*W+P*u+Q*v=0. If u=v the
mutual edge cannot be maximal at its strictly greater
w depth: that coarse class excludes N by nonalignment,
and its normalized force right sides are lower at
that depth because s+d+c=0. Sum the two z forces at
depth c to cancel the mutual term even if amplified.
Combined with the two fixed A equations this gives
(W+u)/u=-2, impossible by the centre formula.
Thus u!=v. For X,Y the summed primary maximal T
coefficients and K the mutual maximal coefficient
(possibly zero), the equations are

    X+K=-P*Z_0*(W+u)/2,    X/u+K/(u-v)=P*Z_0,
    Y+K=-Q*Z_0*(W+v)/2,    Y/v+K/(v-u)=Q*Z_0.

K cannot be zero, for that would give W+3*u=W+3*v=0.
Subtracting these equations gives
3*(P*u^2+Q*v^2)=M'*W^2. If W=0, the centre equation
P*u+Q*v=0 contradicts that identity. In particular
e=c is necessary, because e>c forced W=0. Normalize
W=1; the last two equations determine finitely many
ratios u,v over the field of P,Q,C, since the
quadratic on the centre line has nonzero leading
coefficient 3*(P+P^2/Q).

If s>s_0=(a+c)/2, the selected mutual edge has z
depth alpha=2*s-c>a. Each label must have a maximal
T edge, else the mutual term alone dominates its w
force at alpha (the right side is lower because
s+alpha+c=3*s). Their anchor is a common T site at
that depth; denote its mass D. At that site
X+Y+K=0 by the ordinary z-depth sum (infer the
single missing anchor subclass as above). The
fixed A equations then give K=Z_0*C*W/2, so
X/K,Y/K are fixed by the finite ratios above.
The w force at p at alpha and the squared metric
give X^3*u/D^2+K^3*(u-v)/Q^2=0, with both
numerators nonzero. This fixes D^2 algebraically
over P,Q,C, impossible since the individual T
anchor mass varies on the resonance at fixed total
C. For example, varying the positive ratio x_1/x_2
and then scaling to fixed C varies each of the
three mass shares. This excludes the anchored
critical case.

The remaining nonaligned two-contact case has
e=c_p=c_q=c, d+c<0, s=-(d+c)=(a+c)/2>0,
N's absolute w site zero, W nonzero, and both
contacts at distinct offsite z locations. Their
coarse w ratios satisfy the two finite-ratio
equations above. Actual alignment, two separated
labels, and contacts resolving opposite columns
are separate issues.

### Closing the nonaligned critical offsite case

Use the last critical offsite branch of the preceding
section. Normalize W=1, and write r=u/W and l=v/W.
Their two coarse equations are

    P*r+Q*l=-(C+P+Q),   3*(P*r^2+Q*l^2)=C+P+Q.

Let x,y be the two distinct offsite z locations in the
scaled triangle z shape, Delta=x-y. Write F_p(x),F_q(y)
for the respective signed T potentials. Set U=X/K,
V=Y/K for the ratios of total p-to-T and q-to-T weights
to the maximal mutual weight. From the two fixed A
and the two leading z-force equations,

    U=r/(r-l)*(2*l/(1+3*r)-1),
    V=l/(r-l)*(1-2*r/(1+3*l)).

These computations can be done where 1+3*r,1+3*l
are nonzero, as they must be under generic masses
with K nonzero. They also follow by eliminating
K/(Z_0*W) from the two equations in (G).
The leading w-force right sides are lower at this
offsite order (s+a+c=3*s>0), and all N edges are
lower at denominators of z depth d<a. Thus the
two w-force equations and the squared metric give

    F_p(x)^2*Delta=Q^2*U^2*r/(r-l),
    F_q(y)^2*Delta=P^2*V^2*l/(r-l),
    2*U*(F_p'/F_p)*Delta=1,
    2*V*(F_q'/F_q)*Delta=-1.

Here the derivative equations are stated on the open
set U,V nonzero, which is sufficient at generic
masses by the limits below. These identities are
unchanged by the common z and w scales and by
the signed square-root choices inherited from the
actual branch.

Assume this model occurs at the generic mass point.
Take an algebraic solution over the function field
there and extend the P=0 valuation, keeping Q and
the triangle masses as independent coefficients.
From the two coarse equations, r has order -1/2,
while l has order zero and tends to l_0=-1-C/Q.
Indeed if r stayed bounded then l would tend to
l_0 and the second equality would require
3*Q*l_0^2=C+Q, a nonidentity. If the negative
order of r were at most -1 then the term P*r^2
would dominate Q*l^2 by the centre equation.
For -1<ord(r)<0, l tends to l_0 and the same
nonidentity forces 1+2*ord(r)=0. Therefore

    U -> -1,  V -> -2*l_0/(1+3*l_0) != 0.

The potential equations give F_p^2*Delta -> Q^2 and
F_q^2*Delta -> 0; the latter even has order 5/2.
Both logarithmic derivative times Delta converge
to finite nonzero constants, the first to -1/2.

If Delta tends to a finite nonzero value and the
sites are finite, F_q must tend to a zero off the
T sites; its logarithmic derivative then has a
pole (a constant zero is excluded by the nonzero
generic right side). If Delta is finite nonzero
and the sites diverge, F_p tends to zero and the
first potential equation fails. If Delta tends to
zero, F_p must diverge, so x tends to a T site A
and its inverse square-root pole shows Delta has
the same order as x-A. But then y-A=(x-A)-Delta
has at least that order, and F_q^2*Delta cannot
tend to zero. Finally if Delta diverges and x stays
finite, F_p must approach an offsite zero, making
its logarithmic derivative times Delta divergent.
If x diverges, the first derivative limit gives
Delta/x -> 1, since the logarithmic derivative is
asymptotic to -1/(2*x). The leading coefficient
of F_p at infinity is a nonzero signed sum K_T
of T masses, independent of Q. Consequently the
first potential limit would give K_T^2=Q^2,
a nonidentity in the independent exterior mass Q.
Every possible valuation of Delta contradicts
the equations. Thus the nonaligned same-orientation
case with two contacts and one doubly separated
exterior label is excluded at generic masses.

## Two separated labels and one uniquely shallow contact

Let p be the sole contact (resolving z) with coarse w depth c
relative to T. Let A,B be doubly separated, with relative
depths (d_i,e_i), d_i<a and c<e_i<b. Put d=min(d_A,d_B).
This configuration cannot support an exterior zero.

At the w scale c, p is the unique outlier from the
remaining five labels. The two p-to-separated edges are
strictly below both their p-to-T baseline (their z
denominator depths are shallower, w depth c) and the
baseline of the corresponding separated label to T
(their w difference is shallower). A maximal ordinary
p edge would therefore touch T. Comparing the fixed
A_p and z-force equations excludes a maximal auxiliary
there, since otherwise the leading ratio would be
w_p/(w_p-w_C)=-2 rather than (M-m_p)/M. In the absence of
a maximal auxiliary, a match to a T site gives a
single maximal ordinary term and is impossible. An
offsite match gives V=V'=0 as before: the two lower
separated edges have no deeper force denominators,
and the absolute w depth of p is c, giving the
normalized right side order 3*s>0 if s=(a+c)/2.
Thus p has no maximal ordinary or auxiliary weight.

For the two separated labels, contract their three
T edges to the T centroid, using the signed effective
mass coefficients kappa_A,kappa_B as in the wholly
separated argument. They are nonzero units at the
generic resonance. The p edges are strictly lower
and can be ignored in all selected crossing
balances: at any z subclass not containing the
centroid their depth equals the z depth to the
centroid, which is at most the subclass depth.
In w they have depth c below every contracted
ordinary w depth. The same bounds ensure errors in
the effective T edges do not enter the balances.
Use the composite valuation on the two separated
masses, with kappa_A,kappa_B units.

If d+c>=0, every normalized right side is lower:
all absolute z and w depths are at least d,c by
centre of mass. This remains true if d+c<0 and the
maximum exterior order s is strictly greater than
-(d+c). Then no auxiliary is maximal. The effective
site graph has one missing force label (centroid),
and therefore at most one missing subclass in
each coarse class, recovered by antisymmetry.
The resulting ordinary circulation is impossible
by the least free label third-side argument.

Suppose d+c<0. In the identity I=sum_i m_i z_i
(w_i-w_C), all terms except the contact p have order
strictly greater than d+c. If z_C had order d, so
would z_p, and the term from p alone would have
order d+c, contrary to the constant nonzero I.
Hence z_C has order greater than d. The z centre
condition then forces both separated labels to
have order d, with opposite leading mass-weighted
z coordinates. Their absolute w sites at c coincide
with the nonzero w_C site. Consequently their
auxiliary orders both equal -(d+c), and the sum
of their primary auxiliary coefficients is zero.
The fixed A_i equations require s>=-(d+c), so it
remains only equality.

At equality keep the two auxiliary edges in the
effective depth graph. In z all selected ordinary
and auxiliary edges have primary depth d, and the
centroid and origin share a single refined subclass
at that depth because v_0(z_C)>d. The exact
equations at exterior-only subclasses give all
other balances, and the one remaining subclass is
recovered by antisymmetry. In w, every selected
ordinary edge has primary depth greater than c, so
its coarse class misses the origin and has at most
one missing centroid subclass. At primary depth c
only auxiliary edges can be selected; their two full
w depths are equal since their w difference has
higher primary order. The exact zero sum of their
primary coefficients implies that, at the composite
maximum, either neither is selected or both are
selected and their two residues sum to zero.
This supplies the only needed w depth balance at c,
without claiming individual subclass equations there.
The complete depth sums again give a circulation.
Mass parity excludes auxiliaries from any simple
cycle, and the free-label third side now lies in
the contracted triangle of the two separated labels
and the one unit centroid. This is impossible.

This result does not treat a separated label aligned
at w depth c with the contact, or a separated label
strictly shallower than that contact in w.

## A doubly separated label and two opposite, nonaligned contacts

Let p resolve z, at w depth c<b, and q resolve w, at z
depth f<a. Let N be doubly separated, of relative depths
d<a,e<b. Assume no coarse alignment between N and either
contact in its unresolved column:
v_0(w_N-w_p)=min(e,c) and v_0(z_N-z_q)=min(d,f).
We show the exterior maximum cannot have positive order.

Every ordinary edge between two exterior labels is strictly
below the T baseline at either contact endpoint, when that
endpoint exists: the p-q depths are (f,c), the N-p depths
are (d,min(e,c)), and the N-q depths are (min(d,f),e).
At each contact such edges also have no deeper force
denominator than its T terms. At N these edges have
denominator depths at most d,e. In particular none of
these ordinary exterior pair edges can attain the global
exterior maximum.

If N-to-T edges attained a positive maximum s, their
leading sum would be nonzero by the signed effective
mass argument. The fixed A_N would force a maximal
auxiliary; comparing both force equations with that
identity gives the leading ratios
z_N/(z_N-z_C)=w_N/(w_N-w_C)=-2.
Thus its absolute coordinate depths would be d,e.
Its auxiliary and T ordinary orders would have to
be both -(d+e) and (d+e)/2, contradicting s>0.
So N's ordinary and auxiliary weights are below s.

At least one contact is maximal, say p (the opposite
case is symmetric). If its T site coincides in z,
one T edge is uniquely maximal. Its A requires an
auxiliary tie, and the z force then implies
w_p/(w_p-w_C)=-2 at the leading scale, so absolute
w_p has depth c. At the corresponding deepest z depth
alpha=2*s-c>a, its sole maximal T edge uniquely
dominates the w force (other force denominators have
depth at most a), whose right side is lower because
s+alpha+c=3*s>0. Thus p is offsite, of order
s=(a+c)/2>0.

If p's auxiliary is lower than s, A_p gives V=0 at
its offsite location. In the w force all three T
denominators have z depth a and the exterior pair
terms are lower without amplification; hence its
right side has depth at least -s-a. If strictly
deeper, it gives V'=0, contrary to quartic
squarefreeness. Thus v_0(w_p)=-s-a<c. Its auxiliary
being lower now implies v_0(z_p)>a. In particular
z_C has depth at least a, forcing the two z outliers
N and q to have the same relative depth d=f<a:
otherwise the unique shallower outlier would give
a shallower absolute centroid z coordinate by
centre of mass. Similarly coarseness of w_p
forces e<c, with N the uniquely shallow w label
and v_0(w_C)=e=-s-a. In the relative product sum
sum_i m_i(z_i-z_C)(w_i-w_C)=I+M*z_C*w_C, the N term
has order d+e<-s<0 and is strictly lower than
all other orders (q depth sum at least d+b,
p at least a+c, T at least a+b). The correction
M*z_C*w_C has order at least a+e>d+e, so this
contradicts constancy of I.

Now suppose p's auxiliary is maximal. Its A and z
force give w_p/(w_p-w_C)=-2, implying that the
absolute w depths of p and the triangle centroid
are c. With u the leading coefficient of w_p-w_C
at c, the coefficient of w_C is -3*u. If e<c,
w_C would be shallower from centre of mass with N
uniquely shallow; if e>c, p would be uniquely
shallow and its ratio would be (M-m_p)/M.
Hence e=c. Denote by v the N relative w
coefficient. The centre identity gives
m_N*v=(3*M-m_p)*u, so N's absolute w site
v-3*u is nonzero. The q absolute w site is
also nonzero at c since its relative w depth
is at least b>c.

Write alpha=-s-c<a. The absolute p and T
centroid z depths are alpha because the p
auxiliary is maximal and the p-to-C z depth
is at least a. The leading coefficient of z_C
at alpha is common to all four labels p and T.
N's auxiliary is lower, so its z depth is
strictly greater than alpha, since its w depth
is c. The q auxiliary bound implies its z depth
is at least alpha. The z centre identity now
forces q to have z depth precisely alpha so
that its auxiliary is also maximal. Comparing
its z-column denominator force and fixed A,
as for p with columns interchanged, gives
z_q/(z_q-z_C)=-2, hence z_q has leading
coefficient (2/3) times that of z_C.
This is impossible by the z centre equation:
the scaled coefficient sum would be
(M_T+m_p+(2/3)*m_q) times the nonzero
coefficient of z_C. Every case contradicts
the assumed exterior maximum.

The mixed-orientation hypothesis here still admits
aligned cases, where an N-to-contact edge can
become maximal because its coarse denominator has
a leading cancellation. Those cases are not covered.

### Both alignments in the opposite-contact model

Keep p resolving z and q resolving w, and use N for
the doubly separated label. Suppose N is aligned in
w with p and in z with q. Write (d,c) for the
relative depths of N to T; these are the unresolved
depths of q and p, respectively. At scales d,c
the relative leading sites of T,p,q,N have the
form (0,0),(0,u),(v,0),(v,u) with u,v nonzero.
If P,Q,L are their three exterior masses in that
order, the leading scaled inertia after subtracting
the global mass centre is

    u*v*(L*M_T-P*Q)/M.

This coefficient is a nonidentity on the independent
exterior mass field. Hence d+c=0, since I is a
nonzero constant. All auxiliary products are
regular (absolute z depths at least d and w at
least c).

Both N-to-T and p-q edges are below the contact
baselines since their depths are (d,c). The only
potential maximal edges at N are N-p and N-q.
Its fixed A would require both if either, but
then the N-p edge in its z force has w depth
2*s-d>c while the other maximal edge N-q has
w depth c; all other N forces have smaller
weights at w depth c. The right side is lower
by s+(2*s-d)+d=3*s>0. This contradicts a unique
dominant term. Thus N has no maximal edge.

The p and q fixed A equations rule out an on-site
maximum at either (sole T term). Offsite a
maximum gives V=0 and V'=0: in the derivative
force at p the lower N-p and p-q terms have
z depth d<a; in the derivative force at q
they have w depth c<b. The respective force
right sides have lower order by 3*s>0, using
the offsite order s=(a+c)/2 or s=(d+b)/2.
This excludes the double alignment case.

### A single alignment in the opposite-contact model

By interchanging columns and p,q suppose N aligns
with p in w but does not align with q in z.
Write d for N's relative z depth and c for the
common relative w depth of N and p. At scale c
the relative w sites of N and p are the same u,
and q and T are at zero. The absolute coarse
w sites of N,p and of q,T are respectively

    (M-P-L)*u/M,    -(P+L)*u/M,

both nonzero (P=m_p,L=m_N). The only possible
maximal ordinary edge incident at N is N-p:
the N-T baseline is below p's baseline, and
the nonaligned N-q edge is below q's baseline.
If N-p is maximal, its fixed A forces a maximal
N auxiliary. Its w force, dividing by the common
leading z difference to p, gives the ratio
z_N/(z_N-z_C)=-2 because the other N terms are
lower and their z depths at most d by nonalignment.
Therefore absolute z_N has depth d, and N-p
has w depth 2*s-d>c. In the z force this edge
is now uniquely dominant; every other N edge
has w depth c and lower weight, and the right
side is lower by 3*s>0. Contradiction.

So N-p is lower and the N auxiliary is below s.
The N equation also controls any amplification of
N-p in p's z force: after multiplying the N z
force by a factor of primary valuation s+c, the
right side vanishes because the N auxiliary is
lower and v_0(w_N)=c; all other N terms vanish
since they have lower weights at denominator
w depth c. Consequently the N-p term itself
vanishes on this scale even if its denominator
is unusually deep.

If p had a maximal T edge and a maximal auxiliary,
its A and the leading z force would now give
w_p/(w_p-w_C)=-2, contrary to (M-P-L)/M.
Without that auxiliary an onsite p could have
only one maximal edge, impossible by A. An
offsite p has V=V'=0 using the fixed A and its
w force with denominator depth a: the N-p and
p-q terms are lower with smaller z depth, and
its force right side is lower by 3*s because
v_0(w_p)=c. Thus p is not maximal.

Only q can then be maximal. Its exterior
pair edges are lower with denominator depths
at most the T edge depths, by nonalignment.
If its auxiliary is below s, either it is
onsite with a unique maximal T edge (impossible
by A), or it is offsite with V=0. In the
latter case the derivative force at w depth b
has lower right side: its lower auxiliary
and absolute w depth c give s+v_0(z_q)+c>0,
and b>c. Hence also V'=0, impossible.
If its auxiliary is maximal, the comparison
of its A and w force gives the leading ratio
z_q/(z_q-z_C)=-2. Write alpha=-s-c<a, the
absolute z depth now shared by q and the
triangle centroid. The T labels and p have
the same leading z coefficient at alpha as
the centroid. Since the N auxiliary is lower
and its w depth is c, its z depth is greater
than alpha. But the q coefficient is (2/3)
times that of the centroid, so the leading
z centre sum is (M_T+P+(2/3)*m_q) times a
nonzero coefficient, impossible.

Thus the two opposite contacts and one doubly
separated label cannot support a positive exterior
extremum, regardless of which alignments occur.

## Aligned same-orientation contacts beside one separated label

Keep p,q resolving z and N doubly separated. The leading
N-relative z depth is d<a; every other label has the
same nonzero absolute z site Z_0 at depth d, since N is
the unique z outlier. An aligned pair here is N with a
contact at the same leading relative w site, with their
mutual w depth strictly greater than that coarse depth.

If both contacts align with N, write c for their common
coarse w depth. At that scale p,q,N lie at one site and
T at another, so N's absolute w site is nonzero. The
identity I=sum m_i(z_i-z_C)w_i has one leading term
from N at order d+c, while every other term has order at
least a+c>d+c. Thus d+c=0 and all auxiliaries are
regular. The only possible maximal ordinary N edges
are N-p,N-q, since its T edges are below the contact
baseline. If one is maximal then both by A_N; their
w depths must then agree (both z depths are d), so the
mutual p-q w depth is at least that and its z depth
is greater than d. This gives a stronger edge, impossible.
The mutual p-q edge has w depth >c and z depth >=a,
so s>(a+c)/2. Each contact has at most one T candidate
at s; the two A equations therefore require the mutual
edge and both T edges to be maximal. If the T anchors
coincide their z depths 2*s-c force a stronger mutual
edge. If distinct, either selected anchor term has a
unique deeper z denominator than the other forces on
its exterior label, and the w-force right side is
lower by 3*s>0. Both alternatives are impossible.

Now suppose only N-p aligns, at relative w depth c_p=e;
the N-q w difference is the minimum of those relative
depths. The only possible maximal N ordinary edge is
N-p. If it is maximal then A_N requires its auxiliary
also to be maximal, and comparison with the w force
(normalized in the z depth d; all other N edges have
lower weights and the same z depth d) gives
z_N/(z_N-z_C)=-2. This contradicts the unique-outlier
z centre ratio (M-m_N)/M. Thus no N edge is maximal.
Its z-force equation can be used to control the lower
but potentially amplified N-p term: if s+d+c_p>0,
scale that force by the maximum normalization times
a w factor of depth c_p. The N right side vanishes
because its absolute z depth is d, and all remaining
terms vanish since they have lower weights and w
depth at most c_p (N-q is nonaligned). Hence N-p
itself vanishes at this scale, also in p's z force.

Write c_0=min(c_p,c_q). If c_q<c_p then q is the
unique shallow w label at c_0, so N has nonzero
absolute w site at that scale, and the single leading
N term in I gives d+c_0=0. If c_q>c_p, the fixed
aligned cohort N,p is the only shallow w site at c_0,
giving the same conclusion. If c_q=c_p=c and N has
nonzero absolute w site at c, the single leading
inertia term again gives d+c=0. All these cases have
s+d+c_0>0. Otherwise c_q=c_p=c, N and p have
absolute w site zero at c, and q has a nonzero site
by nonalignment. If d+c>=0 the same strict inequality
holds; if d+c<0, q's auxiliary forces s>=-(d+c).
Under strict inequality we again have s+d+c_0>0.

In all these lower-auxiliary regimes, the two-label
argument of the nonaligned section now applies with
the proved control of the amplified N-p term: the
N contributions to the w forces are lower with z
depth d<a, and the right sides are lower from
s+d+c_0>0 and a>d. In particular the unequal-depth
offsite derivative is obtained by summing within its
fine z subclass, not by dropping an amplified
internal force. This leaves only c_q=c_p=c, N and p
at absolute w site zero, and s=-(d+c)>0.

At that order put W for the nonzero triangle absolute
w site, u,v for the relative p,q sites, and P,Q,C
for masses of p,q and triangle total. Relative w
centre with the zero N site gives, after W=1
normalization, u=-1 and v=-(C+Q)/Q. The p auxiliary
is lower, while q's is maximal. At q no N force
is amplified by nonalignment. If K, the p-q weight,
were lower, the q auxiliary and A would require
(W+v)/v=-2 by the q z force, whereas the ratio
is C/(C+Q). Thus K is maximal. If s>(a+c)/2, p's
fixed A requires a single maximal T anchor with
weight X=-K. The p-q z depth then equals the
anchor z depth 2*s-c>a, forcing q onto the
same T site. At p the leading w force gives
equality of its two scaled z differences, since
X=-K and the right side is lower; q and the anchor
would coincide at the selected depth. This is
impossible.

Finally suppose s=(a+c)/2. Both offsite z locations
x,y are distinct (any coincidence would give a
stronger edge), and the w-force right sides are
lower by 3*s. Put U=X/K=-1 and V=Y/K with Y the
summed q-to-T weights. The q z force and A give

    K/(Z_0*W)=-(C/2)*(2+3*C/Q),
    V=-1-1/(2+3*C/Q).

Thus U,V and the normalized u,v are independent
of the free mass P. With Delta=x-y, and signed
potentials F_p,F_q on the fixed T shape, the two
metric and derivative equations of the previous
offsite boundary argument hold:
F_p^2*Delta=Q^2*U^2*u/(u-v)=-Q^3/C,
F_q^2*Delta=P^2*V^2*v/(u-v), and the same finite
nonzero logarithmic derivative products
2*U*(F_p'/F_p)*Delta=1,
2*V*(F_q'/F_q)*Delta=-1.
Here the N-p term that can be amplified in the
z force is not used; X=-K came from the fixed A,
and both derivative forces have N denominators
of the shallower z depth d. At P=0 the valuation
contradiction is exactly as in the nonaligned
offsite argument: finite nonzero Delta forces
a zero with divergent logarithmic derivative,
zero Delta forces both sites to the same T pole
and prevents F_q^2*Delta from tending to zero,
and divergent Delta forces the signed sum of
T masses squared to equal -Q^3/C, a nonidentity.
This closes single alignment.

Hence all tertiary exterior contact patterns
with exactly one doubly separated label have
been excluded at generic triangle-resonant masses.
The remaining pattern has two doubly separated
labels and one contact, with the uniquely shallow
contact case treated earlier.

## Completion of the secondary exterior-zero test: two separated labels

Keep sole z-contact p of relative w depth c<b, and separated
labels A,B with relative depths (d_i,e_i), where d_i<a,e_i<b.
Use d=min(d_A,d_B), e=min(c,e_A,e_B), and t=-(d+e).
Let s>0 be the maximum exterior ordinary order. Absolute
z,w depths are at least d,e. Write Z_i,W_i for absolute
sites at these depths and Z_C,W_C for the corresponding
T sites. Relative sites will be indicated explicitly.
Masses are denoted P,A_m,B_m,C_m, with C_m the T total.
Every exterior auxiliary order is at most s by its
fixed gradient. In this argument a balance at a selected
depth means a normalized force sum, not a claim that each
discarded term separately vanishes before taking any
necessary subclass sum.

### Below the auxiliary threshold

If s<t, fixed exterior gradients imply Z_j W_j=0 for
every exterior label. Since d+e<0, inertia implies
Z_C W_C=0 as well, because all T bodies have those common
sites. Suppose Z_C=0. Centre of mass forces both separated
z sites to be nonzero and opposite in mass-weighted sum
(the other z sites are zero), so both their W sites are
zero. Then W_C is nonzero: otherwise only p could have a
nonzero W site, which is incompatible with the w centre
and the existence of an outlier at scale e. Thus c=e, and
the w centre gives W_p=-C_m W_C/P, nonzero. The A/B w
sites are mutually aligned and distinct from p and T. All
their T edges and p bridges have order (d+e)/2<0.
If their mutual edge is maximal, the fixed gradients and
their w-force equations at z depth d give the leading
ratio Z_A/(Z_A-Z_B)=-2: no other term at these labels
can be maximal or have a deeper z denominator. This
contradicts Z_A/(Z_A-Z_B)=B_m/(A_m+B_m). If that
mutual edge is not maximal, only p can be maximal. At
its site the denominator comparisons allow the isolated
contact equations; an auxiliary tie would require
W_p/(W_p-W_C)=-2 rather than C_m/(C_m+P).
Without a tie, an onsite maximum is a sole term and
an offsite maximum gives V=V'=0 (v_0(w_p)=c).
Both are impossible.

Alternatively, suppose W_C=0 and Z_C!=0. Then p has
W_p=0. Only the separated labels could supply a nonzero
w site, so the centre condition forces both to be nonzero.
Both their z sites would be zero by their gradient bounds,
contradicting the z centre since all other z sites equal
the nonzero Z_C. This proves the strict lower case.

### No maximal contact-to-separated edge at or above threshold

For s>=t, an exterior edge p-i (i=A,B) can attain s only
by coarse alignment in w, since otherwise its z depth is
d_i<a and its w depth is at most c, below the p-to-T
baseline. Its actual w depth beta is then >c. Its w coarse
class at beta contains only exterior labels and no origin:
p and any aligned label share a relative w site separated
from T at depth c; an origin in that coarse class can be
ignored by using the original z-force right sides,
which vanish in the normalized balance since
s+beta+d>s+e+d>=0. Thus the ordinary w subclass
and depth balances hold there. One edge at beta cannot
balance; two force a third stronger edge by the same
three-vertex subclass/ultrametric argument used above
(the two equal-weight edges have the same z depth).
The only possible case is therefore all three exterior
edges selected at the same beta and same z depth.
In particular both separated labels have d_i=d, their
relative w sites align with p at c=e, and their T edges
are all below s.

For s>t all auxiliary terms are lower, and the two
separated gradient balances and total triangle weight
sum force the separated mutual weight zero. At s=t
the leading absolute w coefficient is common and
nonzero for all three exterior labels; write u for
their relative site from T. Inertia at d+c reads
u*sum_(j exterior) m_j Z_j=0 (use the global z centre
to subtract the common T w site). Hence Z_C=0,
and Z_p=0 at scale d. The maximal auxiliary coefficients
at A,B sum to zero, irrespective of which are zero,
since their mass-weighted z sites sum to zero and
they have common w site. Again the two fixed-gradient
rows and the exterior triangle weight sum force the
mutual A-B weight zero, contradiction.
So no maximal p-A or p-B edge exists.

### Above threshold

If s>t all auxiliaries are below s. Any maximum at
p must be offsite, since only T edges can be maximal
and an onsite edge is unique. Its A and w-force
equations give V=V'=0, since all p-to-separated z
denominators have depth smaller than a and the w
right side has normalized order at least s+a+e>0.
So no maximal edge touches p. The remaining depth
graph is the signed contraction of the three T
vertices to C with the two independent separated
labels. Their exact force equations give all
exterior-only subclass balances. In the w column,
include p when it belongs to such a subclass:
this cancels any amplified discarded aligned edge.
The crossing p-to-T terms can be represented using
their common leading w difference to C and have
weights below s; their errors are harmless after
the subclass scaling. In the z column p-to-separated
differences have exactly the same leading values
as the corresponding C-to-separated differences,
so no amplification can be lost by omitting p from
a subclass not containing C. All normalized force
right sides vanish by s+d+e>0. At most one missing
subclass per coarse class (the one containing C)
is recovered by antisymmetry; the ordinary cycle
contradiction of the contraction argument applies.

### At threshold: the contact cannot be maximal

Now s=t>0. A maximal onsite p-to-T edge would
have z depth alpha=2*s-c>a, be unique there, and
dominate its w-force strictly, since p-to-separated
z denominators have depth <a and the right side
has order at least s+alpha+e>s+a+e=a-d>0 after
scaling. Thus p can only be maximal offsite with
s=(a+c)/2. At such a maximum A and the derivative
force exclude a lower auxiliary by V=V'=0
(the same strict right-side bound at depth a).
So p would have a maximal auxiliary, forcing
Z_C=Z_p!=0 and W_p!=0 at d,e.

If c>e, sum the z forces of p and any separated
label aligned with it in w. There can be at most
one such separated label, since some relative
w site has depth e<c. All rhs terms have
normalized positive order s+c+d>0. The aligned
pair term cancels. Its aligned separated label's
T terms are below s because d_i<a and w depth
c, while any edge to the remaining shallower
label has w depth <c and disappears. Thus the
only leading contribution is the p-to-T sum, which
would vanish, contrary to the maximal p auxiliary.
Hence c=e. Write u for p's nonzero relative
w site, so W_p=W_C+u. Now s=(a+e)/2=-d-e;
any separated mutual edge of w depth e that
attains s must have z depth a>d.

With no separated label aligned with p in w,
its z-force and A equations give W_C=-3u.
At least one separated label must have a
nonzero relative w site at e by the w centre
condition (p alone could not yield this ratio).
If exactly one, say A, that site v differs from u.
The A-to-T terms are below s (depths d_A,e)
and its only possible maximal ordinary edge is
A-B at w depth e. If A's auxiliary were maximal
then that edge is maximal and the z-force and A
comparison gives W_A/(v-0)=-2, i.e. W_C=-3v,
contrary to nonalignment. So its auxiliary is
lower. Its absolute w site is nonzero from the
centre equation with B at relative zero:
A_m*v=(3*M-P)*u and hence W_C+v!=0.
Thus Z_A=0. Scaled inertia is
P*Z_C*u+A_m*Z_A*v=0 (the B relative w
site is zero), a contradiction.

If instead both separated labels have nonzero
relative w sites v,w different from u, their
T terms are both below s. If v!=w and their
mutual edge were maximal, both aux would tie
and their two z force ratios would require
W_A=-2*(v-w) and W_B=-2*(w-v), contradicting
W_A-W_B=v-w. If v=w the mutual edge has
deeper w depth and would be unique dominant in
that coarse exterior class, hence cannot be
maximal by the corresponding force balance.
Thus both auxiliaries are lower. Scaled
inertia is P*Z_C*u+A_m*Z_A*v+B_m*Z_B*w=0,
where either Z_A=0 or W_C+v=0 and either
Z_B=0 or W_C+w=0. In the zero-w cases their
relative site equals -W_C=3u, so this identity
can also be written
P*Z_C*u - W_C*(A_m Z_A+B_m Z_B)=0.
The z centre equation gives
A_m Z_A+B_m Z_B=-(C_m+P) Z_C.
Substitution demands P=3*(C_m+P),
a nonidentity. This rules out no alignment.

If both separated labels align with p at u,
sum all three z forces at depth e, where
internal exterior terms cancel and the
T weights from the separated labels are
below s. The only leading term is X/u,
with X the p-to-T coefficient sum. The
right side is -C_m*Z_C by centre of mass.
Since A_p gives X=-P*Z_C*(W_C+u)/2 and
W_C+u=C_m*u/M, this would require P=2*M,
impossible.

Finally suppose exactly A aligns with p at u.
If the remaining B has relative w site zero at
e, sum p and A z forces at e. Their
maximal coefficients crossing to the other
coarse site have w difference u; all
A-to-T terms are below. Their fixed A
identities give
(P*Z_C+A_m*Z_A)*(W_C+3*u)=0.
Here W_C=-(P+A_m)*u/M, so the
subtotal must vanish and Z_A is nonzero.
Its auxiliary (at the same nonzero
absolute w site as p) is maximal, forcing
A-B maximal. Since that edge has w
depth e its z depth is a>d, and
Z_B=Z_A. The full z centre implies
B_m*Z_A=-C_m*Z_C, while the subtotal
gives A_m*Z_A=-P*Z_C. These require
B_m*P=A_m*C_m, a nonidentity.

If B instead has nonzero relative w site
v!=u at e, neither separated label has a
maximal T edge. If A-B is maximal, its z
depth is a>d so Z_A=Z_B=Z!=0, the
nonzero value being required by A's
fixed gradient. B's z force gives
W_C+v=-2*(v-u); thus W_C+u=3*(u-v).
The fixed gradients on A and B also give
A_m*(W_C+u)=B_m*(W_C+v). This requires
3*A_m=2*B_m, another nonidentity.
If A-B is lower, both auxiliaries are
lower and Z_A=0. Sum the p and A z
forces to obtain W_C=-3u. Should B's
absolute w site be zero, its relative
site v=3u would make the w centre
coefficient -3*M+P+A_m+3*B_m nonzero.
Thus B absolute w site is nonzero,
Z_B=0, and the z centre equation
contradicts Z_C!=0. This completes the
exclusion of a maximal contact at s=t.

### At threshold: contracting the remaining maximizers

All maximal edges now belong to the signed contraction
with vertices C,A,B, possibly with auxiliary edges at A
and B. Include an origin vertex for those auxiliary
forces. If a selected coordinate depth is greater than
its primary minimum (d in z, e in w), the rhs of the
original force sums vanishes by strict inequality
s+depth+opposite_minimum>0, so no origin is needed in
that column at that depth. At the minimum use the full
force sums with origin; auxiliaries at all other depths
cannot be selected. As above, include p in the relevant
w subclasses to cancel internal lower aligned terms.
For an exterior-only subclass this does not add a
leading term: p's edges and auxiliary are all lower,
and its T w denominators share the leading centroid
difference. In z omit p as before. Thus at all
deeper primary depths the needed sums (including
subclass balances) hold, with at most the centroid
subclass inferred by antisymmetry. At a primary minimum,
the only possible missing depth sum is at the full
depth where C and origin lie in distinct subclasses
of the same coarse class: that depth must be the
full valuation of the corresponding C-to-origin
coordinate difference. If the leading C coordinate at
the minimum is zero, even this exception does not
occur, since origin and C share the refined subclass
throughout that primary level.

If Z_C=0 or W_C=0, at least one column is therefore
complete at every composite depth. Its total selected
sum is zero, giving the other column's at most one
missing depth sum. This is enough for a depth
circulation, auxiliary parity removal, and the
ordinary third-side contradiction on C,A,B, as above.

If both leading C sites are nonzero, p's lower
auxiliary implies W_p=0 at scale e. Every maximal
ordinary contracted edge has coordinate depth sum
2*s rather than d+e=-s, so at least one coordinate
depth is strictly above its primary minimum.
Consider all ordinary maximal edges of that primary
depth in the corresponding column. There are at
most three ordinary edges in total in the effective
triangle C,A,B (the signed coefficients on its two
contracted edges are nonzero generic units).
At that deeper depth the subclass sums hold.
One edge cannot balance; if just two share that
depth, the two nonshared endpoints must be in the
same finer subclass. Their other coordinate
difference has depth at least the common other
depth 2*s-minus-that-depth. The third edge is
then strictly stronger, impossible. Thus all three
ordinary edges share that pair of depths. If their
z depth is greater than d, both separated
absolute z sites equal Z_C; so do p and all
T labels. The z centre condition contradicts
Z_C!=0. If instead their w depth is greater
than e, both separated absolute w sites equal
W_C, as do all T labels. The only other label
p has W_p=0, again contradicting the centre.
This excludes any maximal ordinary edge in the
last branch. Without an ordinary edge there
cannot be a maximal auxiliary by A at either
separated label. The threshold is closed.

## Consequence for the pure triangle mass divisor

Together with the distinct contact-depth, orientation, and
separation cases above, this proves the secondary
exterior-zero exclusion at generic masses of the pure
triangle resonance, conditional on the preceding
positive-order strongest-pole classification. No pole on
the complete normalized curve can have a zero of an
exterior distance: any such zero has positive maximum
weight order, hence by that classification gives the
same pure T pole, where the exterior test now excludes
it. Each exterior distance is a meromorphic function
without zeros on the complete curve and therefore is
constant. In particular take two exterior labels as
fixed distance anchors. Their mutual distance is
nonzero, and the distances from each other body to both
anchors are constant. For real physical points this
specifies each body up to at most two choices after
translation and rotation, contradicting a
positive-dimensional physical fibre arc. Thus the
generic vertical physical mass divisor cannot have a
pure triangle strongest pole. The argument does not
exclude other vertical mass divisors, exceptional
subsets of this one, or all-positive-mass six-body
finiteness, and all parts remain author arguments
pending independent audit.
