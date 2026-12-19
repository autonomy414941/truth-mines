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
