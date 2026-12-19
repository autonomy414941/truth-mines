# Initial sourced triangle divisor reduction

The next remaining low-support mixed detector is a literal
ordinary triangle with two adjacent auxiliary vertices.
Earlier shape reductions leave the overlapping sourced pair,
of origin O and far labels A,B. In unnormalized positive
masses write a=m_A,b=m_B and S=a+b. Its necessary surface is
m_O=(a*b)^(3/2)/S^2. The other three labels are free over
this surface at a generic vertical divisor point.

Normalize the AB residue to U and the OA residue to -theta*U.
The usual cube magnitude relation gives theta=a/S, and the
auxiliary z moment fixes the far z ratio b to -a. The
degree plus auxiliary row formula therefore gives the
mass-gradient direction

    N/U=(-1, (3*b-a)/(2*S), (3*a-b)/(2*S))

on O,A,B, with the other three entries zero. This agrees
with the log-mass conormal obtained by differentiating the
displayed mass formula. The exceptional equalities a=3*b
or b=3*a where support drops are proper subloci, not part
of the generic detector.

No source-free triangle pole is compatible with this surface:
a different triangle involves a free mass and the same
triple's source-free equation is generically distinct
(the two origin formulas coincide only for a=b).
No auxiliary product-equality detector is compatible
because it has at least four active masses, including
a freely variable constituent. Pure K4 with nonzero
normal has four entries in the noncollinear rank-one
case; in the collinear case its real quartic mass locus
also has all triple mass projections dominant and does
not contain this sourced triangle hypersurface. A direct
algebraic check is that the sourced equation after
squaring is m_O^2*(a+b)^4-a^3*b^3=0, irreducible in
the unnormalized variables by parity of the valuations
of a and b in its quadratic root formula, and its
degree six prevents containment in a quartic.
Zero-normal pure K4 is impossible at positive masses
by the separate calculation; pure five/six-clique
exclusions already apply.

For single ordinary triangles with an adjacent auxiliary
group, the previously derived shape/support logic for
the pure triangle locus mostly needs only a support of
size three and one free omitted mass. Disjoint parts of
O3+A2 require the unrelated auxiliary product equality;
the overlapping pair on O,A,B is compatible and is the
original detector. For O3+A3 with origin, two far labels
and an extra aux label E, the origin and E entries of
the leading normal are nonzero. To have exactly three
entries requires one far label to be omitted and therefore
freely variable. If B is omitted, the equation
m_O^2=m_B^2*x^4/27 with x=m_B/(m_A+m_E+m_B)
is nonconstant in m_B; if A is omitted, the theta ratio
from N_A=0 remains bounded as m_A tends to infinity
whereas theta^3=m_O^2/(m_B^2*x) diverges. Neither is
an identity. In one w class, O3+A4 has two aux-only
nonzero entries plus the origin, so both far entries
would have to vanish, giving contradictory inequalities
for theta on opposite sides of x. A separate auxiliary
pair contributes opposite equal entries, incompatible
with any three-entry conormal with total sum zero.
The analogous O3+A5 support obstruction holds with
an origin, and without an origin the exterior aux pair
is again excluded. For O3+A6 the 4+2 split gives that pair;
in the 3+3 split the outside aux-only trio has support
O,A,B. Its leading z rows are proportional to
N_i/m_i, which are generically nonzero and distinct
on the sourced surface (e.g. take a=2,b=1). They
must be the three occupied z rows of the ordinary
triangle. Its barycentre condition then constrains
three freely variable masses outside the support.
Thus these single-ordinary-triangle mixed partners
cannot coexist except for the original O3+A2.

This does not yet exclude the sourced triangle detector.
One must compare multiple ordinary groups and sourced K4
partners with this mass surface, and then obtain a global
curve obstruction (the exterior-zero argument at a pure
triangle pole cannot be used without accounting for the
leading auxiliary offset). No independent review claimed.

## New mixed-partner checks

The source equation m_O^2*(a+b)^4-a^3*b^3=0 is irreducible
over the other coordinates: it is primitive and quadratic
in m_O with a nonsquare ratio on the right. As a polynomial
in either far mass it therefore has irreducible degree four
over the remaining mass function field. In particular
m_D^2 on this surface cannot generate a degree-three
extension of the field of the other masses, regardless
of whether D is the origin, a far label, or a free mass.
This supplies the algebraic nonidentity for the cubic
extension branches in O3--A4--O3 and O3--A5--O3;
the irreducible six-label cubic in the former cannot
contain the sourced three-label locus either.

The O3--A3--O3 both-touch L has a different issue:
its three-mass condition can equal the current source
equation, so it cannot be excluded by comparing mass
hypersurfaces. In the notation of the original correction
(case with sixth label z coefficient zero), that condition
involves X,V,Z with X in the sourced origin role. Thus
generic support would have to be exactly X,V,Z. But U
is the other triangle's ordinary origin (not auxiliary),
and its degree contribution is minus the nonzero
opposite edge residue. It lies outside the asserted
support and has no other contribution, contradiction.
Exchange columns if the sixth w coefficient is zero.
One-touch/inactive cases have a source-free triangle and
should be treated by that obstruction, not by the
three-mass equation above.

The sourced K4+A3,A4 and the remaining O3--A6--O3 and
split-ordinary A6 tests have exact witnesses in
verify-interior-sourced-triangle-partners.py. At each
finite-field specialization use a=x^2,b=y^2,
m_O=(x*y)^3/(a+b)^2 and the displayed sourced conormal,
with unused masses free. The parameter is rational
with nonzero denominators at the witnesses and is
liftable. The replay verifies the three possible
origin placements for K4+A3 (with zero-normal
centroid quotient tests as well), all 18 support/role
choices for K4+A4, 30 for O3--A6--O3, and 3 for
split triangles with six auxiliaries. For the last
case each of the two triangle normal sums is zero;
with three nonzero entries they must all occur in
one triangle, and the other has zero normal. The
finite-field tests are the two- and three-shared-z-row
conditions used for the pure-triangle divisor, with
the sourced conormal substituted instead.

For the K4+A3 replay the subdivision by the sourced
origin role is necessary: the three degree-42
resultants after removing H^9 are not always
coprime without a further boundary factor.
If the K4 origin is the same as the sourced triangle
origin, put its two supported far labels at the
first two far sites and the unsupported one at r.
At r=0 the unsupported label collides with the
origin. The three sourced triangle weights,
extended by zero on the fourth label, satisfy the
cleared force equations and give a common p root.
The correct sourced triangle scale is enforced by
the same L/D moment (the extra z and normal entries
are zero). Thus r divides each resultant, a
forbidden boundary. When the K4 origin is one
of the sourced far labels the full reduced
resultants are already coprime. When the K4 origin
is the unsupported label, place the true sourced
origin at t. At t=0 extend the original sourced
triangle weights by zero at the unsupported
label as before. Substituting p=t*x makes all
three incident numerators at the unsupported
origin divisible by t and makes the other
force rows divisible by t after setting t=0,
since the remaining three weights at t=0 are
independent of x and equal the source triangle's
weights. Thus the origin row has t^3, each
other row has t, and cubic resultant scaling
by t^9 leaves a universal t^3 factor. In all
three cases the first reduced resultant attains
its full degree (41,42,39 respectively) after
these removals, and the remaining gcd is one.
These factors describe collisions excluded
from the admissible K4 model, not new partner
solutions.

The source relation is allowed, not automatically
a contradiction, in any other geometry that
contains the same sourced opposite pair. In
particular some older exclusions of disconnected
paths and two-neighbor/split branches assumed a
sourced three-mass condition different from the
initial detector. To complete the partner
classification those branches must be re-audited
with this exception retained; the computations
here do not certify that enumeration.

## Weak exterior geometry at a sourced opposite-pair pole

Normalize the two internal coordinate depths to gamma>0 by
the rotation gauge. The three sourced labels have distinct z
sites at gamma (two far nonzero sites and O at zero), and
common nonzero absolute w site at depth -2*gamma, while
their w differences have depth gamma. Only the two far
auxiliary weights and three ordinary triangle edges attain
gamma. All other ordinary edges involving an exterior
label, and all exterior auxiliaries, have orders strictly
less than gamma. Let s>0, strictly less than gamma, be
the maximum order of an exterior ordinary edge. The
outside A values are constant on the putative curve, so
every exterior auxiliary order is at most s.

If an exterior label has absolute w depth <=-2*gamma,
then its absolute z depth is >=-s-v(w)>gamma. This
also applies whenever it shares the sourced w site.
Any maximal exterior-to-source ordinary edge must have
z depth greater than gamma, and for each exterior label
there is at most one such possible source neighbor.
Indeed if its relative w difference from the sourced
centroid has depth <=-2*gamma, a positive ordinary order
requires z depth >=2*s+2*gamma>gamma. If its relative
w difference is deeper than -2*gamma, it shares the
sourced w site, has z depth >gamma, and must have
relative w depth <gamma (otherwise its O-edge already
attains at least gamma). Its w differences to all
three source labels have that same relative depth,
and the z depth to O is strictly greater than the
two z depths to the far labels, so those two edges
cannot be maximal.

There is also no maximal exterior pair edge with
z depth alpha<=gamma. If there were, its w depth
beta=2*s-alpha would exceed -2*gamma. Both endpoints
would have absolute w depth greater than -2*gamma:
otherwise both would share the same shallower absolute
w site and both have z depth greater than gamma, a
contradiction to alpha. The third exterior label has
absolute w depth at most -2*gamma, since otherwise
the three sourced w sites alone could not balance
the w centre. All w denominators to the third
exterior or sourced labels are thus shallower than
beta, and the mutual maximal term uniquely dominates
the z-force left side at each endpoint. Hence each
endpoint z depth equals -s-beta=alpha-3*s<alpha;
their absolute z leading coefficients there agree.
The differences in z from either endpoint to the
third exterior or any of the sourced labels now
have exactly that shallow depth (those other z
depths are at least gamma). Combined with their
shallower w denominators, these other ordinary
weights all have order lower than s. The fixed
gradient equality forces a maximal auxiliary at
each endpoint, hence both absolute w depths are
beta. Combining each fixed gradient with its
z force now gives the ratios
w_i/(w_i-w_j)=-2 and w_j/(w_j-w_i)=-2 on the
leading sites, which cannot both hold.

Consequently all selected exterior ordinary z depths
are strictly greater than gamma. In w every selected
edge into the source has depth <gamma, so the sourced
labels share its fine subclass; at depths >=gamma a
coarse class meeting an exterior label cannot meet
the source (a w-close exterior there would have
z>gamma and a forbidden strongest O-edge). The
exterior selected-depth graph can therefore be
formed from the exterior equations with the three
source labels and the coordinate origin regarded
as missing equations. In z each selected coarse
class contains at most one source label, and only
O can share a selected coarse class with the origin
(the far sites at gamma are nonzero). In w all source
labels in a relevant coarse class share the same
fine subclass, and their common absolute w depth is
-2*gamma. Consequently in each column the sole
possible missing depth sum is at the full depth
separating source and origin within a common coarse
class: in z that of z_O, and in w that of the
common leading source-to-origin difference. This
argument does not discard a term inside a subclass
with one missing label: all full equations are used
only on subclasses containing no missing label and
the remaining balance is inferred by antisymmetry
when precisely one subclass is missing. If both
columns have exceptional depths the total-sum
repair used in the pure pole arguments does not
yet apply. This is a concrete remaining obstacle,
in addition to the partner cases above.

### Completing the weak exterior depth argument

The preceding at-most-one missing depth sum in each column
suffices. Choose the composite valuation using independent
mass coordinates for the three exterior labels, and zero
secondary mass valuations on S. If the z source-to-origin
exceptional depth has finite primary value l_0=v_0(z_O),
order the exterior mass coordinates so that labels with
absolute z depth at most l_0 come before labels with
absolute z depth greater than l_0. This is a choice from
primary data, made before selecting weights. If that
exception does not exist the choice is immaterial.

After omitting the five internal/source strongest weights,
form the exterior depth graph from maximal exterior
ordinary and auxiliary weights in this composite valuation.
All selected coefficients are nonzero. The normalized fixed
A_i identities for exterior i give

    sum_(selected exterior ordinary edges at i) u_e
      - (selected auxiliary coefficient at i)/2 = 0.   (A)

Only the two possible exceptional depth vertices described
above may lack the force depth sum. There is no simple
cycle in the graph. As in Liu--Liu's cycle lemma, the
alternating primary relation balances ordinary and auxiliary
counts separately (ordinary depth sums are 2*s, auxiliary
sums -s). The next mass coordinates rule out every auxiliary
edge on a simple cycle by parity, since each corresponds
to a distinct exterior mass. For an ordinary cycle, select
the least free label and project through that mass
coordinate. The two opposite occurrences of that label
have equal projected z and w depths. The ultrametric
third-side bound then makes the third side strictly
stronger than the exterior maximum. The side can be
tested here because at most one selected edge at the
label touches S, so the third-side edge is exterior.

Thus the graph is a forest. A leaf at a balanced depth
is impossible by nonzero selected weight, so if the graph
is nonempty it consists of a single path with the two
exceptional vertices as its ends (otherwise summing the
depth rows gives an immediate contradiction). All its
residues, normalized by one nonzero residue, are then
alternating +1 and -1. In (A) an auxiliary contribution
would be an odd half-integer, while its ordinary sum is
an integer. Hence there is no selected auxiliary edge.
The path is ordinary and connects a z depth to a w
depth, so its number of edges is odd. All its primary
depth pairs coincide, since along an ordinary path
the sum of the two primary depths is always 2*s.
The depths are l_0 and -2*gamma, hence
l_0=2*gamma+2*s>gamma.

Consider now the selected ordinary graph on *actual
labels*, not depth vertices. Each exterior vertex has
even degree by (A), with at most one source neighbour.
There are at most three exterior vertices. If no
exterior pair edge occurs there is no selected edge.
If one occurs, both of its endpoints must also be
attached to a source vertex, and the remaining
exterior label cannot have a selected edge. The two
anchors are the same because both anchor differences
and the exterior difference have z depth l_0>gamma.
If there are two exterior pair edges, the shared
vertex has degree two with no anchor, the other
two need one anchor apiece, and the total selected
edge count is four, not odd. Three exterior pair
edges require no anchors by evenness, and the three
degree sums on the exterior triangle force all
three weights zero in characteristic zero. Hence
the only candidate is the ordinary triangle of two
exterior labels and one source anchor.

The two exterior vertices of that triangle have
different primary z sites at depth l_0, so at most
one can have absolute z depth >l_0. By the ordering
chosen above the least exterior label j of the
triangle has absolute z depth <=l_0. It shares
neither the origin's primary fine subclass nor any
source fine subclass at l_0 (its selected anchor
difference has depth exactly l_0, and the other
source sites differ at gamma). At each full depth
of its two selected incident edges its z subclass
therefore balances without a missing equation.
If their full z depths differed, a single
selected edge would be unbalanced at the greater
one. Thus the two full z depths agree. On
projecting through the mass coordinate of j,
the two other masses have valuation zero.
The ordinary weight-depth equations then give
equality of the projected w depths as well.
The same ultrametric third-side bound as above
makes their third side, which is exterior,
strictly stronger than the maximum. This last
contradiction disposes of the path.

Consequently no exterior distance can vanish at a
pole whose strongest terms are exactly the original
sourced opposite-pair triangle. If the strongest
partner classification can establish that these
are the only positive-order strongest poles on
the generic sourced mass surface, all exterior
distances on the complete curve are constant.
Two exterior anchors then rule out the physical
arc as in the pure triangle/K4 cases. Thus the
global bridge is now available conditional on
the remaining finite classification, not on any
claim about poles of distances at maximum order
zero.

### A peeling rule for the residual partner enumeration

A sourced triangle on the same three labels and role
as the detector, with its full opposite auxiliary
pair and no other leading sources changing its
triangle weights, contributes a normal proportional
to the detector's nonzero three-entry normal. This
follows from its own exclusive-column triangle balance,
the far z ratio of its full auxiliary pair, and the
same residue magnitude and phase relations. At a
partner the total normal is on this same line.
Every remaining ordinary triangle or literal K4
touches this sourced triangle in at most one actual
label by the depth geometry. An auxiliary group
outside the peeled pair cannot contain its two
far labels, so the normal contributed by all
remaining groups can meet the detector support
in at most two labels (there is at most one
other ordinary group by the six-label bound).
It follows that their entire normal is zero.
This rule also applies when a path has an adjacent
group at the opposite depth of the pair, if that
column has zero pair source and the sourced
triangle's own weight formulas are unaffected.

For instance, in O3--A2--O6 with matching opposite
pair in the triangle, that auxiliary pair has
one common exclusive leading value and no source
at the O6 end (its mass-weighted opposite
values sum to zero). The O6 end is source-free.
A split pure six-edge end would need source-free
three-mass resonances on its component triples.
A literal K4 end has zero normal by peeling and
is impossible by the universal positive zero-normal
K4 obstruction. This repairs this particular
exception to the previous O3--A2--O6 argument.
For disconnected two-path or split group cases
with the matching pair, the remaining system
must likewise be tested at zero normal, rather
than treating its sourced equality as unrelated.
The enumeration needed to check all such
possibilities has not been marked complete here.
