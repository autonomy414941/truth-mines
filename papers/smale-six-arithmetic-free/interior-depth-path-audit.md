# Reaudit of the strongest depth path inventory, part I

Author reconstruction. The path and label-budget reductions below
do not assume the fibre has another purely auxiliary pole. The
short O--A--O paths and detached ordinary groups still need the
separate shape-by-shape audit. This is not a codimension-two theorem.

## Universal combinatorics

For an ordinary strongest group the two depths sum to 2 gamma,
for an auxiliary group they sum to -gamma. In the bipartite depth
graph at a vertex there is at most one distinct neighbour of
each type, since their sums are fixed. A simple cycle would
alternate types (two successive same-type groups are identical),
but its alternating signed depth sums cannot cancel. Thus the
graph of distinct groups is a union of paths. Depth balance
and leaf stripping give zero residue sum in every group, so
each group has at least two weights.

An ordinary coarse class without sources needs at least two
edges. If it has two, the subclass equations force a projected
parallel pair and it must use four actual labels: if they
shared an endpoint, the other two endpoints would have
difference strictly deeper than the selected depth in that
column and at least as deep in the other column via the shared
endpoint. A nonzero auxiliary source lies in the origin coarse
class and supplies at least three fine subclass entries (its
total and coordinate-weighted total are both zero). It needs
at least two ordinary edges. In any intersection of ordinary
coarse classes across the two columns the ordinary strongest
edges form a literal clique with distinct rows in each column:
any deeper match would make a stronger ordinary edge.

These facts exclude ordinary size two (no split, wrong clique
count) and size four (a split needs an unsourced pair on four
labels plus at least three other labels). Size five could only
split 2+3 with a sourced pair on three actual vertices and an
outside triangle on the other three. If the other column does
not split, touching the auxiliary source gives all ordinary
labels the same shallower absolute coordinate there, causing
a stronger auxiliary pole at the outside triangle. If both
columns split, their actual components are the same path and
triangle, since no coarse class can split a connected
component. An auxiliary source at depths (a,b-3 gamma) then
has no legal label: the inside path lies in the w origin
class at depth b, and the outside triangle has z absolute
depth less than a. At size above six there is no split
because each coarse class must use at least three labels.
Thus ordinary size is 3 (literal triangle), 6 (literal K4
or split into two triangles), 10, or 15.

Two literal cliques of distinct depth pairs share at most
one vertex (in the column where one is deeper, its coarse
class contains at most one of the other's fine rows). Three
different ordinary triangles on six labels would then have
three different shared vertices, whose three joining z
differences would have three distinct depths, impossible.
A split ordinary six occupies all labels and cannot coexist
with a different clique (which could meet either triangle
at most once). K5 cannot coexist with a different ordinary
group: in the coordinate where that group is deeper, each
edge would need the only exterior label; all edges then
lie in one coarse class and could meet at most one of the
five clique labels. K6 is immediate. Thus a pair of ordinary
groups is two triangles or a triangle and a literal K4.

**Overlap rule.** A clique at (a,b+3 gamma) touching its
auxiliary group (a,b) inherits the nonzero absolute w site
at depth b. All its far rows therefore are auxiliary
labels from that same group (z absolute depth a), and at
most one ordinary row is at the origin. It cannot meet a
different auxiliary group, whose w absolute depth differs.
The same holds exchanging the columns and separately for
either triangle of a split. A terminal auxiliary of size
two or three has a single leading site in its exclusive
column, so its shared column has nonzero origin source
and at least two far sources. This endpoint fact is not
automatically assumed for an interior small auxiliary.

## Detached auxiliary group

Its standalone source equations give a mass matrix in
the fine z,w rows with left and right kernels. Each row
and column needs at least two occupied cells. With at
most six labels this is generically 2x2 with four
nonempty cells and rank one; 2x3 or 3x2 have six singleton
cells and rank one is codimension two; the 3x3 support
is a six-cycle whose two determinant terms have the same
sign. The detached family's normal is proportional to
the rank-one conormal and nonzero on every auxiliary label.

If there is another auxiliary group it is a two-label
group, and the detached one has four singleton cells.
A clique touching the two-label group cannot meet the
detached group by the overlap rule. A clique not touching
it would fit entirely in the detached four labels; at
least one ordinary depth exceeds the corresponding
detached depth (by the two depth sums), so its vertices
would need one detached row or column, which has at most
two labels. This excludes any ordinary clique near the
two-label group, even a component of a split. If that
group is isolated, size two is already impossible.

If there is no other auxiliary group, all ordinary groups
are source-free at group level. A literal triangle gives a
proper three-mass law, incompatible with the rank-one
divisor (all three-mass projections are dominant). If only
a pure literal K4 occurs, its own normal is nonzero and
must be proportional to the rank-one normal, since the
auxiliary and total normals already are. If there are
more than four auxiliary labels, support contradicts
this. Otherwise the K4 must consist of the four auxiliary
labels; the deeper-column rule again prohibits it. The
large cliques use the prior physical endpoint exclusion
(also valid with detached auxiliary).

For an ordinary split six, all six ordinary normal
entries are nonzero, so comparison of normals forces
all six labels to be auxiliary. In at least one column
the ordinary depth is deeper than the auxiliary one.
Each of the two triangles must use one whole fine
auxiliary subclass there; these are the two distinct
subclasses of size three, each comprising opposite
cells of sizes one and two. The known cyclic formula
in the opposite coordinate, using the normal fractions
1,-m_B/L,-m_C/L, is
1/m_A^2=L^3*(1/m_B^5+1/m_C^5), where L=m_B+m_C.
Vary the positive split of L with its cell total fixed:
this is not an identity on the rank-one masses. Thus
detached auxiliaries do not coexist with ordinary terms
on a generic mass divisor. The previous pure-auxiliary
detector argument remains available when all terms
are auxiliary.

## One ordinary vertex of degree two and its terminal auxiliaries

Write the groups A_z=(a,b-3 gamma), O=(a,b),
A_w=(a-3 gamma,b). A small side forces its shared
origin coarse class; ordinary vertices there avoid the
opposite auxiliary labels by their shallower absolute
depth. If O is a literal clique, both small sides exclude
both auxiliary sets. If one side has size four, the
other side is small and already excludes four labels.
Both give too few ordinary labels.

If O splits, all six labels are ordinary. Each small
side forces one of the triangles into its origin coarse
class, avoiding the opposite auxiliary group. A side
of size four is therefore impossible. With both sides
small their respective auxiliary labels are in separate
triangles (one triangle cannot hold both sets). Each
triangle in its own source column needs the origin
in addition to all its far auxiliary vertices.
Consequently both auxiliary sides have size two.
Each triangle has its sourced opposite-pair resonance
on a disjoint triple. These are independent relations.
This argument can also discard such a component
in a disconnected graph wherever label counts allow it.

## Long connected paths with two ordinary groups

Three auxiliaries must all have size two, so all six
labels are auxiliary. Up to column exchange the
auxiliary depths along the connected path are
(a,b),(a-3 gamma,b+3 gamma),(a-6 gamma,b+6 gamma).
The first terminal shared coordinate a is the highest
z auxiliary depth; none of the labels can supply
its higher origin-row label. The terminal source
is nonzero, contradiction. Disconnected with three
auxiliaries, there must be an isolated auxiliary or
a component A--O--A, handled above.

For two auxiliaries in a connected path write
O_0=(a,b+3 gamma), A_0=(a,b), O_1=(a+3 gamma,b),
A_1=(a+3 gamma,b-3 gamma).

If O_0 is K4 and avoids A_0, the latter has size two
and the clique uses all remaining labels, including
A_1. Its w site inherited from A_1 would require
z depth at least a+3 gamma, contradiction. If O_0
touches A_0, all A_1 labels are exterior by the
overlap rule, so A_1 has size two. O_1 cannot
avoid both exterior labels (clique intersection
bound). Touching A_1 fixes its shallower w site
and prevents it finding its third vertex in K4.
If O_1 is K4 and touches A_1, its z origin
coarse class excludes all A_0, which are then
the two exterior labels. O_0 must touch them by
the intersection bound; its w site is then
incompatible with K4's shallower site. If that
K4 avoids A_1, it contains all A_0, so all its
z sites occur at a. The terminal A_1's nonzero
origin source cannot reach K4. This rules out
both K4 orientations.

If both groups are triangles, O_0 avoids A_1:
touching it would force its w site so shallow
that the z depths must be at least a+3 gamma,
contrary to depth a. Hence A_1 is small. Its
nonzero origin source puts O_1 in the z origin
class, excluding A_0, so A_0 is small too.
O_1 must touch A_1 (avoiding both groups leaves
at most two labels). Hence O_1 w site is
b-3 gamma and it cannot receive A_0's w
sources at depth b. Those sources vanish,
forcing the small A_0 to have a single w
site (each active w subclass would require
at least two labels to balance). O_0 touches
A_0 and both triangles now have one active
sourced side with two or three labels.
Each uses its own far auxiliary group and
has at most one origin not in either group;
with both sizes three, no origin exists.
Otherwise their sourced mass laws are
independent: they involve disjoint far variables
and share at most the one origin mass. At
any fixed positive origin mass neither law
is identically satisfied in its far variables.

## Disconnected mixed pairs

An inactive endpoint with four auxiliaries
would have both auxiliary column balances
on its own, giving the rank-one condition.
Its source-free ordinary partner also gives
a triangle resonance or the proper pure-K4
condition. A clique on precisely the
four auxiliary labels is impossible from
the deeper row/column count; otherwise
projection from the rank-one masses to the
active ordinary masses is dominant (at
least one cell label is missing). This gives
a second independent condition. Small
terminal groups are active without exception.

If a clique avoids its own active auxiliaries,
it still needs the origin and two far
source rows. The other auxiliary group has
different absolute depth in the shared
column, so its labels cannot occupy either
far row of its own group. Hence both far
labels are nonauxiliary; this is only possible
with two groups of size two. The origin
must belong to the other auxiliary group
and have greater depth than its own far
rows. Its opposite absolute depth is
therefore shallower than that of its own
auxiliary site, by the two auxiliary depth
sums. Its ordinary clique has a common
opposite leading site inherited from that
origin, giving a stronger auxiliary weight
on both nonauxiliary far labels. Thus both
ordinary cliques touch their own groups.

Each now needs an origin label outside both
auxiliary groups: its own are far and the
overlap rule prevents using the other's.
For sizes totalling six this is impossible,
using the origin source in one class and/or
the at-most-two far count in a 2+2 split.
With at most five auxiliaries sizes are
2+2 or 2+3. K4 needs the size-three side
and has a proper active mass detector.
Each triangle side has the sourced opposite
pair or one-extra-row mass law. Again the
active far sets are disjoint and share at
most one origin, so the two proper
homogeneous mass laws are independent.

The surviving combinatorial review targets
are O--A--O with both ordinary columns
adjacent to the same auxiliary group, and
a detached ordinary group plus an active
mixed pair. Neither is silently identified
with a previous rank-one restriction here.
