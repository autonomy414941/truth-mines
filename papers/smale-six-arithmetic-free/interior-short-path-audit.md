# Reaudit of the strongest depth path inventory, part II

Author reconstruction. Read together with the previous depth-path
audit and the individual generic detector closures. This note
addresses the remaining short components without assuming a
purely auxiliary strongest pole at another point of the curve.

A useful independent genericity fact is the following. For a
source-free literal ordinary clique on at most four labels, the
sum of strongest residues is zero. On its leading algebraic
solution space differentiation at varying masses gives
sum_i D_i*dm_i/m_i=0 (both force columns vanish), where D_i
are incident ordinary sums. They cannot all vanish: the
source-free triangle has three nonzero cyclic weights, and
the pure K4 zero-normal obstruction is universal at positive
masses by the projective audit. Thus such a leading image
cannot dominate its active masses. This gives a proper
homogeneous mass restriction independently of whether the
clique occurs as a solitary pole. A homogeneous proper
restriction on one three- or four-label group and a second
such restriction sharing at most one label are independent
over the positive orthant: fixing the one common mass at
any positive value cannot make either restriction identically
true, since otherwise simultaneous homogeneity would make
it true at all positive values.

## Two ordinary groups with one common auxiliary group

Write the auxiliary depths as (a,b); the two ordinary
depths are (a,b+3*gamma) and (a+3*gamma,b). Call the
ordinary groups T_z and T_w. They are literal cliques
with at most one shared label. If both touch the
auxiliary set, T_z inherits a single nonzero coarse w
value W, T_w a single nonzero coarse z value Z.
Every T_z label has a well-defined leading z value
at depth a (possibly zero for its origin row), and every
T_w label similarly in w. Any nonauxiliary label within
the two groups is an origin row of its own ordinary
group. If they share a vertex X it has pair (Z,W) and
is auxiliary. If their union is all six labels, the
weighted auxiliary product sum equals

    W * sum_(T_z) m_i*z_i + Z * sum_(T_w) m_i*w_i
       - (m_X*Z*W if shared, else 0).

The two mass centres make this -Z*W times the total
mass, a contradiction. This rules out all touching
K4/triangle possibilities here, since they use six
labels, as well as both disjoint triangles touching.
In particular no mixed-thirteen L shape with K4 can
satisfy both centres in this case, even though one
centre plus a force calculation gave a necessary
three-mass equation in the older audit.

Suppose one clique, say T_z, avoids the whole auxiliary
set. Then auxiliary size is at most three (and at most
two if the avoiding clique is K4), simply by the label
budget. Both ordinary groups cannot avoid the aux set,
since their union would need at least five nonauxiliary
labels and k>=2.

For k=2, the touching clique must be a triangle with
both auxiliary labels in its far rows and an origin.
Its two auxiliaries share the same leading z value Z,
so the avoided group's z source vanishes (only one
nonzero leading row, with zero total aux residue).
The avoided group is source-free. The touching
triangle has the usual sourced opposite-pair law;
the avoided source-free clique has its independent
proper active-mass law (on three or four labels),
sharing at most its one origin. Thus no divisor arises.

For k=3, the avoiding triangle uses all three
nonauxiliary labels. If T_w is K4 it uses all three
auxiliary labels and an origin, and all three
auxiliary z values are the same. The avoiding
triangle is source-free; the touching clique is a
K4+A3 instance on four masses, with proper active
mass image by the previous first-variation audit.
These constraints are independent. If T_w is a
triangle using all three auxiliaries, its own
origin w source is nonzero because their z site
is common, yet all its rows would be far, impossible.
It therefore uses two auxiliary labels and a
nonauxiliary origin. Denote the third auxiliary
by E. If its z value is also Z, the avoided group
is source-free and the touching triangle is a
sourced O3+A3 with independent mass law. If E
has a different z value, the z source at E is
nonzero. The avoided group's nonauxiliary far
rows have w absolute depth strictly greater
than b (fewer would be auxiliary or stronger),
and its entire w coarse class then has depth
strictly greater than b. It uses all three
nonauxiliary labels. The w centre thus says
sum_A m_i w_i=0 at depth b; subtracting Z times
this from the aux product sum gives
m_E*(z_E-Z)*w_E=0, impossible. This also
shows that an avoiding K4 was not missed:
it cannot avoid k=3, and its only k=2 case
was already source-free.

It remains that both triangles touch, share X, and
use five labels, with one spare E. If E is not
auxiliary, its z,w absolute depths are at least
a,b by the centres. Neither both leading
values can be nonzero (then E would be
auxiliary), nor both zero (then the product
sum for the five labels would be nonzero by
the same centre computation). Exchange columns
so z_E is nonzero, w_E zero. The auxiliary
product identity and both centres now give
m_E z_E=-(sum of the five clique-label masses)*Z.
The auxiliary w-origin source is nonzero:
the z-mass sum of auxiliaries is
(sum of the five masses minus the spatial w-origin
mass, if present)*Z. Consequently T_w has a
spatial w-origin D, with only X,V its far rows.

If T_z has a spatial z-origin O, its far rows
are X,Y. Let o,x,y be their masses in order.
The w centre and product identity give that the
z row of Y relative to Z is r=1+o/y. This is the
L-shaped mixed-nine interpretation with three
auxiliaries. Normalize the z rows to (0,1,r),
W=1. On a generic mass divisor its exclusive
cubes force the usual positive sourced mass
law x=(o*y)^(3/2)/(o+y)^2, as can be seen from
the three cube-root magnitudes at rows
0,1,r. The cubes are on two opposite rays;
the noncollinear cube-root case would require
equal magnitudes (the three directions of a
strict triangle on the 60-degree grid have
three gaps of 120 degrees), and then both o=y
and the additional cubic magnitude equation,
a codimension-two case. In the collinear case
the weights on OX,XY,YO are o*U,y*U,-(o+y)*U.
The two log-normal entries at O,Y are
-y*U and -o*U+(o+y)/2, with no contributions
from T_w. Matching them to the normal of
the three-mass law gives (y-o)*U=(3*y-o)/2,
whereas the shared force at O gives
(y-o)*U=o by the w centre. This forces y=o,
not generic on the sourced surface.

If T_z has no spatial origin, then all three of
its labels are auxiliary at the common W, while
T_w is X,V plus D. This is the full-auxiliary
wing mixed-ten case, yielding exactly the
one-row sourced O3+A4 mass equation (the two
unshared labels of the first triangle play
its two extra far-row masses). Its duplicate
mass equation case is already excluded by
the shared conormal check in the O3+A4 audit:
the extra ordinary degree at X would vanish
and the opposite ordinary edge in that wing
would be zero.

Finally if E is auxiliary, the two-centroid
and product moment identity are
m_E*(r_E-1)*(k_E-1)=total mass after
normalizing Z=W=1. It follows that neither
coordinate of E uses the central row or
column. Each of its rows must be a far
ordinary row of the corresponding triangle
(otherwise its exclusive source is unmatched).
With both spatial origins this is the
six-mass mixed-ten cubic, with one origin it
is the mixed-eleven sixth-label case, and no
origin is shared-label O3--A6--O3. The two
early mass equations have the additional
independent ordinary-wing constraints
checked in the two-row split note; the
all-auxiliary case has its standalone
generic closure. This exhausts the common-A
paths, including inactive-source cases.

## Detached ordinary clique plus one mixed pair

A detached literal triangle T or K4 must obey its
source-free proper mass law from above. Let the
mixed group share z with its auxiliaries A at
depths (a,b), so the mixed ordinary depth is
(a,b+3*gamma). If the detached clique at (c,d)
touches even one auxiliary label, then c<a is
impossible: it inherits nonzero absolute w at b
and hence z absolute depth at least a for all
its labels. For c>a its nonzero absolute z
site is a. To avoid a stronger auxiliary pole
it has w absolute depth at least b. Its w
difference depth cannot be b (would share the
aux group depth), so d>b and its touched
auxiliary label makes the whole clique have
one common nonzero z,w site at depths (a,b).
In other words all its labels lie in a single
fine auxiliary cell.

If the detached group is K4, then in the touch
case all four labels are in one aux cell.
The mixed triangle must touch the auxiliaries
(it cannot find three labels among the two
remaining nonauxiliary labels). If it takes
the K4's w subclass then all six ordinary
labels have the same nonzero w site, impossible
by centre. Otherwise the mixed triangle's
w subclass needs at least two labels, forcing
six auxiliaries, and the exclusive auxiliary
w moment of the class consisting of the four
K4 labels cannot vanish (their nonzero z value
is the same). If the K4 avoids auxiliaries
there are at most two. The mixed triangle
uses the full pair and its origin, sharing
just that origin with the source-free K4.
The sourced opposite-pair relation is
independent of the proper K4 mass condition.

If the detached group is T, its normal is
supported on its three labels and is
proportional to the conormal of its own
three-mass resonance. At a generic point
of that divisor the other mixed block's
partial normal must therefore also be
proportional to the same vector, after
subtracting T's contribution. In the touch
case T has all three labels in one fine
auxiliary cell. Auxiliary size at least four
is necessary (size three all in one cell
cannot have zero aux sum). The mixed clique
must touch aux too. If it is a K4, using T's
w class puts all six ordinary labels at the
same nonzero w site, and a different w class
would need three far vertices and makes
the exclusive auxiliary w balance in T's
three-label class impossible. If the mixed
clique is a triangle and uses T's w class,
it needs a spatial origin when that class
is the only w class (the origin source
is nonzero). That origin's normal entry
is nonzero outside T, contradiction. If
there is a second class, the T class has
size at most four so there are not three
far z rows in it, again requiring that
origin. If the triangle uses a different
class, then either this class has size two
and it needs an origin in addition to
its opposite aux pair (same nonzero
origin normal contradiction), or we have
two classes of three. In the latter case
T is an entire w class with the same
nonzero z site and cannot balance.

If T avoids auxiliary labels, there are at
most three auxiliaries, and the mixed
ordinary clique must touch its group
(otherwise both cliques need at least
five labels outside). The auxiliary class
is common w and has nonzero origin
source. The mixed clique uses its far aux
labels and one origin. If that origin
is outside T its normal is nonzero
outside T. If it is in T, the mixed
partial normal can have at most this
one support label in T, so its zero
total degree sum forces even the origin
entry to vanish. For the triangle this
is impossible because its origin degree
is minus the opposite residue. For the
K4 the partial normal would be identically
zero, which is universally impossible
for K4+A3 by the source-clique audit.
Thus no detached pure ordinary clique
with a mixed pair detects a mass divisor.
Two detached pure ordinary cliques without
aux sources have independent proper mass
laws by the at-most-one-label overlap.

## Short single-group cases not relying on a rank-one surface

With just one ordinary group and one neighbouring terminal
auxiliary, a touching K4 needs at least three far
auxiliaries, and the cases with three, four, five or
six are exactly K4+A3, K4+A4, K4+A5 and K4+A6 in the
prior closures. For k=4 one w class is necessary (2+2
would not let K4 touch three) and its origin source is
nonzero. For k=5 a common w class either lacks a
recipient origin in the all-far case or puts all six
used labels at common W; hence 3+2 with the spatial
origin on the K4 side. For k=6 K4 must be all far,
hence occupies W's class of four and the remaining
class has two (a common W is impossible). In the
only possible no-touch K4 case k=2, its far z rows at
depth a without auxiliaries force all its w absolute
coordinates deeper than b, so the two same-site
auxiliary labels cannot balance w centre.

A triangle avoiding its own small group similarly
has all w depths deeper than that group's common
w site. For size three this contradicts the total w
centre as all labels are used. For size two there is
one spare whose w depth must equal the aux leading
depth to balance w centre, and whose z absolute
depth must be strictly deeper than a to avoid being
a third strongest auxiliary. The two auxiliary z
sites have zero weighted sum. The two ordinary
far z sites must be the same two sites to receive
these sources; the full z centre therefore gives
the same ratio of opposite ordinary far masses and
auxiliary far masses. This is the four-singleton
rank-one relation, while the spatial origin's
nonzero ordinary degree is outside its support.
Thus it cannot detect a divisor.

For touching O3, sizes two and three give an origin
and two far rows, with any extra auxiliary sharing
a row. For size four and a single W class it is
the one-class O3+A4 model. With two pairs both have
the same two far rows (a new one has a nonzero
unmatched source), so their two centroids impose
the four-cell rank-one condition and the origin
has nonzero normal outside its support. With five
aux there must be 2+3 w classes: a single class
requires an origin and uses all six at common W.
If the triangle uses the size-two class it has an
origin, and the other class must both occupy its
two far rows, imposing the rank-one condition
again. If it uses the size-three class and an
origin, a new far row has to be cancelled by the
other pair and gives the mixed-eight rank-one
aggregate law plus the independent origin force
and cube check. Without an origin it is the
five-label no-origin detector. Six auxiliaries
require split 3+3 or 4+2, already handled.

Finally a single split O6 with one aux group
has the two previously audited A6 cases if all
six labels are aux. With k<=3 the aux W class is
common; if both triangles touch then w centre
cannot balance. Otherwise the avoiding triangle
is either source-free in its own shared coarse
class, or both of its far labels are nonaux
and all its absolute w depths exceed W's
depth, again contradicting w centre. If k=3
the touching triangle consists of the three
far rows and the required origin would have
to be in that avoiding triangle, so neither
alternative works. If k=2 and the avoiding
triangle is source-free, it has a resonance
independent of the touching triangle's
sourced opposite-pair law. For k=4 a common W
is impossible (both triangles touch); in the
2+2 case each hosts one pair and origin,
so independent sourced opposite-pair laws.
For k=5 the matching 2+3 case requires the
sourced opposite-pair law for the first
triangle; the earlier conormal peeling
calculation applies to the second (all
three of its outside normal entries are
zero, and the first triangle completely
balances its own pair in the shared rows).
Its all-auxiliary triangle cannot supply
the remaining nonzero origin source.
These are precisely the local uses of the
old small split cases, rather than the
early withdrawn sign arguments.

Together with part I this covers the
depth-path incidence and elementary shape
reductions at the level of an author audit.
Final compilation still requires checking
the primitive force-depth balance formulas,
the global physical-incidence dimension
arguments, and the individual analytic
and finite-field certificates cited.
