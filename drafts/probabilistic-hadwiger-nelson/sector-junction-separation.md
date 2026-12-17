# Disjoint straight-sector palettes at exact unit distance

In a weak measurable proper six-colouring, a **straight three-sector
junction** is a point \(x\) at which a punctured disk, ignoring
three rays, splits into three open sectors of positive opening,
each a.e. in a different colour. The three colours form its
palette. An asymptotic sector or a curved corner is not assumed
to contain an actual straight sector at every sufficiently small
distance.

**Claim.** Any two straight three-sector junctions with disjoint
palettes have distance at least two. This is an exact-distance,
straight-sector counterpart of the forbidden-interval separation
in [Voronov, arXiv:2304.10163v3, Proposition 2.2](https://arxiv.org/abs/2304.10163).
The critical orientation is handled by the quadratic bending of a
unit circle into a neighbouring straight sector. No regularity
claim for arbitrary weak six-colourings is used.

If an open set \(U\) has colour \(i\) a.e., then every point \(z\)
at exact unit distance from some \(q\in U\) has a neighbourhood of
zero colour-\(i\) measure: translate a small ball about \(q\)
within \(U\) by \(z-q\) and apply fixed-shift avoidance.
We use this observation also with connected open monochromatic
sectors: two sector points on strictly opposite sides of the
unit circle about \(z\) give a unit contact by a path inside
the sector.

Fix one junction \(x\) and a point \(w\) at unit distance from
it. Write \(u=w-x\). We show that on at least one of the two
sides of the unit circle about \(x\), sufficiently near \(w\),
its entire palette is absent a.e.

A sector that has directions on both sides of the line
\(u\cdot(q-x)=0\) gives two fixed witnesses for all \(z\)
near \(w\). Indeed, take \(q-x\) small in each such direction
and use
\[
 |w-q|^2-1=|q-x|^2-2u\cdot(q-x).
\]
The sign is strictly opposite to that of the projection.
The colour is therefore excluded on a full neighbourhood of
\(w\). For a remaining sector lying on the positive side
of the line, a fixed strictly positive-projection witness
has distance below one; points of that sector close to
\(x\) have distance above one if \(z\) is just outside
the unit disk about \(x\). Its colour is therefore absent
on that exterior side. Likewise every sector on the negative
side is excluded in the interior-side neighbourhood.

If both directions of the perpendicular line lie in open
sectors, either two sectors are split and just one remains,
or one reentrant sector is split and the remaining two
lie on the same projection side. In both cases the previous
one-sided exclusions suffice. They also suffice whenever the
perpendicular line contains a boundary ray but all unsplit
sectors happen to be on the same projection side.

Otherwise the line contains one or two boundary rays. If there
is exactly one such ray, the opposite direction lies inside
the split sector. In the mixed-side case, the two remaining
sectors lie on opposite sides and both are incident to the
critical ray. In particular the positive-side sector is
incident to it. If instead there are two opposite boundary
rays, the positive half-plane contains one or two complete
sectors, and each has one of those rays as a boundary.

Now examine the **unit circle about \(w\)** near \(x\), rather
than the unit circle about \(x\). In coordinates \(x=(0,0)\),
\(w=(1,0)\), its two branches near \(x\) are
\[
                q(t)=(1-\sqrt{1-t^2},t).
\]
For \(t\ne0\) the first coordinate is strictly positive, and
as \(t\) tends to zero from either side its direction tends
to the corresponding perpendicular ray from the positive
side. Thus every remaining positive-side sector described
above contains a point of the circle about \(w\) in its open
interior. Its colour is absent on a whole neighbourhood of
\(w\), by fixed-shift avoidance. All negative-side sectors are
already excluded on the interior side of the circle about
\(x\), and split sectors are fully excluded. This proves the
one-sided assertion also in the critical cases.

Two junctions with disjoint palettes are distinct. If their
distance is less than two, their unit circles intersect
transversely. At either intersection the chosen exclusion side
for one circle intersects the chosen exclusion side for the
other in an open set arbitrarily near the intersection: the
two signed radial gradients there are linearly independent.
All six colours would be absent from that open set, a
contradiction.

The [Jordan-domain reduction](indecomposable-colour-components.md)
forces closed support points of three colours in the BV setting,
not genuine straight-sector junctions. Establishing suitable
junction geometry and forcing two disjoint palettes at the required
separation remain open; the separation claim does not settle six
versus seven.

## Curved junctions and the unit-arc obstruction

The argument also gives a local condition for a \(C^1\) three-curve
junction: three incident regular one-sided curves with distinct
tangent rays and positive intervening angles, separating three
a.e. monochromatic open regions near the centre. At any
intersection \(w\) of the two junctions' unit circles, the
one-sided exclusion proof applies at a given centre \(x\) unless
a branch of the unit circle about \(w\) **coincides locally**
with an incident interface starting at \(x\). A tangent line
alone is not an obstruction.

Indeed, fixed signed witnesses strictly inside tangent sectors
are still available, so the noncritical proof and the case of
all unsplit colours on the same projection side are unchanged.
If a single boundary ray is critical and the two unsplit
colours are on opposite sides, the receiver-centred circle
branch tangent to that ray either lies in the incident interface
for an initial subarc or has a point in one of those two open
regions, arbitrarily close to \(x\). In the latter case that
colour is excluded in a full neighbourhood of \(w\); choose
the appropriate circle side about \(x\) to exclude the other.
If two opposite boundary rays are critical, there is one tangent
sector on one projection side and two on the other. Unless an
initial circle branch is contained in an incident interface,
each branch meets one of its adjacent open regions. Either
one meets the singleton-side colour, in which case that colour
is fully excluded, or the two branches meet the two distinct
colours on the double side, fully excluding both. Again the
one-sided witnesses eliminate the remaining colours.

Consequently if two such curved junctions have disjoint
palettes and their distance is in \((0,2)\), at **each** of
the two circle intersections at least one of the incident
junctions must have a boundary curve containing a nonzero
initial unit-radius arc centred at that intersection. Otherwise
both one-sided exclusions hold and transversality gives a
contradiction. In particular junctions whose incident interfaces
contain no such unit arc obey the exact separation bound as
well. A \(C^2\) interface with endpoint curvature of absolute
value different from one cannot contain the corresponding
initial unit-circle arc. The argument does not produce this
absence of circular germs for the countable Jordan reduction.

## An additional constraint on the circle of a four-colour point

For any fixed pair of labels, two distinct points at distance one
cannot both have that same pair as their entire essential support
palette. If they did, sufficiently small balls about both would
use only those two labels a.e. Each nearby exact unit shift
reverses the labels between the balls a.e. Comparing two shifts
makes their difference a local invariance of the labelling in a
smaller ball. The differences of two unit vectors taken from
two close but distinct directions contain an open set: the two
angular derivatives are linearly independent. Subtracting
two invariances from this open set gives invariance under
every sufficiently small displacement on a further smaller
ball. For example, convolving there with a small smooth
kernel then gives constant smooth functions; letting the
kernel radius tend to zero makes the original labelling
constant a.e. there. This contradicts both labels having
essential support at its centre. This argument uses only
fixed-shift a.e. avoidance and works independently of the sector
hypothesis.

To apply the constraint, consider an open-tile representative
as in the [Jordan reduction](indecomposable-colour-components.md),
and suppose \(p\) is in the closure supports of four labels and
almost every point of \(S^1(p)\) is in a tile interior. On that
circle the other two labels are the only possible interior
labels: the unit circle about a point of an open colour region
misses that colour's closed support, and the corresponding
open-interior exclusion extends to the closure of the centre's
colour. The \(60^\circ\) rotation on the circle interchanges
the two labels a.e., by properness on interiors. Their angular
essential supports cover the connected circle, are nonempty,
and must meet. Every point in the six-rotation orbit of such
a meeting point is a two-label support contact (the arc pieces
come from open interiors, hence imply spatial essential support).
Consecutive orbit points are at unit distance. By the two-ball
constraint, at least one endpoint of each consecutive pair
must carry an additional support colour, so at least three of
the six contacts do. This conclusion does not identify their
extra labels, does not handle circles with positive boundary
overlap, and does not by itself contradict six colours.
