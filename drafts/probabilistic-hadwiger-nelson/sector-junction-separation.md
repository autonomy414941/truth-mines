# Exact-distance separation of two three-sector junctions

In a weak measurable proper six-colouring, a **three-sector
junction** is a point \(x\) at which a punctured disk, ignoring
three rays, splits into three open sectors of positive opening, each a.e. coloured in a different label.
The three labels form its palette. The proof only requires
strict directional witnesses in open monochromatic regions with
paths approaching the centre; the sector statement is convenient
and does not assert these hypotheses for arbitrary BV junctions.

**Claim.** Let \(x,y\) be three-sector junctions with disjoint
palettes and \(0<|x-y|<2\). At **each** intersection
\(w\in S^1(x)\cap S^1(y)\), **both** perpendicular lines through
the respective centres must contain a sector boundary ray.
In particular, if both junctions have three \(120^\circ\)
sectors, the only possible separations strictly between zero
and two are \(1\) and \(\sqrt3\). Compare the forbidden-interval
analogue, which does not need a sector assumption, in
[Voronov, arXiv:2304.10163v3, Proposition 2.2](https://arxiv.org/abs/2304.10163).

To prove this, first observe that if an open set \(U\) is a.e.
coloured \(i\), then every point \(z\) at unit distance from
a point \(q\in U\) has a neighbourhood of zero colour-\(i\)
measure. The fixed shift \(z-q\) carries a small ball about \(q\)
within \(U\) to a ball about \(z\), and fixed unit shifts preserve
the a.e. prohibition of same-colour pairs.

Fix a junction \(x\) and an intersection \(w\), and assume its
perpendicular line contains no boundary ray. Each sector met by one of its two opposite directions has
directions on both sides of the line. The directions can meet
two different sectors or a single reentrant sector. Choose two points of such
a sector sufficiently close to \(x\) in directions with opposite
signs of \((w-x)\cdot(q-x)\). Since
\[
 |w-q|^2-1=|q-x|^2-2(w-x)\cdot(q-x),
\]
their distances from \(w\) are strictly below and above one.
The strict signs persist for points \(z\) near \(w\). A path
between the chosen points inside that open sector gives a unit
contact with it. The fixed-shift observation excludes each of
these colours throughout an open neighbourhood of \(w\).

Every remaining sector lies strictly on one side of the line.
If there are two remaining sectors (the line splits a single
reentrant sector), both are on the same side: their connected
combined angular interval contains neither direction of the line.
If a remaining sector has projection on \(w-x\) is positive, choose a point
in it whose distance from \(w\) is below one; this remains true
near \(w\). For any such \(z\) just **outside** the unit disk
about \(x\), points of that sector sufficiently close to \(x\)
instead have distance above one. A path again gives unit contact,
so the third colour is absent locally at all \(z\) on that
side. A negative projection likewise excludes the third colour
on the **inside** side. Therefore the whole palette is absent
a.e. from the corresponding one-sided open neighbourhood.
Pointwise exclusion neighbourhoods imply this a.e. assertion
via a countable basis of open balls.

If both centres are noncritical, apply the same reasoning
at \(y\). The unit circles cross transversely for
\(0<|x-y|<2\); the prescribed sides intersect in a nonempty
open set arbitrarily near \(w\), since their two radial
gradients are linearly independent. The six colours are absent
there, a contradiction.

Now let only \(x\) be critical. Put \(x=0,w=(1,0)\), with a
critical ray pointing up, reflecting if necessary. First suppose
the line contains exactly one boundary ray. The sector
containing the downward ray has a full neighbourhood exclusion by
the two fixed witnesses above. If the other two sectors are on the same side of the line,
their fixed one-sided witnesses give the exclusion half-neighbourhood
as before. Otherwise they lie to the left and right.
For small \(\delta>0\), put
\[
 z_+=(1+\delta^3)(\cos\delta,\sin\delta),\qquad
 q_+=\sin(\delta/2)(-\sin(\delta/2),\cos(\delta/2)).
\]
The point \(q_+\) is in the left sector. If \(s=\sin(\delta/2)\),
then
\[
 |z_+-q_+|^2-1=2\delta^3+\delta^6-(1+2\delta^3)s^2<0
\]
for small \(\delta\). Left-sector points closer to zero have
distance greater than one from \(z_+\), so this sector is now
excluded by strict straddling. The right sector is also excluded
using its fixed below-one witness and \(z_+\) being exterior.

On the opposite tangential side put
\[
 z_-=(1-\delta^3)(\cos\delta,-\sin\delta),\qquad
 q_-=\sin(\delta/2)(\sin(\delta/2),\cos(\delta/2)).
\]
Now \(q_-\) lies in the right sector and
\[
 |z_--q_-|^2-1=-2\delta^3+\delta^6+(3-2\delta^3)s^2>0 .
\]
Right-sector points closer to zero give the below-one sign.
The left sector is excluded by its fixed above-one witness and
\(z_-\) being interior. Therefore there are open neighbourhoods
of \(z_+\) and \(z_-\) excluding all three labels at \(x\).
The two sequences approach \(w\) with opposite tangent directions
to the circle of \(x\). The noncritical centre \(y\) excludes its
entire palette on one side of its circle; by transversality, one
of the two sequences enters that side. Again an open set excludes
all six labels. This proves the claim about both centres being
critical at each intersection.

It remains to account for a critical line containing two opposite
boundary rays. One open half-plane has two sectors and the other
has a single sector. Reflect the radial coordinate description
if needed and consider the two-sector side to be the positive
projection side. Rotating the radial direction by either
\(\delta\) or \(-\delta\) then splits one of these two sectors
and the single opposing sector; the remaining sector is on the
positive side. Choose the exterior radial shift \(+\delta^3\)
for both rotations. The split sector originally on the positive
side and the remaining sector have fixed strictly positive
witnesses persisting near \(w\). The single opposing sector
has, for each rotation, a witness at angle \(\delta/2\) from
the critical ray that the new perpendicular line crosses,
of norm \(\sin(\delta/2)\) and projection \(\sin^2(\delta/2)\)
on the new radial direction. Its strict below-one inequality is
the same as for \(q_+\) above. In all three sectors points
approaching the centre supply the above-one sign. If instead
the two-sector side is negative, choose the interior shift
\(-\delta^3\) for both rotations, use negative projections and
the \(q_-\) sign test, with the near-centre points now supplying
the below-one sign. This gives the two opposite exclusion
approaches in either case, proving the claim for all positive
sector openings.

More generally, for a fixed three-sector junction, the possible
distances strictly below two to an opposite-palette three-sector
junction belong to a finite set determined by the directions of
its three boundary-ray lines. Indeed both perpendicular lines
must be among those lines, and their angle determines the centre
separation.

For sectors of opening \(120^\circ\), their boundary-ray lines
have directions spaced by \(60^\circ\) modulo \(\pi\). The two
perpendicular lines at one centre have angle difference
\(2\arccos(|x-y|/2)\) modulo \(\pi\), so before reducing modulo
\(\pi\) it must be \(60^\circ\) or \(120^\circ\). This gives
the two stated exceptional separations; no existence is asserted
there.

The [Jordan-domain reduction](indecomposable-colour-components.md)
forces closed support points of three colours in the BV setting,
not three-sector junctions. Neither nondegenerate sectors nor
two disjoint palettes at the required separation is established
for a hypothetical weak proper six-colouring. The remaining simultaneous boundary-ray degeneracies are not excluded and does not settle the
plane's chromatic number.

## What remains at the critical intersections

There is no exception if either junction has a sector of opening
strictly greater than \(\pi\). If its critical perpendicular line
contains one of the two rays bordering that reentrant sector, the
opposite direction lies in that sector and splits it. The other
two sectors are on the same projection side, giving a full
one-sided neighbourhood exclusion, just as in the noncritical
case. A pair of opposite tangent approaches from the other centre
then gives a contradiction. Thus at such a fan the only possibly
exceptional line is the line of the third boundary ray. The two
unit-circle intersections give different lines at the centre, so
both cannot be exceptional.

For two balanced \(120^\circ\) junctions with disjoint palettes,
each still-possible critical intersection must carry **exactly four
closed support colours**. At either centre the critical line splits
one sector, so the two split-sector labels (one per centre) are
absent from an open neighbourhood of the intersection. The two
opposite tangential approaches excluding the entire palette of
\(x\) lie on opposite sides of the circle of \(y\), by transverse
intersection. At \(y\) its other two sector labels are on opposite
projection sides; their fixed one-sided witnesses show that one
of these labels is excluded on one approach and the other label
on the opposite approach. Thus on small open sets arbitrarily near
the intersection the only remaining label is respectively one or
the other of those two labels. This puts both in the essential
support at the intersection. The reciprocal argument from the
two approaches excluding the palette of \(y\) adds the two
remaining labels from \(x\).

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
