# Exact-distance separation of two three-sector junctions

In a weak measurable proper six-colouring, a **three-sector
junction** is a point \(x\) at which a punctured disk, ignoring
three rays, splits into three open sectors of opening strictly
less than \(\pi\), each a.e. coloured in a different label.
The three labels form its palette. The proof only requires
strict directional witnesses in open monochromatic regions with
paths approaching the centre; the sector statement is convenient
and does not assert these hypotheses for arbitrary BV junctions.

**Claim.** Let \(x,y\) be three-sector junctions with disjoint
palettes and \(0<|x-y|<2\). At each point
\(w\in S^1(x)\cap S^1(y)\), at least one of the two lines
through \(x\) and \(y\) perpendicular to \(w-x\) and \(w-y\),
respectively, must contain a sector boundary ray at its own
junction. Thus two such junctions are impossible if at either
intersection both lines avoid all boundary rays. Compare the
forbidden-interval analogue, which does not need a sector
assumption, in
[Voronov, arXiv:2304.10163v3, Proposition 2.2](https://arxiv.org/abs/2304.10163).

To prove this, first observe that if an open set \(U\) is a.e.
coloured \(i\), then every point \(z\) at unit distance from
a point \(q\in U\) has a neighbourhood of zero colour-\(i\)
measure. The fixed shift \(z-q\) carries a small ball about \(q\)
within \(U\) to a ball about \(z\), and fixed unit shifts preserve
the a.e. prohibition of same-colour pairs.

Fix a junction \(x\) and an intersection \(w\), and assume its
perpendicular line contains no boundary ray. Its two opposite
directions lie in distinct open sectors, because every sector
has opening less than \(\pi\). These two sectors each have
directions on both sides of the line. Choose two points of such
a sector sufficiently close to \(x\) in directions with opposite
signs of \((w-x)\cdot(q-x)\). Since
\[
 |w-q|^2-1=|q-x|^2-2(w-x)\cdot(q-x),
\]
their distances from \(w\) are strictly below and above one.
The strict signs persist for points \(z\) near \(w\). A path
between the chosen points inside that open sector gives a unit
contact with it. The fixed-shift observation excludes each of
these two colours throughout an open neighbourhood of \(w\).

The third sector is strictly on one side of the perpendicular
line. If its projection on \(w-x\) is positive, choose a point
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

Apply the same reasoning at \(y\). The unit circles cross
transversely for \(0<|x-y|<2\); the two prescribed sides
intersect in a nonempty open set arbitrarily near \(w\), since
the gradients \(w-x,w-y\) of their signed radial coordinates
are linearly independent. All six colours are absent there,
a contradiction.

The [Jordan-domain reduction](indecomposable-colour-components.md)
forces closed support points of three colours in the BV setting,
not three-sector junctions. Neither nondegenerate sectors nor
two disjoint palettes at the required separation is established
for a hypothetical weak proper six-colouring. This claim does
not apply to boundary-ray degeneracies and does not settle the
plane's chromatic number.
