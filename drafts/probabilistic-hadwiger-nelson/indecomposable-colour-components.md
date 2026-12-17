# Indecomposable colour components have diameter at most one

Let \(A\) be a colour class of a weak measurable proper unit-distance
colouring in the plane, and write \(D_A\) for its density-one points.
Each fixed unit shift has zero common colour measure, by local
translation continuity from the angular avoidance condition.

A positive-area finite-perimeter indecomposable set \(E\subset A\)
(modulo null sets) has essential diameter at most one. If \(E,F\)
are two such sets, distances on \(D_E\times D_F\) are either all
strictly less than one or all strictly greater than one. In particular
the result applies to the components of a colour class restricted to
a bounded Lipschitz domain when the colouring is locally BV. Use the
additive decomposition theorem of
[Ambrosio, Caselles, Masnou and Morel, JEMS 3 (2001), 39–92](https://ems.press/journals/jems/articles/120).
This assertion need not hold with density representatives replaced
by closed supports.

For \(x\in D_A\), let \(p_\epsilon(y)\) be the average of \(1_A\)
over the radius-\(\epsilon\) disk about \(y\). Fixed-shift avoidance
gives \(p_\epsilon(x)+p_\epsilon(y)\le1\) on \(|x-y|=1\), so those
averages at \(y\) tend uniformly to zero. Cover the
\(\epsilon\)-neighbourhood of the circle by \(O(1/\epsilon)\)
radius-\(3\epsilon\) disks centred on the circle; the area of \(A\)
in the neighbourhood is \(o(\epsilon)\).

For any finite-perimeter \(E\subset A\), multiply \(1_E\) by the
complementary Lipschitz radial cutoffs \(\phi_\epsilon,1-\phi_\epsilon\),
where \(\phi_\epsilon\) is one up to radius \(1-\epsilon\), zero
from \(1+\epsilon\), and has derivative bounded by \(1/\epsilon\).
The summed BV energies are at most \(P(E)\) plus
\(2/\epsilon\) times the area of \(A\) in the neighbourhood.
Lower semicontinuity and the opposite triangle inequality give
\[
             P(E\cap B(x,1))+P(E\setminus B(x,1))=P(E).
\]
If \(E\) is indecomposable, one side has zero area; for \(x\in D_E\)
it is the exterior. Density-one pairs in \(A\) cannot be separated
by exactly one, by the disk-average inequality. Thus \(D_E\)
has diameter at most one. For a pair \(E,F\) of indecomposable
sets, use an arbitrary \(x\in D_E\) to cut \(F\); all distances
from \(x\) to \(D_F\) are on the same strict side of one. Similarly
fixing a point of \(D_F\) shows the same for its distances to \(D_E\).
Starting from one pair and varying first one endpoint and then the
other proves the dichotomy.

As a consequence, restrict each locally BV colour class to a large
square. Each indecomposable component has area \(\le\pi/4\) by
isodiametry, so isoperimetry bounds its perimeter below by four times
its area. Sum over components and colours; the square creates an
additional boundary contribution of at most its boundary length
in the sum. For stationary colourings this gives perimeter intensity
at least four, and hence radial disagreement slope \(L\ge4/\pi\)
by the [perimeter-slope identity](quadratic-crossing-deficit.md).

This gives bounded monochromatic components in the BV setting, but
neither local finiteness of the components nor unit avoidance of their
closures. Thus it does not justify passing directly to the known
closed-cover or regular-map obstructions, and does not decide six
versus seven.

## Centres of positive upper density

The cut extends to any \(x\) of positive upper density in \(A\):
along a sequence \(\epsilon_n\downarrow0\) the disk averages at
\(x\) are bounded below by a positive constant. The unit-shift
inequality implies there are no density-one points of \(A\) on
the unit circle about \(x\).

For disjoint finite-perimeter sets, the summed perimeters minus the
perimeter of the union is twice the Hausdorff length of the common
reduced boundary; see
[Kang and March, Section 2.1, equation (8)](https://cvgmt.sns.it/media/doc/paper/1901/KangMarch.pdf#page=5).
Apply this to \(E\cap B(x,1)\) and \(E\setminus B(x,1)\).
Their common reduced boundary must lie on the cutting circle and
would consist of density-one points of \(E\), since both disjoint
pieces have density one half there. This is impossible. The cut
is again perimeter additive, and the support of an indecomposable
\(E\subset A\) is entirely in the closed unit ball or entirely
in its closed exterior about any such centre.

## A BV hole can be filled without creating a monochromatic unit pair

Let \(H\) be a positive-measure bounded indecomposable component of
\(\mathbb R^2\setminus E\), where \(E\subset A\) is a bounded
indecomposable set of finite perimeter. Then adding \(H\) to the
colour \(A\) preserves weak unit avoidance. This is a BV version of
the regular-map hole step in
[Voronov, arXiv:2304.10163v3, Observation 2.2](https://arxiv.org/abs/2304.10163),
not a statement that all the resulting interfaces are of map type.

Indeed \(H\) lies in the closed convex hull of the essential
support of \(E\). The open exterior of that convex hull is
connected, indecomposable, of infinite measure and contained
a.e. in \(E^c\), and so belongs to the infinite component and
cannot meet \(H\) in positive measure. By the diameter result,
the convex hull has diameter at most one. Thus there are no unit
pairs between density-one points of \(E\cup H\): if the distance
were one, the unit ball about either point would have the other
point on its boundary, while the diameter bound puts the set
inside that closed ball.

For any old colour density point \(y\in D_A\), apply the unit
cut to \(E\). If \(E\) lies in the closed unit ball about \(y\),
so does its convex hull and hence \(H\). If instead \(E\)
is outside the open unit ball about \(y\), that ball is a
connected open subset of \(E^c\) modulo null sets; as an
indecomposable set it is contained in one complement component.
It cannot be contained in \(H\), whose diameter is at most one,
and consequently is disjoint from \(H\) a.e. In either case
\(H\) lies on one closed side, so a density-one point of \(H\)
cannot be at unit distance from \(y\). These pair statements
give weak avoidance: modulo a null set the enlarged colour
class is the union of its two original density-one
representatives, and for any fixed translation a null set
and its translate contribute no pair measure. Recolouring
the hole removes points from the other classes, which cannot
create pairs there.

This is a local hole-filling argument. It does not give
simultaneous filling of interacting holes, local finiteness of
the colour components, or a no-contact result for their closed
supports.
