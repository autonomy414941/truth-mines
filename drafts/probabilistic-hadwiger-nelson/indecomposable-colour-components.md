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

## Global reduction to countably many rectifiable Jordan regions

A locally BV weak proper \(k\)-colouring can be replaced by another
with at most the same \(k\) colours whose coloured regions are, up
to null sets, a countable disjoint family of rectifiable Jordan
domains of diameter at most one. The sum of their full perimeters
over domains meeting any compact set is finite. In their open
interiors the colouring is pointwise proper. This does not give
local finiteness of the number of domains or finite intersections
of their boundaries with unit circles.

**Global components.** Decompose each colour restricted to nested
squares growing to the plane into its additive indecomposable
components. All components have essential diameter at most one.
A component supported more than one unit from a square boundary
is unchanged in every larger square: in the larger decomposition it
is contained a.e. in one component by indecomposability; that larger
component still has diameter at most one and is therefore contained
in the original square. Maximality in the original decomposition
then gives equality. This constructs the countable family of
stabilized global components, covering all colours a.e., with
locally additive perimeters.

**Simultaneous same-colour saturation.** Replace a global component
\(E\) provisionally by \(\operatorname{sat}(E)\), its union with all
bounded complement components. By Proposition 6 of
[Ambrosio, Caselles, Masnou and Morel](https://ems.press/journals/jems/articles/120),
it is indecomposable, its complement is the infinite component
of \(E^c\), and its perimeter is no greater than \(P(E)\). Its
essential support stays in the closed convex hull of the original
support up to null sets. For two same-colour components on the
near side of the cross-distance dichotomy, their closed convex
hulls have all cross distances at most one, by convexity of the
norm in each argument. Equality is impossible for a pair of
density-one points under this upper bound.

For two components on the far side, the preceding hole-filling
argument puts \(\operatorname{sat}(E)\) outside the unit ball about
every density-one point of \(F\). Thus for each density-one point
\(x\) of \(\operatorname{sat}(E)\), the unit ball about \(x\) is
in \(F^c\) a.e. That ball has diameter two and cannot be inside a
bounded hole of \(F\), all of which have diameter at most one; it
therefore belongs to the infinite component of \(F^c\). This
puts \(\operatorname{sat}(F)\) outside the ball as well. Equality
again cannot hold at a density-one point on its spherical boundary.
So the simultaneous saturations of any one colour are weakly
proper, irrespective of other colours.

**Selection across colours.** For any two disjoint original
indecomposable components \(E,F\), each is contained a.e. in one
complement component of the other. If \(F\) is in a bounded hole of
\(E\), the infinite component of \(E^c\) is disjoint from \(F\)
and indecomposable, so it lies in the infinite component of
\(F^c\). Thus \(\operatorname{sat}(F)\subset
\operatorname{sat}(E)\) a.e.; the inclusion is strict because
\(E\) lies in the infinite component of \(F^c\) in this case.
For the last assertion, \(E\) is contained in a component of
\(F^c\), and \(P(E)>0\) gives a common reduced boundary with its
infinite complement or one of its holes. More directly,
Proposition 9 of the same source writes
\(E=\operatorname{sat}(E)\setminus\bigcup H_E\) modulo null sets
and identifies each hole's exterior. Since \(F\subset H_E\),
the indecomposable infinite exterior of \(H_E\) lies in the
infinite exterior of \(F\), and contains \(E\) a.e.
The argument is symmetric when \(E\) is in a bounded hole of \(F\).
If both components lie in the other's infinite exterior, then
\(\operatorname{sat}(E)\) is disjoint from \(F\), indecomposable,
and contains \(E\); it is therefore in the infinite exterior of
\(F\). The two saturations are disjoint a.e.

Take only inclusion-maximal saturations. Every original
saturation is in a maximal one: its possible ancestors have
diameter at most one and are locally clustered, and each has
perimeter at least \(2\sqrt{\pi}\) times the square root of the
original saturation's positive area. The original components
have at least these perimeters, whose sum in this bounded
region is finite. There can only be finitely many such ancestors.
Thus the maximal saturations are disjoint a.e. and cover the
plane a.e. Give each its original component's colour. Same-colour
avoidance was proved above, and the perimeter sum is bounded
locally by that of the original components in a one-unit
enlargement. Finally, Theorem 7 and Proposition 7 of the same
source identify every simple bounded planar finite-perimeter set
with the inside of a rectifiable Jordan curve up to a null set.
Use these open representatives; their points are density-one
points of the corresponding tiles, where unit avoidance is
pointwise.

## A three-colour support point in every sufficiently large square

After the reduction let \(U_i\) be the union of the open domains of
colour \(i\), and \(H_i=\overline{U_i}\). These closed colour
supports cover the plane because the union of the \(U_i\) has full
measure. For every \(y\in U_i\), the whole unit circle about \(y\)
is disjoint from \(H_i\): otherwise points of \(U_i\) tending to a
point of that circle could be paired with the same small translates
of \(y\), still in its open domain, to give a monochromatic unit
pair. If \(C\) is a connected component of \(H_i\), fix \(x\in C\)
and choose \(y_n\in U_i\) tending to \(x\). For large \(n\), \(x\)
lies inside the unit circle about \(y_n\). Since \(C\) is connected
and misses the circle it lies inside as well. Taking the limit
gives \(|z-x|\le1\) for every \(z\in C\), hence
\(\operatorname{diam} C\le1\).

Let \(Q\) be a closed square of side larger than two. For each \(i\),
components of the compact space \(H_i\cap Q\) have diameter at most
one. In a compact Hausdorff space connected components equal
quasi-components, so any given component has a relatively clopen
neighbourhood of diameter at most \(1+\eta\), for any \(\eta>0\).
Indeed first take a small metric neighbourhood of the component
and use the clopen separation from each point of its compact
complement, followed by a finite intersection. A finite clopen
cover and its disjoint refinement therefore split \(H_i\cap Q\)
into finitely many closed pieces of diameter at most \(1+\eta\).

If no point of \(Q\) belongs to three distinct \(H_i\), all these
pieces together form a finite closed cover of multiplicity at
most two. There is a sufficiently small thickening to a relatively
open cover with the same multiplicity, since each triple of closed
pieces has empty intersection and there are finitely many triples.
Its mesh can be made less than half the side of \(Q\), by choosing
\(\eta\) and the thickening small. The Brouwer mesh obstruction
in [OpenAI result 158, Section 7](https://github.com/openai/math/blob/main/preprints/The-Euclidean-plane-is-not-five-colorable-September-23-2026/build/sections/interfaces.tex)
contradicts such a cover. Thus every such square contains a point
in the closed supports of at least three colours.

This point need not be incident to an individual open tile of each
of its colours: a sequence of shrinking tiles can accumulate there.
The argument does not give two points of the same three-colour
palette at the separation required by the two-circle method.
