# A two-exceptional-edge criterion for the full plane problem

Suppose a finite drawing has chromatic number at least seven,
and every edge except at most two has length exactly one.
If there are two exceptions, require that both lengths are
at least \(1/2\), and that at least one of them is \(1/2\)
or has unit-chord rotation of irrational or odd finite
order. The unit-chord angle at radius \(r\) is
\[
 \phi_r=2\arcsin(1/(2r)).
\]
Under these hypotheses the plane has no proper six-colouring.
There is **no tolerance requirement** on either exceptional
length. The order condition here is an order of circle
rotation, not of an algebraic extension. No drawing
satisfying the hypothesis is presently supplied.

This is a different application of the probabilistic
averaging setup of
[Bourgeat, Heinrich, Melotti and Robert](https://people.csail.mit.edu/bthom/hadwiger.pdf):
we impose exact unit-edge avoidance and bound agreement at
other radii. It does not follow from a chromatic lower
bound with an interval of forbidden distances.

## Rotation estimate and a uniform strict gap

Work under a hypothetical weak measurable six-colouring,
as provided by [OpenAI result 158, Theorem 1.3](https://github.com/openai/math/blob/main/preprints/The-Euclidean-plane-is-not-five-colorable-September-23-2026/build/sections/transfer.tex)
if an arbitrary proper six-colouring exists.
At a base point \(x\) and radius \(r\ge1/2\),
put a marker on each direction for which the endpoint
on the radius-\(r\) circle has the colour of \(x\).
Two markers separated by \(\phi_r\) cannot both be
present almost everywhere: the corresponding endpoints
differ by a unit vector, and the change of variables
from the base point and orientation to the start and
direction of that unit edge preserves null sets.
Thus the average marker density is at most \(1/2\).

If \(\phi_r/(2\pi)\) has odd denominator \(n\) in
lowest terms, each orbit is an odd cycle and the
bound is \((n-1)/(2n)\). If it is irrational, a
marker set of measure exactly \(1/2\) would satisfy
\(g(\theta+\phi_r)=1-g(\theta)\) almost everywhere.
It is then invariant under the irrational rotation by
\(2\phi_r\), impossible for an indicator of measure
\(1/2\). For finite witness applications the strict
inequality also has a **uniform** gap (with no
numerical estimate here), as follows.

Fix a unit square of base points and a larger square
containing all the radius-\(r\) endpoints and all
of their unit neighbours. Suppose a sequence of weak
proper six-colourings has radius-\(r\) agreement over
the unit square tending to \(1/2\). Pass to weak
\(L^2\) limits of the colour indicators on the larger
square. Circle convolution at any fixed positive
radius, localized to these squares, is compact:
embed the larger square into a still larger flat
torus to avoid wrap-around and use the Bessel-multiplier
decay. Multiplication by the indicator of the base
region preserves compactness. Therefore all the
integrated correlations in this argument pass to the
limit, including the zero unit defect at the
possible chord start points.

The limiting functions \(f_i\) take values in the
simplex. Along each radius-\(r\) circle put
\(g_i(\theta)=f_i(x+r e^{i\theta})\). Their chord
products \(g_i(\theta)g_i(\theta+\phi_r)\) vanish
almost everywhere by the retained unit avoidance
and the same change of variables. In particular
\(g_i(\theta)+g_i(\theta+\phi_r)\le1\).
If its integral had average \(1/2\), equality would
hold in that pointwise inequality, so \(g_i\) would
be \(\{0,1\}\)-valued and antiperiodic, again impossible
in the irrational case. The limiting centre-weighted
mean \(\sum_i f_i(x)\int g_i\,d\theta/(2\pi)\) is
therefore strictly less than \(1/2\) for almost every
base point. This contradicts the assumed limit of
the square average and proves that there is a uniform
gap. Translation and averaging over squares yields
the same gap for large-square averages, up to a
vanishing boundary error.

## The even-order case \(r=1/2\)

At radius \(1/2\) use a regular hexagon of neighbours
around a base point \(x\). Let \(S\) be the number
of those neighbours having the colour of \(x\).
There is at most one in each opposite pair because
opposite neighbours are unit distance apart.
Among the \(S\) chosen neighbours let \(P\) count
unordered pairs separated by angle \(120^\circ\).
Then \(P\ge S-2\): if \(S=3\), two of the positions
have the same parity in the six-position order,
giving such a pair.

Take such a pair \(x+p,x+q\). The vector \(d=p+q\)
has length \(1/2\). Both \((x+p)+d\) and
\((x+p)-d\) are unit distance from \(x+q\)
(the differences are \(2p\) and \(-2q\)).
Thus neither can have the colour of \(x+p\).
So the opposite pair about \(x+p\) in the axis of
\(d\) has zero markers. The analogous failure holds
about \(x+q\). For any one of the six neighbours
there are two possible companions at \(120^\circ\),
giving distinct axes. Hence the \(P\) pairs give
\(2P\) distinct failures among twelve tests
(neighbour, candidate axis).

Average over the hexagon rotation and over base
points in large squares. If \(\alpha_R\) is the
radius-\(1/2\) agreement, the expectation of \(S\)
is \(6\alpha_R\). The expectation of a failed test
is \(1-2\alpha_R+O(1/R)\), since the test's two
ends are unit-separated and shifting the base by a
neighbour changes only the boundary strip. Taking
the same bounds in \(12(1-2\alpha_R)+O(1/R)
\ge 2(6\alpha_R-2)\) gives
\[
 \limsup_{R\to\infty}\alpha_R\le 4/9 .
\]
All unit comparisons here can be made simultaneously
almost everywhere under the finite shifts and rotation.

## Applying the bounds

Translate the drawing by a uniform point of a large
square and rotate it uniformly. Every exact unit
edge has monochromatic probability zero. For each
exceptional edge the translation of the base point
from the drawing origin changes the relevant agreement
average only by a boundary error. If there are two
exceptions, both agreement probabilities are at most
\(1/2+o(1)\), and at least one is bounded away
from \(1/2\). Their sum is less than one on a
sufficiently large square. Some placement therefore
has no monochromatic edge, a contradiction.

A single exceptional edge needs no length hypothesis
as long as its endpoints are distinct: if a drawing
with just that exception needs seven colours, its
underlying unit-distance graph forces that pair to
agree in every six-colouring. By rigid motions a
proper plane six-colouring would then be constant
on every pair at that nonzero distance. Two such
steps generate all sufficiently small displacements,
making the colouring constant everywhere.
