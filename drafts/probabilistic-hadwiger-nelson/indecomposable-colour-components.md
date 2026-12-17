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
