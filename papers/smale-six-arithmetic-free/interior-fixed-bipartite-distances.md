# Nine fixed cross distances exclude a vertical physical arc

**Author proof using the published classification of planar bipartite
flexes; not independently reviewed.** This is an endgame applicable
without the codimension-one normal line. On a hypothetical fixed-mass
physical arc, it suffices to show that every distance in one 3+3
cross block avoids zeros on its complex normalization. Those distances
are then constant, which by the argument below is impossible even if
all six within-block distances can vary. This does not assert that
the zero support is so contained on every codimension-two mass locus.

Let the six masses be positive; choose the translation/scale
normalization with multiplier one. Suppose a nonconstant physical
shape arc with fixed cross distances exists. One can take a
semialgebraic curve arc: the constraints with the specified cross
distances and positive distance variables are semialgebraic. Fix
one cross bar by orientation-preserving isometry; an open subarc
then gives a nonoverlapping flex in the sense of Kovalev–Orevkov,
[Complete bipartite graphs flexible in the plane, Theorem 1 and
Proposition 1(a)](https://doi.org/10.4213/sm9867e).
At each interior point the flex is Dixon I or Dixon II. If any
interior point is Dixon I, Proposition 1(a) detects it by identities
on the cross distances alone, so all points are Dixon I. Otherwise
all are Dixon II. The search for related central-configuration work
did not identify this fixed-cross-distance exclusion, but no
novelty claim is needed here.

## Dixon I: perpendicular force

Rotate and translate so the lines are the axes. The labels have
coordinates (x_i,0) and (0,y_j). All x_i^2 = A_i+t and
y_j^2 = B_j-t, since every x_i^2+y_j^2 is fixed. The common parameter
t varies, as otherwise continuity fixes all those coordinates.
Shrink the interval to avoid zero coordinates, with signs fixed.

The vertical acceleration equation at (x_i,0), including its
nonzero centre-of-mass term in these axes if present, is

    sum_j n_j (r_ij^(-3)-1/M) y_j = 0,

where n_j are the vertical-line masses and M is the total mass.
Distinct square-root functions sqrt(B-t) are linearly independent on
the interval. For at most three distinct B, the value and first two
derivatives at an interior point suffice: rescale each column by
(B-t)^(3/2) and rescale the derivative rows by -2 and -4 to get
columns ((B-t)^2,(B-t),1), with nonzero Vandermonde determinant.
Use only the first two rows for two groups, or one for one group.
Three distinct coordinates on the vertical line cannot share the
same square; among their square classes one is a singleton j.
Its nonzero mass forces r_ij^3=M for all three horizontal labels i.
Then their x_i^2 are equal; three distinct real x_i cannot have a
common square. Contradiction.

## Dixon II: the only two divergent energy terms cannot cancel

The two triples occupy corners of concentric axis-parallel
rectangles. The right-angle vertex of the first triple and its
two perpendicular sides fix the axes, their centre and the
ordering of the axes continuously; shrink the arc if necessary.
Use half-widths x,y of the first rectangle and u,v of the second.
All four are positive, and signs of the corner labels are locally
fixed. Each triple contains one horizontal and one vertical side.
The double difference of the four squared cross distances between
the two horizontal pairs is their displacement dot product times
a sign and factor 2. Hence xu is a positive constant; likewise yv.
Any one squared cross distance then fixes x^2+y^2+u^2+v^2=S.
Set X=x^2, Y=y^2, c=(xu)^2, d=(yv)^2. On the arc

    X+Y+c/X+d/Y=S,     X>0, Y>0, c,d,S>0.

If X is constant then Y satisfies a fixed quadratic and is
constant; both rectangles then have fixed shape. Thus X varies.
The curve F=(X+Y-S)XY+cY+dX=0 is irreducible over C. A factorization
of a cubic would contain a line factor. Its highest homogeneous
form is XY(X+Y), so the line must be X=r, Y=r, or X+Y=r.
Substitution rules out the first two (the quadratic term forces
r=0, with nonzero residual cY or dX). For X+Y=r the quadratic
term forces r=S, and then the residual is (d-c)X+cS, not identically
zero. This proves the arc dominates this *whole* irreducible curve.

The three squared distances internal to the first triple are
4X, 4Y and 4(X+Y). For the second they are 4c/X, 4d/Y and
4(c/X+d/Y). Adjoin the actual six positive distance roots of
these functions on the arc; their algebraic closure is an
irreducible finite function field extension of C(F). The identity
that U is constant holds in this field: at fixed multiplier one
the Newton equations are stationarity of U+I/2 and U=I, so the
differential of U vanishes on the arc. The nine cross terms in U
are constant. We need not assume that signed distances on the
whole complex curve have positive values.

Above X=0, take the branch where T=XY tends to -c. Indeed
T satisfies T^2+(X^2-SX+c)T+dX^2=0, and its derivative in T at
(X,T)=(0,-c) equals -c != 0. Extend that place to the actual
distance-root field (a finite extension). At the resulting pole
four internal squared distances diverge, while 4X and 4d/Y have
zeros of the same order. Their ratio (4d/Y)/(4X) tends to -d/c.
These are the only divergent inverse-distance terms in U. If
the terms a/r and b/s cancel at leading order, their residues
satisfy a*(leading s)+b*(leading r)=0 with a,b>0 the two mass
products. Squaring forces the ratio of the two squared leading
coefficients to be (b/a)^2>0, contrary to -d/c. Thus U has a pole,
contradicting its constancy on the same irreducible physical
distance component.

## Scope and use

For any specified positive masses and nine prescribed cross
distances of a 3+3 partition, the physical, multiplier-one shape
set is finite: otherwise semialgebraic dimension yields the arc
excluded above. In the Smale continuation proof it is not
necessary to produce constant anchors if the pole analysis can
instead put every varying-distance zero inside two fixed disjoint
triples. Applying this to an actual generic codimension-two
intersection still needs a partner classification and a weak
cross-zero exclusion; neither follows merely from two leading
ordinary triangles. The analytic geometry and Dixon input are
not formalized by FixedBipartiteDistances.lean.
