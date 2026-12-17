# Defect floor for complete six-colour waves

[O'Neill, Kirkby, Astra and Fable, *Six colours suffice for every
unit-distance graph with at most 10,689 vertices or 245,510 edges*,
24 November 2026](https://charlesponeill.com/maths-releases/hadwiger-nelson/hadwiger-nelson.pdf)
construct a periodic six-colouring with average monochromatic
unit-edge probability below \(4.07715\cdot10^{-6}\). This is an
upper bound on defect, not a proper six-colouring. Below we give a
matching-to-within-0.18% lower bound for their complete wave family,
including arbitrary measurable profiles. The family under
consideration is their Definition 4 with \(H=1/2\), \(\ell=0\),
\(9/10\le x\le1\), \(4/5\le r\le1\), and symmetries (W1), (W2)
almost everywhere. The endpoint relaxation here can only help
minimization. Other six-colour geometries are not covered.

**Theorem.** Every such complete wave has average monochromatic
unit-edge probability at least \(4.07\cdot10^{-6}\).

## Exact height objective

Let \(P(\theta)\) denote the monochromatic probability for a unit
displacement with argument \(\theta\), averaging over a period.
O'Neill et al.'s Lemma 10 gives, for \(0\le\theta\le\pi/2\),
\[
 xH P(\theta)=\gamma(\cos\theta,\sin\theta)
       +\gamma(2x-\cos\theta,|3/4-\sin\theta|),
\]
where \(\gamma(D,\delta)\) is the tile covariogram. The formula
extends to the measurable widths above by the same slicing
argument: each colour is a translate of the tile or reflected tile
over the fixed wave lattice; same-colour overlaps can only be from
one tile or a tile in the immediately adjacent column at the
indicated height. Boundary cases at equality have zero area.
The average probability is \(2/\pi\) times the integral in
\(\theta\) on that quadrant.

The slice bound in the proof of their Proposition 13 is actually
an equality here. A slice overlap at source height \(y\) and
vertical offset \(\delta\le y\) is
\(\min((r(y)-D)_+,r(y-\delta))\). For the first term a nonempty
height overlap requires \(\sin\theta\le1/2\), so \(D\ge\sqrt3/2\)
and \((r(y)-D)_+<4/5\). For the second term \(D\ge4/5\), so
\((r(y)-D)_+\le1/5\). Thus there is never clipping by the target
width. Moreover the second hinge vanishes if \(\sin\theta>3/5\),
so \(|3/4-\sin\theta|\le y\) can be replaced inside the integral by
\(\sin\theta\ge3/4-y\). Put
\[
 \begin{split}
 F(x,y,a)={}&\int_0^{\arcsin y}(a-\cos\theta)_+\,d\theta\\
 &+\int_{\arcsin(3/4-y)}^{\pi/2}(a-2x+\cos\theta)_+\,d\theta .
 \end{split}
\]
Then the exact objective is
\[
 \overline p=\frac4{\pi x}\int_0^{1/2} F(x,y,r(y))\,dy .
\]
No smoothness or role of piecewise-linear breakpoints is used.

For \(0\le y\le1/8\), fold the height integral into the four
arguments \(y,1/2-y,1/4-y,1/4+y\). At the first two heights the
width is \(a=r(y)\), and at the other two it is \(2x-a\).
For fixed \(x\), these heights may be optimized together pointwise
over \(2x-1\le a\le1\). This is a convex scalar optimization,
since the hinge is convex in its affine argument. The integrated
optimal numerator is convex in \(x\) by joint convexity and the
convex height-wise feasibility constraints. This explains why the
experimental search can use univariate convex minimization at each
height and then search \(x\); the theorem does not rely on that
optimization succeeding.

## Certificate

Partition the base interval \([0,1/8]\) into \(N=32768\) equal
cells. In each cell, for each of its four corresponding height
ranges choose a rational test interval inside each of the two
angle integrals (allowing an empty interval). The first test
interval must end at an angle whose sine is at most the minimum
height in that range. The second must begin at an angle whose
sine is at least \(3/4\) minus that minimum height. Thus the
chosen intervals are valid simultaneously for every height in the
cell. On each they give affine lower bounds: simply use the
unclipped integrand. Nothing requires it to be nonnegative for
other choices of \(x,a\).

All endpoints are integer multiples of \(10^{-12}\). Trim the
intervals so the total length in the first two height ranges
equals the total length in the other two. Then the coefficient of
the unknown width \(a\) cancels identically, cell by cell. The
remaining terms are affine in \(x\), with constant contribution
given by sines at interval endpoints. Directed truncation of the
alternating Taylor series, in integer units of \(10^{-28}\), both
checks the required height inequalities and bounds the affine
constant from below. The result is a single certified affine
minorant \((A x/10^{12}+B/10^{28})/(8N)\) for the height
integral. After division by \(x\), the minimum of the minorant
on \([9/10,1]\) is at an endpoint; use \(355/113>\pi\) in the
final comparison. These last comparisons are integer arithmetic.

Run the certificate with no external dependencies:
\`\`\`sh
node drafts/probabilistic-hadwiger-nelson/verify-complete-wave-floor.cjs
\`\`\`
nonempty intervals and certified the claimed threshold; the
rational affine bound before replacing \(\pi\) corresponds to
approximately \(4.07208958\cdot10^{-6}\). The floating-point
optimization and inverse trigonometric calls in the program
merely propose intervals; none can make the checker accept an
invalid lower bound.

For a partial wave with blank density \(\beta\) in the same family,
filling its blank strips by the complete wave with the same
\(x,r\) changes edge outcomes only if some endpoint was blank,
an event of probability at most \(2\beta\). Thus its defect
plus \(2\beta\) is at least \(4.07\cdot10^{-6}\). Neither
more complicated profiles in this fixed geometry nor partial
profiles with vanishing holes can produce the defect-zero
sequence that would imply a proper six-colouring by the
finite-witness duality. This is a restriction of the proposed
approximation route, not a lower bound for arbitrary
periodic or arbitrary measurable six-colourings.

## Allowing arbitrary row height and column stagger

The sharp bound above is for the published family. The weaker
uniform obstruction below also lets the row height and the
adjacent-column vertical offset vary freely.

**Theorem.** In the same two reflected palettes with three row
labels apiece, let \(H>0\) and let the vertical phase of the
\(i\)-th column be \(i\tau\) for any real \(\tau\). Keep
\(9/10\le x\le1\), \(4/5\le r\le1\), and
\(r(H-y)=r(y)\), \(r(y+H/2)=2x-r(y)\), with the wave heights and
identities understood modulo the height period. Then the complete
colouring has mean monochromatic unit-edge probability at least
\(10^{-12}\). In particular varying \(H\) or \(\tau\), even
by an unbounded or degenerating sequence, does not give defect
tending to zero. The claimed constant is not an estimate of
the optimum in this larger family.

Write \(T=\{(v,y):0<y<H,\ 0<v<r(y)\}\). Each colour is a
translate of its tile or reflected tile over the lattice
\(\mathbb Z(2x,\tau)+\mathbb Z(0,3H)\). For each source tile,
integrate the overlap with any chosen same-colour target tiles
over the full circle of displacement directions, omitting other
target tiles if desired. These contributions are nonnegative and
add without multiplicity. The normalization factor for the six
colours together is \(1/(2\pi xH)\), since the lattice has
covolume \(6xH\), and the two tile types have equal angular
integrals by reflection.

Suppose first that \(1/4\le H\le5/8\). In an adjacent column,
there is a same-colour copy of \(T\) at horizontal separation
\(2x\) and a vertical separation of modulus \(h\le 3H/2\).
By reflecting heights and displacement angles, it suffices to
consider height shift \(h\ge0\). At a source height \(y\) and
vertical displacement \(t\in[-1,1]\) directed into that column,
the horizontal shift is \(c(t)=\sqrt{1-t^2}\). The target tile
contains exactly the useful horizontal interval of length
\((r(y)-2x+c(t))_+\) when \(h-y<t<h+H-y\): the apparent
clipping by the target width is absent because the overlap is
at most \(1/5<4/5\). On weighting by \(1/c(t)\) for angular
integration, the kernel is
\[
 k_y(t)=\left(1-\frac{2x-r(y)}{\sqrt{1-t^2}}\right)_+ ,
\]
extended by zero outside \((-1,1)\). It is even and
nonincreasing in \(|t|\). Its integral over an interval of
length \(H\) is nonincreasing in the absolute value of the
interval centre, as is seen by comparing the two end strips
under a shift away from zero. Now
\[
 |h+H/2-y|\le 2H-y \qquad (0\le h\le3H/2,\ 0\le y\le H).
\]
Consequently the integrated adjacent-tile contribution is
at least the one for a single copy at height shift \(3H/2\).
We can use either sign for this reference shift, by reflection.

Put \(f_H(y)=\sqrt{1-(H-y)^2}\) for \(0\le y\le H/2\).
If \(r(y)-f_H(y)=g>0\), use a same-tile displacement of
vertical size \(s\) in \([H-y-g/4,H-y]\), upward and
horizontally left. Its overlap in the source horizontal
coordinate has length at least \(g/2\): the horizontal
component magnitude varies from \(f_H(y)\) by at most \(g/4\),
and the shifted points have horizontal coordinate less than
\(4/5\). Here \(g<1/4\) and \(|dc/ds|<1\) on the relevant
interval. If instead \(f_H(y)-r(y)=g>0\), use source height
\(y'=H/2-y\) for the reference adjacent tile at vertical shift
\(-3H/2\). The symmetry gives \(r(y')=2x-r(y)\).
Take downward vertical size \(s\) in
\([H-y,H-y+g/4]\) and rightward horizontal size \(c(s)\).
The target height is within \(g/4\) of \(H\), and the useful
horizontal interval again has length at least \(g/2\):
at the first endpoint its length is \(g\), and the horizontal
size decreases by at most \(g/4\) over the interval. Endpoints
of these intervals do not matter. In both cases the angular
measure is at least the \(s\)-interval length. Thus the sum
of same-tile and one adjacent-tile angular overlap integrals
is at least
\[
 \frac18\int_0^{H/2}(r(y)-f_H(y))^2\,dy
 \ \ge\ \frac1{32}\int_0^{H/2}
       (2x-f_H(y)-f_H(H/2-y))^2\,dy .
\]
In the last step pair each height with its reflected half-period
partner and use the elementary sum-of-squares inequality.

With \(z=y/H\), the sum \(M_H(z)=f_H(Hz)+f_H(H/2-Hz)\)
is symmetric around \(1/4\), and \(M_H''\le-2H^2\).
Thus every value on \([7/32,9/32]\) exceeds every value on
\([0,1/32]\) by at least
\(H^2((7/32)^2-(1/32)^2)\ge3/1024\). On at least one
of these two intervals the deviation from \(2x\) is everywhere
at least \(3/2048\). The resulting normalized lower bound is
\[
 \overline p\ \ge\
 \frac1{64\pi x}\cdot\frac1{32}\left(\frac3{2048}\right)^2
 \ >\ 10^{-12}.
\]

For completeness the tails of the height range do not need angle
optimization. In the following estimates, a vertical movement of
size \(s\) has horizontal movement magnitude
\(\sqrt{1-s^2}\); its angular measure is at least \(ds\).
The source and target horizontal intervals have overlap at
least \(4/5-\sqrt{1-s^2}\) whenever their horizontal base
coordinates are the same.

* If \(H\ge5/8\), use same-tile moves of size
  \(s\in[61/100,62/100]\). The vertical overlap is at least
  \(H/125\), and the horizontal overlap exceeds \(1/200\).
* If \(H\le1/50\), there are at least \(1/(25H)\) multiples
  \(s_0=3kH\) in \([18/25,9/10]\). For each such vertically
  repeated same-colour tile use \(s\in[s_0,s_0+H/4]\).
  These intervals are disjoint; vertical overlap is
  at least \(3H/4\) and horizontal overlap exceeds \(1/10\).
* If \(1/50<H<1/4\), take \(s_0=3H\lfloor1/(3H)\rfloor\).
  If \(s_0\ge13/20\), use
  \([s_0-H/10,s_0-H/20]\). Otherwise the floor is one
  and \(H>1/6\); use \([s_0+19H/25,s_0+4H/5]\).
  In both cases all \(s\) are at least \(5/8\), the
  interval has length at least \(H/25\), and the vertical
  and horizontal overlaps are at least \(H/5\) and
  \(1/100\), respectively.

All three estimates, after multiplying the overlap lengths by
angular measure and dividing by \(2\pi xH\), are larger than
\(10^{-12}\). As before, a partial wave with the same \(H,\tau,x,r\)
and blank density \(\beta\) has defect plus \(2\beta\) at least
this floor. No general six-colouring is assumed to have the two
reflected palettes, the complementary width condition, or a
fixed common row height.

## Independent left and right profiles and independent columns

**Theorem.** Fix two disjoint palettes of three colours, used on the
left and right, respectively, in every column. Allow every column
its own width \(L_i\in[9/5,2]\), and each palette in each column
its own independent vertical row phase. Keep a common row height
\(H>0\) and the same cyclic order of the three labels of each
palette in all columns (a cyclic relabelling is absorbed by a row
phase). In either palette, take independent measurable tile widths
in \([4/5,1]\) as functions of the normalized position within the
row, repeated across its rows. The two palettes fill each horizontal
slice of the column by intervals anchored to their respective
outside walls. There is a universal positive lower bound for the
liminf of the mean monochromatic unit-edge defect in large squares,
uniform over \(H\), all such profiles, widths and phases. No relation
between the two profiles, other than filling the column, is imposed.

The tails \(H<1/4\), \(H>5/8\) follow from the preceding same-tile
and vertical-return estimates using only one palette in each
column. Those estimates used the bounds on the tile width, not
profile reflection or symmetry. For the middle range we give a
per-column obstruction.

For a given column, use \(t\in[0,1]\) for the relative height in
the left palette's row and put \(t'=(t-\lambda)\bmod 1\) for
that in the right palette, where \(\lambda\) is the relative
phase of the rows modulo one. Write \(a(t),b(t')\) for the widths
and \(L\) for this column width, so \(a(t)+b(t')=L\) almost
everywhere. A single tile gives a constraint with zero-defect
upper width
\[
 f_H(t)=\sqrt{1-H^2\max(t,1-t)^2}.
\]
Indeed, choose a vertical displacement toward the more distant
horizontal row boundary. If the width exceeds \(f_H(t)\) by
\(g>0\), choose vertical sizes from
\(H\max(t,1-t)-g/4\) to \(H\max(t,1-t)\) and horizontal shift
toward the anchored wall. The horizontal overlap length is at
least \(g/2\) for every chosen size, because the destination
width is at least \(4/5\) and the magnitude of the derivative
of \(s\mapsto\sqrt{1-s^2}\) in that range is below one.
The angular overlap integral at that height is at least \(g^2/8\).

For the left palette, use the next column to the right; for the
right palette, use the next column to the left. In each case the
separation of the relevant anchored walls is \(L\). For either
palette the same-colour row bottoms of the target column have,
relative to the source tile's bottom, offsets
\(H(\beta+3k)\), with \(0\le\beta<3\), \(k\in\mathbb Z\).
The two target rows with offsets \(H\beta\) and \(H(\beta-3)\)
give the minimum unsigned vertical displacement from height
\(Ht\) into either of them:
\[
 H d_\phi(t),\qquad
 d_\phi(t)=(1-|t-\phi|)_+,\qquad \phi=\beta-1\in[-1,2].
\]
In fact the two respective distances are \(H(\beta-t)_+\)
and \(H(2+t-\beta)_+\), whose minimum gives the formula.
Use this calculation separately for the left and right palette;
write their phases as \(\phi_A,\phi_B\). The cross-column
zero-defect upper width in the source palette is
\[
 L-G_{H,\phi}(t),\qquad G_{H,\phi}(t)=\sqrt{1-H^2d_\phi(t)^2}.
\]
If the width exceeds this upper width by \(g>0\), vary the
vertical displacement into a minimizing target row by a
length-\(g/4\) interval, staying within \(g/4\) in magnitude
of the closest displacement. If this closest displacement is
zero, take either side of zero with sufficient length into the
row. This is possible since \(H\ge1/4\) and \(g\le1/5\).
The horizontal displacement is directed toward the adjacent
column. As above, the overlap length is at least \(g/2\):
the destination horizontal coordinate relative to its wall is
in \((0,1/5]\), and \(H+g/4\le27/40\), where the magnitude
of the semicircle derivative is still less than one. The
angular overlap integral at the fixed source height is again
at least \(g^2/8\).

In terms of the width \(a(t)\), the four upper constraints
from these two overlap mechanisms on the two palettes require
\[
 \max\{L-f_H(t'),G_{H,\phi_B}(t')\}
 \ \le a(t)\le\
 \min\{f_H(t),L-G_{H,\phi_A}(t)\}.
\]
Let \(D(t)\) be the positive part of the lower endpoint minus
the upper endpoint in this purported interval. For any actual
width, the sum of squares of its four constraint violations
is at least \(D(t)^2/2\); use the two constraints attaining
the endpoints. The four measured overlaps are valid lower
bounds when added: source palettes are disjoint, and for a
source in a given palette the same-tile and adjacent-tile
target events are disjoint. Dividing by the column area \(LH\)
per height period and by \(2\pi\) shows that its mean
monochromatic probability is at least
\(\int_0^1 D(t)^2\,dt/(64\pi)\).

There is a uniform positive lower bound for this last integral.
It is continuous in the finite compact parameters
\((H,L,\lambda,\phi_A,\phi_B)\), by bounded convergence away
from the finitely many wrap points of \(t'\). If the integral
were zero, then
\[
 G_{H,\phi_A}(t)\le f_H(t'),\qquad
 G_{H,\phi_B}(t')\le f_H(t)
\]
almost everywhere. Equivalently
\(d_{\phi_A}(t)\ge\max(t',1-t')\) and
\(d_{\phi_B}(t')\ge\max(t,1-t)\). The right-hand sides have
integral \(3/4\). The function \(d_\phi\) has integral at most
\(3/4\) on \([0,1]\), with equality only at \(\phi=1/2\)
(on \([0,1]\) the integral is \(3/4-(\phi-1/2)^2\);
outside that parameter interval it is at most \(1/2\)).
Thus both phases must be \(1/2\) and both inequalities must be
equalities. Comparing the unique minima modulo one of the
two continuous triangular profiles then gives \(\lambda=1/2\).
Substituting gives \(a(t)=f_H(t)\) and \(b(t')=f_H(t')\),
so \(f_H(t)+f_H(t-1/2\bmod1)=L\) almost everywhere. On
\([0,1/2]\) the sum is strictly concave, a contradiction.
Compactness now supplies the required positive uniform floor.

Finally the unit-defect integral in each column repeats with
period \(H\) in the vertical coordinate, because translation
by \(H\) applies the same cyclic permutation of colour labels
throughout the construction. In a growing square discard the
at most two partially covered columns and the incomplete
vertical height periods; their area fraction tends to zero
for any fixed member of the family. The per-column floor and
the bounds on the column widths prove the asserted liminf.
This proof requires neither vertical phase coherence between
columns nor periodicity in the horizontal coordinate. It does
retain common horizontal rows of height \(H\), fixed palette
assignment by side, and intervals anchored at the column walls.
