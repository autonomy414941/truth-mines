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

## Row heights varying from column to column

**Theorem.** In the preceding independent-column model, the
uniform positive liminf defect bound persists if each column has
its own arbitrary row height \(H_i>0\). Both palettes in a given
column have that column's height, and their aforementioned
phases remain independent. The other hypotheses are unchanged.
Thus allowing different row heights from column to column
does not open a zero-defect approximation route within the
fixed two-palette, wall-anchored tile geometry.

### Heights outside a compact active window

Call a column active if \(49/100\le H_i\le61/100\).
Every inactive column already gives an absolute positive defect
from one palette alone. For \(H_i<1/4\) the vertical-return
estimates above apply, requiring only a lower width bound and
the repeated same-colour row offset \(3H_i\). For
\(1/4\le H_i\le1/3\), compare to the next same-colour tile,
taking upward displacement sizes
\([3H_i-2/1000,3H_i-1/1000]\); horizontal and vertical
overlaps are bounded below by positive absolute constants.
For \(1/3\le H_i<49/100\), use upward sizes
\([99/100,199/200]\) against that next tile: the vertical
overlap is at least \(1/100\) and the horizontal overlap is
again bounded below. For \(H_i>61/100\) use a same-tile
vertical displacement of size in
\([605/1000,607/1000]\), with horizontal shift toward the
wall. The horizontal overlap is at least
\(4/5-\sqrt{1-(605/1000)^2}>0\). If \(H_i\le5/4\), the
vertical overlap of each row averaged over its source heights
is at least \((H_i-607/1000)/H_i\), uniformly positive.
If \(H_i>5/4\), every source height has a row boundary
farther than \(607/1000\) in one of the two vertical
directions, so the estimate holds at each source height.
In all the inactive cases that use height averages, the
period \(H_i\) of the same-tile or same-column estimate is
at most \(5/4\). Thus the lower bounds hold uniformly on
sufficiently long vertical windows, discarding incomplete
height periods in those cases.

### Two nearby neighbouring heights

Consider an active column with both neighbours active. Write
\(H\) for the source height and assume first that each
neighbouring height \(H'\) differs from \(H\) by at most a
small \(\delta\). For each source row in each palette,
choose the first target row of the same colour in the
relevant adjacent column whose bottom is at or above the
source row's bottom. Relative to the source bottom, this
is at \(\beta H'\) for \(0\le\beta<3\); the preceding
such row starts at \((\beta-3)H'\). Comparing these two
target intervals with the intervals with the same dimensionless
parameters and height \(H\) moves each endpoint by
at most \(4\delta\). Hence the distance of a source point
to their union is within \(4\delta\) of the ideal
common-height distance \(H d_{\beta-1}(t)\) from the
preceding proof.

Over a single source left row, the corresponding right
palette row index can change at most once, since the
palettes share height \(H\) within a column. At that
change the target offset parameter for the right palette,
considered modulo three, changes by at most
\(|1-H/H'|\): the source row bottom moves by \(H\),
and the matching target colour advances by one row of
height \(H'\) modulo its three-row period. The function
\(\beta\mapsto d_{\beta-1}(t')\) is 1-Lipschitz on the
circle of length three (its values at the endpoints
\(0,3\) are both zero). Thus the ideal distance may use a
single representative right-palette phase throughout the
source left row, at extra error at most \(2\delta\).

Let \(c_0>0\) be the minimum of the squared residual
integral for the common-height proof on its compact
parameter set. Each of the two cross-column width
constraints on a single source left row now differs from
one of those ideal constraints by at most \(6\delta\)
in the near-height case: distance-to-width conversion uses
\(\sqrt{1-s^2}\), with Lipschitz constant at most one
at these distances. Hence the positive endpoint residual
has \(L^2\) norm at least \(\sqrt{c_0}-12\delta\).
Choose a fixed sufficiently small
\(\delta_0>0\) so this is at least \(\sqrt{c_0}/2\)
whenever \(\delta\le\delta_0\), and so the displacement
intervals for measuring the squared violations remain
below \(1/\sqrt2\) in vertical magnitude. For example it
suffices to additionally impose \(\delta_0\le1/1000\);
the unperturbed distance is at most \(61/100\), the
distance error is at most \(6\delta_0\), and the small
test interval adds at most \(1/20\).
The target row height is at least \(49/100\), so the
same positive-overlap argument applies when moving into
one of the two target intervals. The result is a
uniform positive defect lower bound on each complete
source left row, including the corresponding source area
of the right palette.

### A separated neighbouring height

Now suppose one active neighbour has height \(H'\) with
\(|H-H'|\ge\delta_0\). Use the left palette if that neighbour
is on the right, and the right palette if it is on the left.
At a fixed relative height \(t\), as the source rows
advance the target same-colour vertical phase advances
by the circle rotation
\[
 \omega=\frac{H-H'}{3H'} \pmod 1.
\]
This is because the source row bottom advances by \(H\)
while the matching target row advances by \(H'\) modulo
\(3H'\). All possible representatives of this
rotation lie in a compact set separated from zero and
with absolute value less than \(1/12\).
Every such rotation, from every initial phase, hits the open
arc \((1/12,1/4)\): irrational rotations have dense orbits,
and a nonzero rational in this range has reduced denominator
at least 13, so the spacing of its orbit is smaller than
the arc length. The hitting time is uniformly bounded,
say by \(N-1\), by compactness of the set of rotation
steps and initial phases and openness of the hitting
condition. The hit places the source height in the
middle half of a target row of matching colour.

For that source palette, whenever the other palette's
width at the same physical height is at most \(49/50\),
the source width is at least \(L-49/50\). At a hit,
take a displacement toward the matching target column
with vertical size in \([0,H'/8]\), directed upward
within the target row. Its horizontal component is
sufficient to give overlap greater than \(1/100\)
at that height: \(\sqrt{1-(61/800)^2}>99/100\).
The recipient width is at least \(4/5\), so it does
not clip this overlap. This gives a positive constant
angular integral at one row in every block of \(N\)
rows, for each such \(t\). On the complementary set
of heights, the other palette's width exceeds \(49/50\).
Its intra-tile admissible width is everywhere at most
\(\sqrt{1-(49/200)^2}<97/100\), so its same-tile
angular overlap is uniformly positive at that height,
as in the preceding squared-violation proof.
These alternatives can be integrated in \(t\) (the
first uses the sum of hit indicators over a block, not
a common choice of hitting row). The two palettes in
the source column have the same height, so the other
palette's relative height at each such \(t\) is the
same modulo one in each source row. We obtain a
uniform floor after averaging any complete block of
\(N\) rows.

### Combining the columns

In a growing square, any complete column that is inactive
has the uniform first-case floor. Any complete active
column with both neighbours active has either the
near-height bound or the separated-height bound, uniformly
after discarding the incomplete source row or row block.
The height-period and block remainders in those arguments
are uniformly bounded; in the tall inactive case the
estimate is pointwise in height. The only other complete
columns are active with an inactive neighbour. Each inactive
column can account for at most two such columns. Hence
a positive fraction of the horizontal width (column widths
are in \([9/5,2]\)) is always covered by columns with
the uniform floor, up to the two outer column remainders.
This proves a uniform positive liminf in squares even for
nonperiodic sequences of heights and phases. In particular
no uniformity in the convergence of an irrational-orbit
equidistribution average was assumed.

## Independent heights, row orders and palette assignments on both sides

**Theorem.** The uniform positive liminf defect bound above also
holds if each side of each column may choose its own row height,
three distinct colours, period-three order of those colours,
vertical phase, and measurable width profile repeated on its rows.
The two sides of each column use disjoint triples and continue to
fill it with intervals anchored at the outside walls. The bounds
\([9/5,2]\) on column widths and \([4/5,1]\) on side widths
are retained.

This removes any need for globally fixed triples, globally fixed
cyclic orders, or a common height even between the two sides of
one column. It does not cover nonperiodic row orders or shapes that
are not wall-anchored intervals.

### Different heights within a column

If either side has height outside \([49/100,61/100]\),
the single-palette estimates above supply a uniform floor;
they do not depend on the opposite side. Suppose both heights
\(H_A,H_B\) are active and distinct. In physical height
coordinates the width on one side is complementary to the
width on the other, almost everywhere. Therefore both width
functions have both \(H_A\) and \(H_B\) as periods.

If the ratio is irrational, a bounded measurable function
with these periods is constant almost everywhere, by density
of the group of periods and local \(L^1\) translation
continuity. If the ratio in lowest terms is \(a/b\), then
\(D=H_A/a=H_B/b\) is a common period by Bézout's identity.
Both \(a,b\) are at least five: a nontrivial positive rational
strictly between \(4/5\) and \(5/4\), in lowest terms, has
numerator and denominator at least five. The bounds on the
active heights place the ratio in that interval.
In a row consisting of \(m\ge5\) repeats of length \(D\),
each fibre of the reduction modulo \(D\) has at least
\(\lfloor m/5\rfloor\ge m/10\) representatives in the
first and last tenths of the row: these two ends form a
single cyclic interval of length \(H/5\). Consequently
at least a tenth of the measure of the height set where
a given width is at least \(9/10\) occurs in the ends of
each row of its own palette. For constant profiles the
same assertion is immediate.

At such an end, the intra-tile constraint has upper width
at most \(\sqrt{1-(441/1000)^2}<899/1000\), since the
farther row boundary is at distance at least
\((9/10)(49/100)\). The squared-violation calculation
in the middle height range therefore bounds the defect
below by an absolute positive number per such height.
Because the two widths sum to at least \(9/5\), at every
physical height at least one is at least \(9/10\).
The frequencies of their high-width sets over their
respective periods thus sum to at least one, by averaging
over long vertical windows. Their row-period remainders
are uniformly bounded by \(61/100\); the positive
per-column floor therefore holds on all sufficiently
long windows, uniformly in the heights and profiles.

### Changes of row order or of palette

Among columns where both heights are equal and active,
first consider an interface with matching triples on
the two sides of the column decomposition, but opposite
cyclic order in one palette across the interface.
Matching that palette's colour to the adjacent column
now gives the phase increment
\((H+H')/(3H')\) modulo one, rather than
\((H-H')/(3H')\). All possible increments form a compact
subset of \((1/2,3/4)\); any rational there has reduced
denominator at least three. Every orbit therefore hits
the open arc \((-1/200,1/3+1/200)\) modulo one,
whose length exceeds \(1/3\), in uniformly bounded time
by the same compactness argument as before. At a hit,
the source height is within \(3H'/200<1/100\) of a
matching target row. Moving into it allows an interval
of vertical displacements of length \(1/100\) and
absolute size at most \(1/50\). The horizontal
component is then greater than \(99/100\). At source
heights where the other palette's width is at most
\(49/50\), the cross-column overlap exceeds \(1/100\);
at the other heights an intra-tile defect in that
other palette follows as in the separated-height case.
Thus whenever an opposite order occurs in the palette
used to compare a column to its neighbour, that column
has a uniform positive defect averaged over a bounded
number of its source rows. If the orders agree, cyclic
changes of the initial label are just changes of phase,
as already allowed.

If the left-palette triples differ across an interface
between two active equal-within-column constructions,
some colour is shared by the right side of the left
column and the left side of the right column.
Their tiles of this colour are anchored to the same
wall, but on opposite sides. At each height of a source
row of that colour, a matching target row is at vertical
distance at most its row height \(H'\): the gaps between
the target rows of that colour have length \(2H'\).
Choose a vertical displacement interval of length
\(1/100\) into the nearest matching row, all with
magnitude at most \(62/100\); the target rows have
length at least \(49/100\). Every corresponding
positive horizontal component \(c\) is between \(3/4\)
and \(1\). Two intervals of widths \(U,V\ge4/5\)
anchored to opposite sides of a common wall give
overlap of length \(\min(U,V,c,U+V-c)\ge3/5\)
for this displacement. The source colour in question
occupies one third of its palette's row heights. This
gives a uniform positive lower bound in the left
column over sufficiently long windows, independently
of the target phase or row order.

### Accounting

A column with an inactive height, or with two different
active heights, has its own defect lower bound. An
interface between the other columns with changing
triples supplies a lower bound in its left column.
Every column not in or next to one of these categories
has active equal-within-column heights and the same
triples as both neighbours. If an applicable neighbour
comparison reverses cyclic order, the preceding
rotation argument gives a lower bound there; otherwise
the previous variable-column-height theorem gives one.
Thus every column either has a uniform floor or is
next to a column with one. All estimates are uniform
on sufficiently long vertical windows, including the
degenerate-height cases from before, and the column
widths are bounded above and below. This gives a
uniform positive liminf over growing squares.

## Different measurable widths in every row

**Theorem.** The uniform positive liminf defect result still holds
when the horizontal width profile of each individual row is chosen
separately. The independent palette choices, row heights and phases
from the previous theorem are allowed, as are arbitrary orders of
the three labels repeated with period three. If all palette heights
lie in \([49/100,61/100]\), even the period-three colour order
can be dropped: each row may choose any of its side's three labels.
The model still requires that the two sides fill each column as
intervals anchored to their respective walls, and uses the same
bounds on column and side widths.

First retain the period-three colour order. The earlier estimates
for an inactive height or a change of the palette at a wall need
only the lower width bound on destination rows and the colour
order, not a repeated width profile. The finite-hitting
argument for a separated adjacent height or an opposite order
is also unchanged, with one point of bookkeeping: at each
hit, check the width of the *other* palette at that physical
height in the same source column. Either this width is at
most \(49/50\), giving the cross-column overlap, or it
exceeds \(49/50\), giving the same-tile overlap for that
other palette. Thus we do not need its width to agree from
one source row to the next. Summing over the bounded row
block for each relative height and then integrating proves
the same uniform lower bound.

It remains to handle an active column with matching triples
and corresponding cyclic orders at the interfaces used
for its two neighbour comparisons, where both neighbouring
heights differ by at most a small \(\delta\) from the
respective source-palette heights. Write \(H_A,H_B\) for
those two source heights. At physical height \(y\) let
\(m_A(y),m_B(y)\) be the distances to the more distant
boundaries of the source rows. For each side let \(d_A(y)\),
\(d_B(y)\) denote the distance to the nearer of the two
adjacent same-colour target rows selected as in the
nearby-height proof. These are physical distances.
The source upper width from the intra-tile constraint
is \(c(m_A(y))\), and that from the adjacent column
is \(L-c(d_A(y))\), where \(c(s)=\sqrt{1-s^2}\);
the right palette is analogous. As before, the four
squared positive width violations bound the summed
angular overlap below, and the widths at the same
physical height sum to \(L\). All relevant short
displacement intervals fit the destination row and have
semicircle derivative less than one when \(\delta\)
is sufficiently small.

If \(H_B\) exceeds \(H_A\) by at least \(\epsilon>0\),
consider \(m_B-d_A\). In each complete right row the
mean of \(m_B\) is \(3H_B/4\). In each complete left row,
the mean of \(d_A\) is at most \(3H_A/4+4\delta\), by
comparison to the ideal triangular displacement profile.
Incomplete rows at the ends affect these averages by
\(O(1/R)\), uniformly on windows of length \(R\).
Choosing \(\delta\) sufficiently small compared to
\(\epsilon\) and then \(R\) sufficiently large yields
a positive lower bound, depending only on \(\epsilon\),
on the mean of \((m_B-d_A)_+\). Whenever \(d_A<m_B\),
\[
 c(d_A)-c(m_B)
 =\frac{m_B^2-d_A^2}{c(d_A)+c(m_B)}
 \ge \frac{49}{400}(m_B-d_A),
\]
since \(m_B\ge49/200\). The two width constraints
from left cross-column and right intra-tile overlap
demand that their positive violations sum to at least
this difference. Squaring and integrating (or using
Cauchy--Schwarz for the positive vertical discrepancy)
gives a uniform positive defect. For \(H_A-H_B\ge\epsilon\)
exchange the roles.

Finally take \(|H_A-H_B|<\epsilon\), with \(\epsilon\)
small. On each complete left source row, parameterize
by \(t\in[0,1]\). The actual right row coordinate is
\[
 t'_B=\{\lambda+(H_A/H_B)t\},
\]
where braces mean fractional part and \(\lambda\)
is a row-dependent phase. Its ideal common-height
coordinate is \(\{\lambda+t\}\). Except on a set of
\(t\) of measure \(O(\epsilon)\) near a wrap point,
these coordinates differ by \(O(\epsilon)\).
At most three right source rows intersect this
left row. Between consecutive right rows the
right target phase changes by \(O(\delta)\) modulo
three; the ideal triangle-distance function is
Lipschitz in that cyclic phase. Together with the
\(4\delta\) physical-distance perturbation, this
shows that on the complement of the wrap exception
all four width constraints differ from a single
ideal common-height set of constraints by
\(O(\epsilon+\delta)\), with absolute constants.
The argument uses the ideal phase of one of the
right rows as reference, and common ideal height
\(H_A\); it does not compare width profiles at
different heights or in different rows. All
constraint endpoints are uniformly bounded also
on the wrap exception. The actual positive residual
therefore differs in \(L^2\) from the ideal residual
by \(O(\sqrt{\epsilon}+\delta)\), uniformly on
each left row. Take first \(\epsilon>0\) small
relative to the compact common-height residual
gap and then \(\delta>0\) small relative to both
that gap and \(\epsilon\). The ideal gap persists.
This gives the per-column lower bound in the
last near-height case without repeating profiles.
The same bounded-neighbour accounting proves the
liminf assertion.

To drop the cyclic order when all heights are active,
note that any two rows of one palette with the same
label and with index difference one or two already
give an absolute positive angular overlap integral.
For index difference one use vertical sizes in
\([79/100,80/100]\); the vertical overlap is at
least \(18/100\). For index difference two use
\([97/100,98/100]\); the vertical overlap is at
least \(36/100\). In both cases the horizontal
overlap of two intervals of widths at least \(4/5\)
at the same wall is positive uniformly. Thus a
repeated label within index distance two can be
charged to an actual positive defect in this
finite vertical region.

Partition the plane into blocks given by a single
column and a vertical slab of a sufficiently large
fixed length. For each block inspect the two palettes
in its column and both immediate neighbours,
including a fixed extra vertical margin on either
side of the slab (of length three, for example).
Any repeated label within index distance two in
the inspected rows supplies the preceding defect
charge. Otherwise each inspected label word follows
a period-three cycle, because its three consecutive
edges in the word give distinct labels and the
next label is then determined by the previous two.
Extend these local cycles hypothetically outside
the inspection window, leaving all widths and
palettes unchanged. The proof for periodic orders
just given supplies a uniform defect in the block
or a neighbouring column, using only a finite
vertical-window estimate. Its counted unit edges
are unaffected by the hypothetical extension:
their endpoints are within distance one in
height from the source window, and the extra
margin includes the needed complete rows.
Each defect contribution is charged by at most
a bounded number of blocks, since every inspection
uses only two immediate neighbours and a fixed
vertical enlargement. Summing over complete blocks
in large squares gives the positive uniform
liminf.

## Removing the pointwise width bounds

**Theorem.** In the immediately preceding model, the positive
uniform liminf defect bound persists with no lower or upper
bound on the individual side widths, and with columns of
arbitrary bounded widths \(L_i\ge9/5\). The upper bound on
column widths may depend on the construction; the defect floor
does not depend on that bound. The two side widths still sum
to the column width, and the two intervals remain anchored to
the respective walls. The permitted height and row-order
conditions are those of the preceding theorem.

The new ingredient does not require any row assumptions.
In a column \(i\), write \(r(y)\) for the width of one side
and \(e(y)=(r(y)-1)_+\) for its excess. For a square \(Q\),
use its completely covered columns and its complete vertical
bins of height \(1/2\). Within each such column, bin and side,
group the heights by colour. If \(y,y'\) belong to one group,
then \(|y-y'|\le1/2\). Choose the unit displacement with this
vertical difference and with horizontal component directed
away from the side's anchor, of magnitude
\(\sqrt{1-(y-y')^2}\). The horizontal overlap of the two
intervals of that colour is at least
\(\min(e(y),e(y'))\): it is the smaller of the starting width
and the part of the destination width beyond the horizontal
movement, if this part is positive. The direction measure
per unit vertical difference is at least one. All these
contributions are counted without multiplicity, since a
source point fixes its column, bin, side and colour.

For each group \(g\), let \(E_g=\int_g e(y)\,dy\).
By integrating the preceding overlap bound in the two
heights, and using layer cake and Cauchy--Schwarz, its raw
area-angle contribution is at least
\[
 \int_0^{L_i}|\{y\in g:e(y)>s\}|^2\,ds
 \ \ge\ E_g^2/L_i .
\]
Write \(E_Q=\sum_g E_g\) over all the complete columns and
bins in \(Q\). If \(Q\) has side \(2R\), then
\(\sum_g L_i\le6(4R)(2R)=12|Q|\). Weighted
Cauchy--Schwarz and normalization by \(2\pi|Q|\) yield
\[
 \frac{E_Q}{|Q|}\le
 \sqrt{24\pi\,p_Q},
\]
where \(p_Q\) is the mean monochromatic unit-edge defect of
the original construction with the source integrated in
\(Q\) and the destination anywhere in the plane.

Here is how to use this bound without changing the unit
edge length. Put \(L_i'=\min(L_i,2)\) and
\(\Delta_i=L_i-L_i'\). In the local horizontal coordinate
of the column, replace the left width \(a(y)\) by its
projection onto \([L_i'-1,1]\), and let the right width
be the remaining part of \(L_i'\). This copies the
two original side labels at every height; in particular
all height and order conditions survive. Since
\(L_i'\in[9/5,2]\), the two new widths belong to
\([4/5,1]\). If \(e_i(y)\) is the sum of the original
two excesses in column \(i\), then
\(\Delta_i\le e_i(y)\) and the change in the left
boundary's local coordinate has absolute value at most
\(e_i(y)\). Comparing old and new label sets in this
local coordinate and treating the removed end as blank,
the sum of the six one-dimensional symmetric differences
is at most \(4e_i(y)\). Place the shortened columns
consecutively, keeping a fixed single column wall as
horizontal origin for this reassembly.

For clarity, compare the unit-edge integrals over the same
finite consecutive set of complete source columns before
and after reassembly, and over the same vertical window.
Every unit edge is internal to a column or goes to an
immediately adjacent column, since every old or new
column has width at least \(9/5>1\).
For a fixed displacement and pair of column indices
\(i,j\), compare horizontal intervals for each common
label in their respective local coordinates at the
two relevant heights. The difference between the two
overlap lengths is at most the sum of the symmetric
differences of the two intervals. In addition to their
local changes estimated above, the relative horizontal
shift of the columns changes by zero if \(j=i\) and
by the removed width of one intervening column if
\(|i-j|=1\). Translating an interval by that amount
changes it by at most twice that amount in measure.
Summing over the six labels and at most three target
columns per source, the total difference of the two
unnormalized defect integrals is bounded by an absolute
constant times the integral of \(e_i(y)\) over the
source columns and their two immediate neighbours,
with the vertical window enlarged by one at each end.
Here the contributions of \(\Delta_i\) are absorbed
using \(\Delta_i\le e_i(y)\) at every height.
No regularity of the widths is needed for this
horizontal comparison.

Apply the comparison to all complete columns of
\(Q=[-R,R]^2\). For any fixed original construction
let \(M<\infty\) be its upper bound on column width.
The work just outside the complete columns and bins
contributes only \(O(MR+R)\) area, with quotient
tending to zero. The reassembled rectangle differs
from the square of side \(2R\) at the fixed origin
by at most \(O(MR)+2R\sum_i\Delta_i\) area, where
the sum is over the complete columns. Its last
term is also bounded by the integrated excess.
Using the estimate for \(E_Q\), the defect \(p_Q'\)
of the reassembled construction on that square
satisfies
\[
 p_Q'\le p_Q+C\sqrt{p_Q}+o(1)
\]
for an absolute constant \(C\); the \(o(1)\) may
depend on \(M\). The previous theorem gives a
uniform positive lower bound for \(\liminf p_Q'\).
Take a subsequence on which \(p_Q\) approaches its
liminf. The displayed inequality then forces a
uniform positive lower bound for that liminf as
well. This argument does not bound configurations
with unbounded column widths within a single
construction, and does not remove the lower bound
on column width.
