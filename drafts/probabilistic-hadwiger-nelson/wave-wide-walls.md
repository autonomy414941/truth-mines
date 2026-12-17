# Arbitrary middle strips do not repair the wave torus with seven colours

Fix the wave torus with periods \((L,3/4)\) and \((0,3/2)\),
where \(L=923677693607/500000000000\). In the column
\(0\le x<L\) require only that each horizontal slice of
each of the two outer wall strips, of width \(\rho\), is
monochromatic, where
\[
 (L-\sqrt7/4)/2 < \rho\le 2/3 .
\]
For example \(\rho=3/5\) is allowed; its middle strip
has width about \(0.647\). The two labels may depend
arbitrarily on height; the entire middle strip may be
coloured arbitrarily, with no bound on its number of
regions or horizontal cuts. There is no proper colouring
of this architecture with at most seven labels. Moreover
its infimum mean defect over measurable seven-colourings
is positive. The earlier eight-colour one-cut construction
has each wall width larger than \(2/3\), so eight is
attainable. The fixed wall hypothesis still excludes
arbitrary colourings of the torus and of the plane.

## Wall palettes and pointwise capacity

The two wall palettes are disjoint: if the same label
occurs on opposite walls, take a vertical gap at most
\(3/4\) by lifting. The available horizontal differences
include the open interval from \(L-2\rho\) to \(L\),
which contains \([\sqrt7/4,1]\) in its interior, so
a unit pair results.

Put \(\tau=1/2\) and \(\epsilon=3/16\). On each wall,
the three heights \(y,y+\tau,y+2\tau\) must have
distinct labels by vertical unit steps modulo \(3/2\).
Moreover, any two heights with shorter circular
distance in \((\tau,\tau+\epsilon)\) have distinct
labels on the wall. Indeed, write the distance as
\(\tau+\delta\); the complementary lift requires a
horizontal gap \(\sqrt{2\delta-\delta^2}\), smaller
than \(\sqrt{87}/16<\rho\). This last exclusion
also holds between closures of identical-label height
sets when the tested distance is strictly inside the
forbidden interval.

At least three non-singleton wall labels are needed
on each side, by the vertical triangles after
discarding the finitely many singleton heights and their
\(\tau\)-translates. On a wall with exactly three
non-singleton labels, the ordinary labels have a forced
band structure. Let \(\pi_y\) be the permutation
listing the labels at \(y,y+\tau,y+2\tau\), and let
\(C:k\mapsto k+1\bmod3\) act on the three slots.
If \(0<\delta<\epsilon\), the forbidden height
differences imply that
\(\pi_y^{-1}\pi_{y+\delta}C\) has no fixed slot.
It is therefore \(C\) or \(C^2\), so the permissible
increments \(\pi_y^{-1}\pi_{y+\delta}\) are \(I\) and
\(C\). This reasoning applies between the surviving
heights, a dense invariant set under \(\tau\).

Locally on an interval of length less than \(\epsilon\),
there can be at most one change of phase on this dense
set: three distinct successive phases would give a
forbidden \(C^2\) increment, and a return after a
single increment is likewise forbidden. If both
phases occur, their sets are separated by one point,
with the order prescribed by \(C\). The resulting
jumps are at least \(\epsilon\) apart; a jump can take
either of its two phase values at the jump height.
Since \(\pi_{y+\tau}=\pi_y C\), the set of jumps has
period \(\tau\), and the number of jumps in a period
is \(1\bmod3\). There cannot be four, since
\(4\epsilon>\tau\). Thus there is exactly one jump
each half-unit, and the three labels fill the interiors
of three half-unit bands, off the discarded heights.
The argument also works on a dense invariant set of
density heights in the measurable setting.

For any left wall label \(i\), write \(D_i(y)\) for the
maximum of the shorter circular distances from \(y\)
to the closure of its height set. A point of label \(i\)
at \((x,y)\), with \(0\le x\le L-\rho\), must satisfy
\[
 x\le B(D_i(y)),\qquad
 B(D)=\min\{\sqrt{1-D^2},\
                L-\sqrt{1-(3/4-D)^2}\}.
\]
For the first bound use a same-column wall point at
vertical distance arbitrarily close to \(D_i\). A strict
violation lets its horizontal position be
\(x-\sqrt{1-d^2}\), in the interior of the left wall:
its upper bound is \(L-\rho-\sqrt7/4<\rho\).
For the second bound use the left wall in the column
to the right, whose same-label height set is shifted
by \(3/4\); the minimum circular vertical distance to
that shifted set is \(3/4-D_i\). A strict violation
lets the wall point have horizontal coordinate
\(x+\sqrt{1-d^2}-L\) relative to its wall, positive
and at most \(1-\rho<\rho\).
The right wall has the reflected capacity
\(L-x\le B(D_i(y))\). A label belonging to one wall
palette cannot already occur on the opposite wall,
so these ranges suffice.

Assume the left wall has three full bands, with
boundaries \(a_0,a_1,a_2\) spaced \(1/2\). Define the
period-\(1/2\) functions
\[
 d_L(y)=1/4+\operatorname{dist}(y,\{a_0,a_1,a_2\}),\qquad
 S_L(y)=\sqrt{1-d_L(y)^2},
\]
where distance is circular. At an interior height the
left label of that band has \(D_i(y)=3/4-d_L(y)\)
and so is unavailable for \(x>L-S_L(y)\).
Every other left label has \(D_i(y)\ge1/2\), so is
unavailable for \(x>\sqrt3/2\); since
\(\sqrt3/2+\sqrt{15}/4<L\), this covers all left
labels in \(x>L-S_L(y)\). Such heights may be used
off the finitely many left band boundaries.

If both walls have three full bands, the same argument
gives the reflected capacity \(x\ge S_R(y)\) for all
right labels. A closest pair of left and right
boundaries has separation at most \(1/4\); at its
midpoint \(d_L,d_R\le3/8\). Thus \(S_L+S_R>L\)
since \(\sqrt{55}/4>L\), and the gap persists on
an open set of heights. The middle region between
\(L-S_L(y)\) and \(S_R(y)\) cannot use any of these
six labels. If there is one spare label, this same
gap occurs at \(y\) and \(y+1/2\), with the same
horizontal interval; the spare label there gives a
vertical unit pair modulo the torus. One can avoid
the finitely many exceptional wall heights throughout.
This disposes also of any singleton wall label,
since then there are at most six non-singleton labels,
three on each wall.

## The three-plus-four wall case

It remains to consider the case of exactly three left
and four right wall labels, none singleton; this uses
all seven colours. At every non-boundary height some
right label must satisfy \(B(D_i(y))\ge S_L(y)\).
Otherwise the two successive capacity constraints
leave a nonempty open horizontal gap. By continuity
of the distance functions and finiteness of the
palettes this necessity holds also at the left
boundaries. There \(S_L=\sqrt{15}/4\), so the first
term of \(B\) forces \(D_i(a_j)\le1/4\): the
chosen right label has its height-set closure confined
to the cell \([a_j-1/4,a_j+1/4]\).
There are three distinct such hosts. A shared host
for two left boundaries would have its height set
confined to the single common endpoint, excluded here.

Replace each host height set by its closed interval
hull inside its cell, and let \(J\) be the closure of
the fourth label's height set, without taking a hull.
The host hulls together with \(J\) cover the circle.
A positive gap between consecutive host hulls contains
the midpoint between their cells in its closure.
The fourth label covers every such gap, so \(J\)
contains its midpoint. There cannot be three positive
gaps: their midpoints are spaced \(1/2\), and a point
of \(J\) arbitrarily close to, but different from, one
midpoint would then have forbidden shorter distance
in \((1/2,1/2+\epsilon)\) from one of the other two.

At any test height \(y=a_j\pm1/8\), we have
\(S_L=\sqrt{55}/8\). A right label satisfying the
required capacity there must have \(D_i(y)<3/8\):
if \(D_i(y)\ge3/8\), the second term of \(B\) is
at most \(L-\sqrt{55}/8<\sqrt{55}/8\).
The following cases contradict the requirement.

* With no positive gaps all three hosts fill their cells;
  each has \(D_i(y)\ge3/8\) at every test height. Choose
  a point of the fourth label's height set. Among the
  six equally spaced test heights one lies at circular
  distance at least \(5/8\) from it.
* With one positive gap, take the centre of the host
  not adjacent to it as the origin. Its cell is full
  and the gap midpoint is \(3/4\). At \(y=1/8\) this
  central host, the host to the left (its touching
  endpoint is \(-1/4\)), and the fourth label (whose
  closure contains \(3/4\)) all have \(D_i\ge3/8\).
  The remaining host, in \([1/4,3/4]\), could rescue
  the test only if its entire height-set closure lies
  strictly below \(1/2\). The reflected test at
  \(y=-1/8\) similarly requires the host in
  \([3/4,5/4]\) to lie strictly above \(1\).
  These two requirements would force the fourth
  label to cover a whole interval from below \(1/2\)
  to above \(1\), containing a forbidden pair of
  heights.
* With two positive gaps, rotate the height origin so
  their midpoints are \(1/4\) and \(3/4\), both in \(J\).
  The set \(J\) cannot include points immediately to
  the left of \(1/4\) or to the right of \(3/4\), since
  the distance to the opposite midpoint would lie in
  the forbidden interval. The two outside hosts must
  therefore reach their adjacent gap midpoints; their
  remaining ends meet at the third midpoint, since
  that gap is not positive. The outside hosts thus
  fill their cells as interval hulls, and their hull
  endpoints are in the closures of the label sets.
  At \(y=-1/8\) both full hosts have \(D_i\ge3/8\),
  the fourth label has its point \(3/4\) at greater
  distance, and every point of the remaining host
  cell \([1/4,3/4]\) lies at circular distance at least
  \(3/8\).

This proves the exact obstruction.

## From exact obstruction to a uniform measurable floor

The proof also forbids a measurable zero-defect layout.
Indeed zero average implies zero monochromatic
correlation at every fixed unit translation by
continuity in displacement. The Lebesgue density
representatives therefore form a proper partial colouring:
two same-colour density points separated by a unit
translation would force positive correlation in a small
common ball. Every interior point of a wall slice at
a density height of its label is a density point of
that planar colour. Central points are density points
of their colours almost everywhere. Run the preceding
argument with the essential wall height sets. Wall separation, forbidden height differences, and the
three-label band argument use only these representatives. The capacity inequalities are necessary
almost everywhere, and the horizontal gap tests extend
to all the indicated heights by continuity of the
distance functions through non-boundary heights. In the
three-plus-three case the open gap has positive area
and coincides with its vertical half-period translate,
so the seventh colour cannot fill it even almost
everywhere. The three-plus-four proof uses only closures
of the essential wall height sets, which still cover
the height circle.

Finally consider a measurable sequence of such layouts
with mean defect tending to zero. Take weak \(L^2\)
limits of its colour indicators. The period-torus circle
operator is compact, so the limiting simplex-valued
layout has zero relaxed defect. On each fixed wall its
coordinates are independent of \(x\), a weakly closed
linear condition. Select the first positive limiting
coordinate on each wall as a function of \(y\), and
select any positive coordinate in the central region.
The selected indicator colouring still has zero defect
because each retained label lies in the positive support
of its limiting coordinate. It retains the wall
architecture, contradicting the preceding result.
Thus there is a common positive lower bound, not
quantified here. In contrast to the one-cut estimate,
no bound on the complexity of the central region
enters the proof.

## Six colours fail with walls of width \(0.46\)

For six colours the width can be reduced much further
without any assumptions on wall palettes or band phases.
Put
\[
 H=3/2,\qquad D=3/4-\sqrt{1-(L/2)^2},\qquad
 \rho_*=(L-\sqrt{1-D^2})/2 .
\]
For \(\rho_*<\rho\le2/3\) there is no proper six-colouring
in this architecture, and there is a uniform strictly
positive average defect for measurable six-colourings.
Here \(\rho_*\) is about \(0.458534\), so \(\rho=23/50\)
works. This allows arbitrary colour patterns on a middle
strip comprising about half of the total width.
The conclusion for seven colours does not follow at
this smaller wall width.

To prove this, use a uniform cyclic grid of heights of
step \(h=H/N\), with \(N\) a large multiple of three, on
the two walls and on the central line \(x=L/2\).
Multiply counts of grid heights by \(h\). An occurrence
on a wall means the colour of its entire wall slice.
For each label \(i\), let \(M_i\) be its total count
on both walls and let \(Z_i\) be its count on the centre
line. Thus \(\sum_i(M_i+Z_i)=3H\). The vertical
triangles give a bound of \(1/2\) for any label's count
on any single one of the three lines. In particular
at least three labels are used on the centre line.

Put
\[
 d_0=\sqrt{1-(L-2\rho)^2},\qquad r=2D,\qquad
 C=\max\{1/2,H-2d_0\}.
\]
If a label occurs on both walls, its two sets of grid
heights must be cross-separated by at least \(d_0\) in
shorter circular distance. Otherwise a vertical lift
gives a horizontal unit component strictly between
\(L-2\rho\) and \(L\), which is realized by a pair of
interior wall points. Expand one label set by all grid
steps of magnitude at most \(k\), where \(k\) is the
largest integer with \(kh<d_0\). The expanded set is
disjoint from the other nonempty wall set. A nonempty
cyclic set whose expansion is not the whole circle
gains at least \(2k\) points: a cyclic gap that survives
has lost \(k\) points from each end. Thus
\(M_i\le H-2kh\le C+2h\) for a label on both sampled
walls. For a label on just one sampled wall this bound
also follows from the individual \(1/2\) bound. As well,
no grid height can contribute the same label on both
walls.

Next, if a label occurs at a point of the central line,
then every height of its occurrences on either wall is
within shorter circular distance \(D\) of that point's
height. For example, if a matching left-wall height is
farther than \(D\), use it in the column to the right.
The closest vertical separation after the shift by \(3/4\)
is less than \(3/4-D\). Its horizontal unit component
therefore exceeds \(L/2\); starting at \(x=L/2\), the
point lands strictly inside the left wall of the next
column (its depth is at most \(1-L/2<\rho\)).
The right-wall argument reflects this step.

For a label used on both the centre line and at least
one sampled wall, fix one centre occurrence. Its wall
heights lie in a closed arc of length \(r<H/2\); let
\(s\le r\) be the span between the first and last of
these wall heights in that arc. Its wall count is at
most \(s+h\) after multiplication by \(h\). All centre
occurrences must lie within radius \(D\) of both
extreme wall heights. The intersection of those two
height arcs has length \(r-s\) and has no second
component, since \(r<H/2\). Consequently its centre
count is at most \(r-s+h\). This gives
\(M_i+Z_i\le r+2h\). For a centre label not seen on
either sampled wall use \(Z_i\le1/2<r\), so the same
bound holds.

There are at least three centre labels, while every
other label contributes at most \(C+2h\). Summing
over at most six labels gives
\[
 3H \le 3r+3\max(r,C)+12h .
\]
But \(r<3/4\) (equivalently \(L<\sqrt{55}/4\)), and
\(\rho>\rho_*\) gives \(d_0>D\), so \(r+C<H\).
The displayed inequality is impossible for sufficiently
fine grids.

For the zero-average-defect version use the
density-point partial proper colouring described above.
The same argument works on any line \(x\) sufficiently
close to \(L/2\), with the slightly larger radius
\[
 D_e=3/4-\sqrt{1-(L/2+e)^2}
 \quad\text{for } |x-L/2|<e.
\]
Indeed the adjacent-column step works with horizontal
threshold \(L-x\) for the left wall and \(x\) for
the right, and its landing depth is at most
\(1-L/2+e<\rho\). Take \(e>0\) small enough that
\(2D_e<3/4\) and \(d_0>D_e\). Choose such a line on
which almost every height is a density point of its
assigned colour, and shift the finite vertical grid
so all its heights are density heights there and on
both walls. The same counting contradiction follows.
The weak-compactness and support rounding argument
already given for the wall architecture then gives a
uniform positive mean defect. This proof is qualitative
and still assumes the two fixed wall strips.

## A necessary horizontal mixing condition without an architecture

The three-line count also gives a necessary condition for
any hypothetical measurable six-colouring of the wave
torus of zero average defect; we no longer assume
monochromatic wall slices. Fix any horizontal origin.
For a given width \(\rho\in(\rho_*,2/3]\), call a wall
height bad when its horizontal wall interval fails to be
almost everywhere one colour. Let \(b_L,b_R\) be the
measures of the two bad-height sets. Necessarily
\[
 b_L+b_R\ \ge\ \Delta_\rho
   :=3H-3r-3\max(r,C)>0 ,
\]
with \(r,C,H\) defined above. In particular at \(\rho=L/4\)
one has \(C=r\), and \(\Delta_\rho/(2H)
=4\sqrt{1-(L/2)^2}-3/2\), about \(3.268\%\).
The assertion is local in the horizontal origin: it holds
for each specified pair of wall intervals, not only on
average. On averaging over horizontal origins this gives
the same fraction of mixed intervals of length \(L/4\),
but that averaged assertion is weaker than the elementary
horizontal unit-edge obstruction: three overlapping
intervals of length \(L/4\) cover a horizontal unit
segment in their union's interior, and cannot all be
monochromatic in a proper density representative.
The fixed-origin condition does not by itself exclude
all six-colourings.

Indeed, count just the good heights on each wall, and
all heights on the central line. On a good wall
height in the density set of its assigned label, all
interior points of the wall interval are planar density
points of that colour: the small horizontal window
stays inside the wall and the fraction of missing
vertical good heights tends to zero. The mutual
wall-distance and adjacent-column tests apply to
these retained wall points. Choose a central line
within \(e\) of the middle with density points at
almost every height. On the finite shifted cyclic
grid the labelwise bounds are therefore unchanged,
except that \(r\) can be replaced by \(2D_e\) and some
wall heights are uncounted. Each grid's uniform phase
average of the uncounted wall-height count is exactly
\(b_L+b_R\); null phases with missing density
representatives do not contribute. Average the
counting inequality over the shifts, let \(h\) tend
to zero, and then let \(e\) tend to zero. This proves
the claimed inequality. For the horizontal-origin
average, each of the two wall intervals has the
same probability of being mixed under Haar
translation, even though the coordinate chart is
skew, so divide by \(2H\).

There is also a uniform positive defect for any
six-colour family satisfying \(b_L+b_R\le\beta\) with
\(\beta<\Delta_\rho\) at a given origin. If a sequence
in this class had defect tending to zero, take weak
\(L^2\) limits of the colour indicators and also of
the wall-height flags: for each wall and label the
flag is one if that whole wall slice is almost
everywhere that label, and zero otherwise. The
total integral of the flags in the limit is at
least \(2H-\beta\), and each limiting flag lies below
its corresponding colour probability almost
everywhere on that entire wall, by weak closedness
of these linear inequalities. For each wall height
with a positive flag, choose a positive-flag label
for the whole slice; elsewhere select any positive
colour-probability label pointwise. Compact circle
convolution and nonnegativity, as in the preceding
proof, guarantee that this support rounding has
zero average defect. The rounded layout has at least
\(2H-\beta\) total good wall height (the flags sum to
at most one per wall). This contradicts the inequality
just proved. Thus the partial-wall result also
excludes approximate sequences, without any
regularity assumption on their unmarked regions.
