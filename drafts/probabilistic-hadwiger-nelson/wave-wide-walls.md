# Arbitrary middle strips do not repair the wave torus with seven colours

Fix the wave torus with periods \((L,3/4)\) and \((0,3/2)\),
where \(L=923677693607/500000000000\). In the column
\(0\le x<L\) require only that each horizontal slice of
each of the two outer wall strips, of width \(2/3\), is
monochromatic. The two labels may depend arbitrarily on
height; the entire middle strip of width \(L-4/3\) may
be coloured arbitrarily, with no bound on its number of
regions or horizontal cuts. There is no proper colouring
of this architecture with at most seven labels. Moreover
its infimum mean defect over measurable seven-colourings
is positive. This is a substantial relaxation of the
one-cut architecture, but it still does not cover arbitrary
colourings of the torus or the unrestricted plane.

## Wall palettes and pointwise capacity

Let \(\rho=2/3\). The two wall palettes are disjoint:
if the same label occurs on opposite walls, take a
vertical gap at most \(3/4\) by lifting. The available
horizontal gaps fill the interval from \(L-2\rho\) to
\(L\), which contains \([\sqrt7/4,1]\) in its interior,
so a unit pair results.

For each wall label the set of its heights lies in a
closed arc of length at most \(1/2\) on the height
circle of circumference \(3/2\). Indeed, if two
heights have shorter circular distance in
\([1/2,3/4]\), the complementary lift has vertical
gap in \([3/4,1]\); the walls permit the matching
horizontal gap at most \(\sqrt7/4<\rho\).
This contradicts properness. The arc conclusion follows
by lifting relative to one height into
\((-1/2,1/2)\), as in the one-cut argument. We use tight
arcs, whose endpoints belong to the closure of the
respective label sets.

At least three non-singleton wall labels are necessary
on each side. If a wall has exactly three non-singleton
labels, their arcs, of length at most \(1/2\), cover
the height circle except possibly finitely many heights
carrying singleton labels. They cover it entirely upon
closure, and are three full half-unit bands. In each
band interior, away from those finitely many exceptional
heights, the label is prescribed.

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
chosen right label has its height set and its tight
arc confined to the cell \([a_j-1/4,a_j+1/4]\).
There are three distinct such hosts. A shared host
for two left boundaries would have its height set
confined to the single common endpoint, excluded here.

Call the fourth right arc \(J\). The host arcs
are confined to their respective cells and their
closed union with \(J\) covers the height circle.
A positive gap between consecutive hosts contains
the midpoint between the two cells in its closure.
The fourth label must cover every such gap, so its
height-set closure contains that midpoint. Since
\(J\) has length at most \(1/2\), there can be at
most two positive gaps.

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
  to above \(1\), longer than \(1/2\).
* With two positive gaps, rotate the height origin so
  their midpoints are \(1/4\) and \(3/4\). Then \(J\)
  is exactly the arc between them, with both endpoints
  in the fourth label's closure. The two hosts outside
  it must fill their cells: one of each host's ends
  touches \(J\), and their other ends meet at the
  midpoint of the third gap. At \(y=-1/8\) both
  full hosts have \(D_i\ge3/8\), the fourth label
  has its endpoint \(3/4\) at greater distance,
  and every point of the remaining host cell
  \([1/4,3/4]\) lies at circular distance at least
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
argument with the essential wall height sets. The wall
separation and short-arc argument use only these
representatives. The capacity inequalities are necessary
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
