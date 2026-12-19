# Ordinary triangle with three auxiliary edges

Author argument and modular witness suite; no independent
review or complete divisor exclusion. This is the next
mixed-only detector after the sourced opposite pair.
The ordinary triangle is O,A,B. The three auxiliary
labels are A,B,E, with E sharing A's leading z row,
and all share the same nonzero leading absolute w site.
The earlier nonoverlap case is excluded by label count
and centre. Here write a=m_A, b=m_B, e=m_E, o=m_O,
L=a+e, S=L+b, x=b/S, and normalize the OA, AB, BO
weights to (-theta,1,-(1-theta)) times a common U.

## Detector hypersurface and role distinction

The exclusive triangle force equations and the far-row
moment give
theta^3=o^2*S/b^3 and (1-theta)^3=o^2*S/(a^2*L).
Since the normal is real up to scale, the two ratios
are real at a generic positive mass point (the normal
entry of O is -U and the row formulas express theta
linearly in a normalized real normal). The cube
equations then make both ratios positive. Put
h=(a^2*L)^(1/3)>0. The mass surface and its log normal
on O,A,B,E are

    theta=h/(b+h),      o^2=a^2*L*b^3/(S*(b+h)^3),
    N/U=(-1, 1-theta+a*(x-theta)/(2*L),
           theta-(x-theta)/2, e*(x-theta)/(2*L)).

The last formula also follows by differentiation of
the mass surface. Ratios are over the irreducible
sixfold extension of C(a,b,e) obtained by adjoining h
and o. Indeed h^3=a^2*L is irreducible by the valuation
at L, and o^2 is not a square in the cubic field:
at S=0, h is a unit and the extension is unramified,
b+h is generically nonzero, and the expression has
a simple pole. At positive masses the selected branch
has all four normal components nonzero generically,
and the absolute normal entries have no generically
opposite-equal pair. Nor are there two identically
equal normal-to-mass ratios. One liftable finite-field
witness (below) directly verifies these nonidentities.
Consequently projections to any three active masses
are dominant; the two exterior masses are free.

No different assignment of these four roles has the
same generic positive mass locus. Send e to 0 at
fixed positive a,b. Only the aux-only E can tend
to zero while the other three masses remain
strictly positive: if either far mass tends to
zero then o must vanish too, whereas if only o
tends to zero its positive defining formula is
violated. When e=0 the limiting sourced opposite
pair formula has o strictly smaller than either
far mass, distinguishing the O role. Finally
the logarithmic derivative with respect to e at
zero is (b-a)/(2*a*(a+b)); swapping A and B
changes it to (a-b)/(2*b*(a+b)). Hence the
remaining far roles are distinct at generic
positive a,b. When discussing detector loci, these
calculations concern generic identities, not
individual points in their intersections.

## Strongest partner checks

Using the strongest depth-shape reductions of the prior
audits, this detector's other strongest-pole alternatives
reduce as follows; these arguments do not yet say that
external distances have no weak zeros.

* No source-free ordinary triangle or sourced two-auxiliary
  triangle relation can occur on any triple, by dominance
  of triple projections. A purely auxiliary product
  equality is also impossible: if involving a free label
  that label varies independently, and on the four active
  singleton labels it would make o rational in a,b,e,
  contrary to the degree-six extension. Pure K4 with
  nonzero normal is excluded by the prior demonstrations
  that this very O3+A3 shape is incompatible with generic
  pure K4 mass loci. Zero-normal K4, pure K5/K6, and pure
  split triangles were already excluded (or have the
  wrong support), as in the preceding audits.

* For a single literal ordinary triangle, two auxiliaries
  give an already excluded three-label or product relation.
  Three auxiliaries must be this detector and same roles
  by the preceding uniqueness. Four auxiliaries give an
  opposite-equal pair for a split w class. In one w class
  the origin and two aux-only entries are nonzero. If the
  aux-only positions share a row their N/m ratios agree;
  otherwise their two row totals obey a linear relation
  weighted by their nonzero N/m ratios, varying the
  omitted freely variable far mass. (If an additional
  ordinary far label has zero normal too, the support
  would have size three rather than four.) These
  contradictions are the same as for the pure K4 locus.
  Five auxiliaries with origin require both far entries
  zero to have support four, impossible by the opposite
  inequalities for theta; without origin there is the
  exterior opposite pair. Six auxiliaries split 4+2 or
  3+3: the first has that pair, and in the second a whole
  outside trio has nonzero entries summing to zero, so
  cannot leave only one additional nonzero entry.

* Sourced single literal K4 with A3 and A4 is excluded by
  the finite-field tests below, including the zero-normal
  A3 case. For zero normal when the clique does not
  contain the whole four-label support, its masses are
  free by dominance of the projection to three detector
  coordinates. A4 already has a nonzero aux-only entry.
  A5/A6 require an exterior opposite-equal pair or a
  centre contradiction. Two adjacent auxiliary groups
  and a literal K4 have the same geometric obstructions
  as in the pure K4 audit.

* For two O3 groups, any inactive/source-free triangle
  is impossible. The finite exceptions in the central
  A2/A3 paths are the already excluded three-label
  relations. For A4/A5, the cubic relation that depends
  irreducibly on all six variables cannot contain this
  four-label detector; in the cube-extension formulas
  the positive right sides vary nontrivially in every
  indicated mass (tend to zero with x or v small or
  y,h,e large, as detailed in the K4 audit). At least
  one of the five or six labels is independent here.
  For central A6 apply the dedicated saturated test
  below. The previous longer and disconnected path
  geometry used only label heights and excluded
  three-mass conditions; unlike on the O3+A2 source
  surface, there is no matching opposite-pair exception.

* A split ordinary six-edge group with A2--A5 needs an
  excluded opposite-pair condition or the earlier
  geometric contradictions. At A6, the two literal
  triples each have zero normal sum; four supported
  labels would split 2+2, giving opposite-equal pairs
  which are not identities here. For K4 plus literal
  triangle, an isolated triangle would be source-free;
  the reverse isolated case is excluded by the prior
  common-cell and height analysis. The connected and
  disconnected cases reduce to geometry or three-mass
  source conditions as in the preceding audits. In
  particular there is no matching O3--A4--K4 residue
  condition on a three-label supported subtriple.

Thus, conditional on the earlier depth-shape list and
the exact lifts described next, the only remaining
positive-order strongest pole on this generic surface is
the original O3+A3, with the same four labels and roles.
This reduces the global question to excluding exterior
distance zeros at this specific pole.

## Exact witnesses and forbidden collision factors

The companion verify-interior-three-aux-triangle-partners.py
uses F_1009 and (o,a,b,e,h)=(823,2,3,4,381), with the
normal in that order (-1,292,875,852). The defining
equations have invertible derivatives in h and o at the
sample, so the specialization lifts by Hensel to the
irreducible characteristic-zero parameter field.
Every selected conormal entry, pair sum and difference
of normal-to-mass ratios required above is nonzero
there. Free exterior masses can be specialized
independently.

For K4+A3 the resultant test uses the usual universal
H^9 division with degree at most 42. If the actual
auxiliary-triangle O is the sourced K4 origin, there
is an additional universal factor r-1 in the
normalized chart: when the A and E z rows coincide,
the three O3 weights extended by zero to E satisfy
the cleared force polynomials, and the detector
normal and moment give the same z scale. The
origin force equation is the actual O3 origin
equation with the three far masses; the collapsed
E row is not separately tested by the distinct-row
Vandermonde repair. This is a forbidden repeated
row, not an admissible solution. In the other
origin placements no such factor is needed.
All four origin cases attain full reduced degree
(41 or 42) with coprime resultants. The four
zero-normal conic tests also pass.

For K4+A4 test 48 active-role assignments modulo
interchange of the two singleton far rows. Two
assignments contain the embedding of the O3+A3
detector at t=0: the omitted free K4 vertex
collides in z with the true O, while the aux-only
E still shares its original far row. In these
assignments the moment quadratic has a universal
t factor: at t=0 the barycentre and z moment
are exactly those of the detector, with the
extra K4 origin/far coordinate zero and its normal
zero. Divide out that factor (not the other
moment root); the reduced conic quotient has
joint gcd one with the three force resultants.
This also excludes the other 46 assignments,
where the full quadratic is used.

For O3--A6--O3 use the established one-variable
equations, with E aux-only in the four supported
labels. The two unsupported labels have three
orbits (common+arm, two arms on one triangle,
one arm on each). There are 72 role/orbit tests.
When both arms of the first triangle are
unsupported, their normal entries vanish, so
those two degree sums contain no copy of the
possibly singular normal-scale factor. The
first force equation and two cubics are then
regular at r=1; divide the unnecessary cleared
denominator factors r-1 and (r-1)^3 on those
rows before the gcd. The normalized chart
requires r!=1, so no admissible solution is
lost. Full degree two after this division
(or three without it) and gcd degree zero
give the witness. All tests print their counts
on successful execution.
