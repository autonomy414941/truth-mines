# Sharp size of two-distance sets in three-dimensional normed spaces

The Lean theorem
`TruthMines.FewDistances.FiniteRatio.SWFive.two_distance_finset_ratio_above_two_le_twenty_six`
(exposed via [`../Statement.lean`](../Statement.lean) as `Claim.two_distance_finset_ratio_above_two_le_twenty_six` and proved in [`../Solution.lean`](../Solution.lean))
proves that, in a real normed space of dimension three, a finite set with
all its distinct pairwise distances in `{short, long}` has at most 26
points if `0 < short` and `2 * short < long`. No assumption on the
shape of the norm ball is made.

Together with the existing result below ratio two, this resolves the
**dimension-three, two-distance specialization** of Swanepoel's
conjecture, including its equality condition:

- The bound at ratio at most two is `(1 + long / short)^3 ≤ 27` by
  [Swanepoel, Lemma 3](https://arxiv.org/pdf/0712.0953#page=3).
- [Correia, Corollary 3](https://doi.org/10.5281/zenodo.24998761)
  shows that equality in this range requires ratio two and a
  parallelotope unit ball. In a parallelotope norm the
  three-by-three-by-three maximum-norm grid attains 27.
- Sets with zero or one distinct nonzero distance satisfy the bound
  trivially or by the equilateral bound.

The earlier results for ratio at most two and its equality case are
literature inputs to this combined mathematical conclusion, not
theorems newly formalized by this change. Higher dimensions and more
than two distances are outside the claim.

## The new argument

Normalize the long distance to one. The short-distance relation then
partitions the set into equilateral classes. The previously verified
normalizations and class bounds handle all class counts except five.
The new five-class bound is 25 when the classes each have at most six
points.

Choose a maximum-volume tetrahedron whose four points lie in different
classes. A point in the omitted class has absolute barycentric
coordinates at most one by the determinant replacement formula.
Supporting functionals for the long distances to the four anchors
put it either in an apex region or on one of six line interiors.
Different apex regions cannot meet the same short class. In an apex
region the three normalized positive coordinates satisfy a support
matrix inequality. Summing its rows with negative displacement makes
the apex height constant; when the negative coordinate has magnitude
strictly less than one, strict column dominance makes the point
unique. A line interior forces two coordinate functions to be
supporting functionals on the entire set. The mixed case is contained
in three half-open short rays and a common base point, so the omitted
class has at most four points in every case.

If the total is at least 26, there can be at most one other class of
size at most four. A line-interior point has two barycentric coordinates
equal to one, so replacing one of those anchors can omit a class with
at least five points without changing the tetrahedron volume. This
contradicts the omitted-class bound. A coplanar omitted class of four
points is a short equilateral square. Comparing parallel sections of
the unit ball forces all points in every other class into a parallel
plane, ruling out classes of size five there. Thus the omitted class
now has at most three points, and all four other classes have at least
five. An apex point with its negative coordinate equal to minus one
again permits a volume-preserving exchange, so the omitted apex class
must be a singleton. The total is therefore at most 25, as required.

The closest prior general estimate is [Correia's bound of 37](https://doi.org/10.5281/zenodo.24998761);
that preprint proves 27 for ratios at most three, or when the unit ball
is a polytope with at most four opposite facet pairs. This argument
removes both restrictions on the sharp bound by treating the outstanding
five-class case at finite ratio, without a compactness threshold.
