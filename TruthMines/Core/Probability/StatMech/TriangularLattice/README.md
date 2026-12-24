# Critical Site Percolation on the Triangular Lattice and Cardy's Formula

## Scope and track alignment

This directory belongs to Target 3 (*Critical scaling limits & Loewner evolution*) of the approved
`lattice-statmech-critical` foundation track in [`FOUNDATIONS.md`](../../../FOUNDATIONS.md). Its
declarations are in `TruthMines.Core.Probability.StatMech.TriangularLattice`, a part of the
namespace of the track, because the bond percolation files use some of the same short names. It
proves Cardy's formula for site percolation at `p = 1 / 2` on the triangular lattice, for the
equilateral triangle, and the Russo–Seymour–Welsh and one-arm estimates which the proof needs. It
also proves that the laws of the rescaled exploration paths are tight. The theorems are classical,
and no new result is claimed.

## Main results

The sites are the points of `ℤ²`. The site `(a, b)` stands for the point `a + b ω` of the plane with
`ω = exp (2 π i / 3)`, and its neighbours are its translates by `±(1, 0)`, `±(0, 1)` and `±(1, 1)`.
Every site is open with probability `p`, independently, so the law of the set of open sites is
Mathlib's `setBer(Set.univ, p)`. Let `p = 1 / 2`.

1. **Cardy's formula** (`cardy_formula_triangular`). The sites with `0 ≤ b ≤ a ≤ n` form an
   equilateral triangle. If `0 ≤ k_n ≤ n` and `k_n / n → x`, then the probability that an open path
   in this triangle joins the side `b = 0` to the part `{(j, j) | k_n ≤ j}` of the side `a = b`
   tends to `1 - x`. This is the form which Carleson gave to Cardy's formula.
2. **Smirnov's theorem** (`tendsto_separation`). Colour the sites on the boundary of the triangle
   with `1` on one side and `0` on the two others, and the interior sites with independent uniform
   colours. Let `h_i` be the probability that a path of the colour `0` separates a face from the
   side `i` which has the colour `1`. If the rescaled faces converge to a point of the closed
   triangle, then `h_i` converges to its barycentric coordinate `i`. In the formal definition
   (`Separated`), the event is that the face is joined to the corner opposite to the side `i` by a
   path of faces which avoids the interface between the two ends of this side.
3. **Russo–Seymour–Welsh theorem** (`russo_seymour_welsh_triangular`). For every `K` there is
   `c > 0` such that for all `m > 0` the parallelogram `[0, 4 m] × [0, K m]` is crossed from the
   bottom to the top with probability at least `c`.
4. **One-arm estimate** (`one_arm_triangular`). For every `ε > 0` there is `Λ` such that an open
   path joins distance `r` to distance `R ≥ Λ r` from the origin with probability at most `ε`.
5. **Exploration path** (`existsUnique_explorationPath`). Colour the boundary of the triangle as in
   item 2. The interface between the two colours contains exactly one path which joins the two ends
   of the side with the colour `1`.
6. **Tightness of the exploration path** (`isTightMeasureSet_explorationCurve`). Rescale the
   exploration path in the triangle of size `N` by `1 / N`. For `N ≥ 1`, the laws of these paths in
   the [space of curves modulo reparametrization](../RandomCurves/README.md) are tight. So every
   sequence of sizes has a subsequence along which the laws converge weakly
   (`exists_tendsto_explorationLaw`).

## Proof

Planar topology enters only through the fact that a set of edges with an even number of edges in
each face of a disc is the interface of a colouring of the sites. No embedded curves are used.

- The interface in the triangle is a uniformly random set of edges with two prescribed ends, because
  every such set comes from exactly one colouring. Adding a fixed path modulo `2` changes the ends.
  This gives Smirnov's identity: the probability that a face is not separated from the side `i`,
  but its neighbour in the direction `k` is, depends only on `k - i`. It is the probability of three
  disjoint arms from the neighbours of the face to the corners in a given cyclic order. This is the
  form of the argument due to Khristoforov and Smirnov.
- The identity shows that discrete contour integrals of `h_0 + ω h_1 + ω² h_2` vanish, up to the
  probability of three arms at each face. The same argument gives `h_0 + h_1 + h_2 = 1`, up to this
  probability.
- By the one-arm estimate the functions `h_i` are equicontinuous, uniformly in the size of the
  triangle, and the probability of three arms tends to `0`. A limit of `h_0 + ω h_1 + ω² h_2` along
  an ultrafilter is holomorphic by a form of Morera's theorem for parallelograms.
- Each `h_i` vanishes on the side `i`. So the difference between the limit and the affine function
  given by the barycentric coordinates has an imaginary third power on the boundary. By the maximum
  principle it is zero.
- The crossing probability in item 1 is exactly a boundary value of `h_0` in a triangle of size
  `n + 3` (`measureReal_triangleCrossing`).
- For item 6, a segment of the exploration path which crosses an annulus gives a connected set of
  sites of each colour which crosses a slightly smaller annulus. Away from the two ends of the path,
  the boundary sites in the annulus have only one colour, so the sets of the other colour consist of
  interior sites. Separate segments use each site at most `6` times. By Menger's theorem, `6 j`
  crossings give `j` disjoint arms of this colour. By the van den Berg–Kesten inequality, their
  probability is at most the `j`-th power of the one-arm probability. For large `j` the exponent is
  larger than `2`, and the theorem of Aizenman and Burchard applies.

## Modules

- [`Faces.lean`](Faces.lean): the lattice, its faces and contours, and colourings with a given
  interface.
- [`Strands.lean`](Strands.lean): the components of an interface, triangulated discs, and the paths
  of both colours along an interface.
- [`Crossings.lean`](Crossings.lean): a parallelogram has an open crossing in one direction or a
  closed one in the other direction, but not both.
- [`Symmetry.lean`](Symmetry.lean): the symmetries of the lattice and of the law, and the crossing
  probability `1 / 2` of a rhombus.
- [`LowestCrossing.lean`](LowestCrossing.lean): the lowest crossing of a rhombus.
- [`RussoSeymourWelsh.lean`](RussoSeymourWelsh.lean), [`OneArm.lean`](OneArm.lean): items 3 and 4.
- [`Switching.lean`](Switching.lean): contours with prescribed ends, and the bijection which changes
  the ends.
- [`Triangle.lean`](Triangle.lean): percolation in a triangle with given boundary colours, and the
  uniform law of the interface.
- [`ThreeArms.lean`](ThreeArms.lean): the cyclic order of three disjoint arms, by a Sperner count.
- [`ColourSwitching.lean`](ColourSwitching.lean): Smirnov's identity as an equality of numbers of
  contours.
- [`EquilateralTriangle.lean`](EquilateralTriangle.lean): Morera's theorem for parallelograms, and
  the characterization of the barycentric coordinates.
- [`Observable.lean`](Observable.lean): the probabilities `h_i` and their discrete contour integrals.
- [`Regularity.lean`](Regularity.lean): equicontinuity, decay of the three-arm probability, and
  boundary values.
- [`TriangleCrossing.lean`](TriangleCrossing.lean): crossing probabilities as boundary values.
- [`ContourIntegral.lean`](ContourIntegral.lean), [`ScalingLimit.lean`](ScalingLimit.lean): the
  limit, and item 2.
- [`CardyFormula.lean`](CardyFormula.lean): item 1.
- [`MultiArm.lean`](MultiArm.lean): the probability of many arms, which may share sites.
- [`ExplorationPath.lean`](ExplorationPath.lean): item 5, and the sites along the exploration path.
- [`ExplorationTightness.lean`](ExplorationTightness.lean): item 6.

## Not treated here

- Domains other than the equilateral triangle, and hence conformal invariance and Cardy's
  hypergeometric formula for rectangles.
- The theorem of Kesten that the critical probability of site percolation on the triangular lattice
  is `1 / 2`. The results are stated for `p = 1 / 2`.
- The convergence of the exploration path to `SLE_6`. Item 6 gives limits along subsequences, but
  they are not identified here.

## References

- J. L. Cardy, *Critical percolation in finite geometries*, J. Phys. A 25 (1992) L201–L206.
- S. Smirnov, *Critical percolation in the plane: conformal invariance, Cardy's formula, scaling
  limits*, C. R. Acad. Sci. Paris Sér. I 333 (2001) 239–244.
- M. Khristoforov and S. Smirnov, *Percolation and O(1) loop model*, arXiv:2111.15612.
- B. Bollobás and O. Riordan, *Percolation*, Cambridge University Press, 2006, Chapter 7; and *A
  short proof of the Harris–Kesten theorem*, Bull. London Math. Soc. 38 (2006) 470–484.
- G. Grimmett, *Percolation*, 2nd ed., Springer, 1999, Section 11.7.
- M. Aizenman, A. Burchard, *Hölder regularity and dimension bounds for random curves*, Duke Math.
  J. 99 (1999) 419–453 ([arXiv:math/9801027](https://arxiv.org/abs/math/9801027)).
- F. Camia, C. M. Newman, *Critical percolation exploration path and SLE₆: a proof of convergence*,
  Probab. Theory Related Fields 139 (2007) 473–519
  ([arXiv:math/0604487](https://arxiv.org/abs/math/0604487)).
