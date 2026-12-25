# The Heilbronn triangle problem on the unit square and closed unit disk

## Exact unit-disk Heilbronn numbers and convex-position theory (Erdős Problem #507)

For $n \ge 3$, let $h_{\mathbb{D}}(n)$ (`diskHeilbronnNumber n`) be the supremum, over
$n$-point subsets of the closed Euclidean unit disk $\mathbb{D} = \{p \in \mathbb{R}^2 : \|p\| \le 1\}$,
of the minimum triangle area determined by three distinct points, and let
$h_{\mathbb{D}}^{\mathrm{conv}}(n)$ (`diskConvexHeilbronnNumber n`) be the corresponding supremum
over $n$ vertices in counterclockwise convex position in $\mathbb{D}$.
([Erdős Problem #507](https://www.erdosproblems.com/507))

This package proves the exact all-$n$ convex-position formula, the sharp unit-disk convex polygon
area bound, and the unconditional exact values of $h_{\mathbb{D}}(n)$ for $3 \le n \le 6$. It also formalizes the geometric bounds used to derive the five- and six-point values.
Hendren noted the five-point consequence of Gronchi and Longinetti's ear bound and derived the
six-point value from Dress–Yang–Zeng's six-point bound and the maximal-area hexagon.
Stead records both derivations ([five points](https://math.tejstead.com/heilbronn/circle/5/),
[six points](https://math.tejstead.com/heilbronn/circle/6/)). The package also proves the convex-position
phase transition at $n = 8$:

- **Planar extreme hull and interior triangulation (`PlanarHullTriangulation.lean`)**:
  `planar_hull_decomposition` extracts the counterclockwise extreme convex hull ($h$ vertices,
  $3 \le h \le n$) of any non-collinear $n$-point planar configuration with minimum triangle area
  $m > 0$ and decomposes its area into $2n - h - 2$ triangles of area at least $m$, yielding
  $(2n - h - 2) m \le \mathrm{polygonArea}(v)$.
- **Gauss pentagon syzygy and Dress–Yang–Zeng six-point theorem (`FiveAndSixPointPlanarBounds.lean`)**:
  `gauss_pentagon_identity` proves Gauss's 1823 quadratic syzygy
  $S^2 - (\sum_{i=0}^4 A_i) S + \sum_{i=0}^4 A_i A_{i+1} = 0$ for the area $S$ and consecutive
  ears $A_i$ of any pentagon, giving the sharp convex-pentagon bound
  $\frac{5 + \sqrt{5}}{2} m \le \mathrm{polygonArea}(v)$ (`convex_pentagon_area_ge_of_ears`).
  Five-point Grassmann–Plücker identities and the five-cycle inequality
  `five_cycle_sum_sq_ge_four_mul` yield the sharp convex-hexagon bound
  `convex_hexagon_area_ge_of_ears`, the pentagon-plus-interior-point bound
  `pentagon_interior_six_point_area_ge`, and the full six-point planar convex-hull bound
  `dress_yang_zeng_six_point_bound` ($6 m \le \mathrm{polygonArea}(v)$ for some extreme convex
  $h$-gon subconfiguration with $3 \le h \le 6$).
- **All-$n$ convex-position formula and sharp disk polygon area (`UnitDiskExactValues.lean`)**:
  Summation by parts on unit edge directions together with the exterior turning-angle identity
  `sum_exteriorTurnAngle_eq_two_pi` gives the sharp perimeter bound
  $\sum_{i=0}^{n-1} \|v_{i+1} - v_i\| \le 2 n \sin(\pi / n)$ (`unitDisk_convex_perimeter_le`)
  and geometric-mean ear bound
  $\prod_{i=0}^{n-1} \mathrm{earArea}(v, i) \le (2\sin(2\pi / n)\sin^2(\pi / n))^n$
  (`unitDisk_convex_prod_earArea_le`). Together with attainment over all $\binom{n}{3}$ triples of
  the inscribed regular $n$-gon (`regularNGon_realizes_minimum`), this proves
  `diskConvexHeilbronnNumber_eq`:
  $$h_{\mathbb{D}}^{\mathrm{conv}}(n) = 2\sin\!\left(\frac{2\pi}{n}\right)\sin^2\!\left(\frac{\pi}{n}\right) \le h_{\mathbb{D}}(n) \qquad (n \ge 3).$$
  Closest-point translation on the simplex and diagonal induction establish
  `unitDisk_polygonArea_le`: $\mathrm{polygonArea}(v) \le \frac{h}{2}\sin(2\pi / h)$ for every
  convex $h$-gon in $\mathbb{D}$.
- **Unconditional exact values for $n = 3, 4, 5, 6$ and $n = 8$ phase transition (`UnitDiskExactValues.lean`)**:
  - `diskHeilbronnNumber_three`: $h_{\mathbb{D}}(3) = \frac{3\sqrt{3}}{4}$.
  - `diskHeilbronnNumber_four`: $h_{\mathbb{D}}(4) = 1$.
  - `diskHeilbronnNumber_five` / `unitDiskHeilbronnFive_proved`:
    $h_{\mathbb{D}}(5) = \frac{\sqrt{50 - 10\sqrt{5}}}{8}$.
  - `diskHeilbronnNumber_six` / `unitDiskHeilbronnSix_proved`:
    $h_{\mathbb{D}}(6) = \frac{\sqrt{3}}{4}$.
  - `diskConvexHeilbronnNumber_eight_lt_diskHeilbronnNumber_eight`:
    $h_{\mathbb{D}}^{\mathrm{conv}}(8) = \frac{\sqrt{2} - 1}{2} < \frac{1}{2}\sin\frac{\pi}{7} \le h_{\mathbb{D}}(8)$
    via the eight-point centered regular heptagon (`centeredRegularHeptagon`).

## Seven points with a nonvertex in the closed unit disk

Among seven points with at most six vertices on their convex hull, the largest possible
minimum triangle area is $1/4$. Equality determines the configuration up to isometry.
It consists of the center and two inscribed equilateral triangles offset by $30°$.
Already at minimum area $25/101$, the hull must be a hexagon and the orientation of
every triple is forced up to relabeling.

The proof combines an independently checked integer certificate for the orientation reduction with
`AlternatingTriangles.lean` and `DiskInteriorRigidity.lean`. Lean proves the product
inequality, a stability estimate, the bound and rigidity for the remaining orientation,
and attainment over all 35 triples.

## Fourteen points in the closed unit square

Let $h(14)$ (`heilbronnNumber 14`) be the supremum, over sets of fourteen points in the closed unit
square, of the area of their smallest triangle. The Beyleveld configuration gives $h(14) \ge t$,
where $t$ is the smallest positive root of $320t^3 + 768t^2 - 60t + 1 = 0$. Lean places $t$
strictly between $0.024303979620992486$ and $0.024303979620992487$. Exactly $26$ of the $364$
triangles in this configuration attain $t$. The optimal value of $h(14)$ remains open.
([Chappell's exact realization of Beyleveld's configuration](https://github.com/rhyschappell/heilbronn-n14-exact/tree/885246a9b62fc11f5a513b07c29408c00fb15d9d))

The coordinates are quadratic polynomials in a real root $a$ of $8a^3 - 12a^2 - 12a + 1 = 0$ in
$[7/100, 8/100]$. The certificate reduces each signed area difference modulo that cubic. Zero
coefficients certify equality. For the remaining comparisons, two midpoint splits from
`Core.IntervalBnB` divide the parameter interval into three pieces. The cubic is positive on the
first two. On the third, rational interval arithmetic settles all $338$ strict comparisons.

- `recordArea_le_heilbronnNumber` gives the lower bound.
- `exists_configuration_minimum` gives a fourteen-point set attaining that minimum.
- `minimizingTriples_card` counts each attaining triangle once.
- `Statement.lean` declares the `Claim.*` propositions (`Claim.beyleveldMinimum_proved`, `Claim.recordArea_le_heilbronnNumber`, `Claim.diskConvexHeilbronnNumber_eq`, `Claim.diskHeilbronnNumber_three`, `Claim.diskHeilbronnNumber_four`, `Claim.unitDiskHeilbronnFive_proved`, `Claim.unitDiskHeilbronnSix_proved`, `Claim.diskConvexHeilbronnNumber_eight_lt_diskHeilbronnNumber_eight`, `Claim.disk_alternating_bound`, `Claim.centeredTrianglePair_unique`, `Claim.centeredTrianglePair_minimum`, `Claim.quarter_lt_diskConvexPositionValue_seven`), and `Solution.lean` exports their proved theorems.

## Verification

Run the checks from the repository root:

```sh
lake build TruthMines.Core.Verification.IntervalBnB TruthMines.Results.HeilbronnTriangle.Solution
python3 tools/verify_lean.py --compiled --jobs 2 --timeout 900 --json \
  TruthMines/Core/Verification/IntervalBnB.lean TruthMines/Results/HeilbronnTriangle/*.lean
```
