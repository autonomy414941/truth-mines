# Refined intersections over a smooth target

Let `s : X ⟶ Spec k` be smooth of constant relative dimension `d`, separated
and of finite type. For separated finite-type maps `f : Y ⟶ X` and
`g : Z ⟶ X`, the groups and operations below use integral algebraic cycles
modulo rational equivalence. No proper-intersection, flatness or generic
transversality hypothesis is placed on these two maps.

| Import (in `EtaleMotives.Deformation`) | Principal declaration | Mathematical content |
| --- | --- | --- |
| `SmoothGeometricDiagonal` | `SmoothDiagonal.locallyRegularSequence_diagonal` | The schematic diagonal is locally defined by a regular sequence of length `d`; this result allows an arbitrary base scheme. |
| `RefinedProductCentre` | `SmoothDiagonal.refinedIntersection` | The exterior product followed by diagonal Gysin, in dimension `p+q-d` on the actual fibre product `Y ×_X Z`. |
| `ProperRefinedProduct` | `SmoothDiagonal.refinedIntersection_proper` | The proper maps of both factors simultaneously push the intersection forward along the induced map of fibre products. |
| `IntersectionPush` | `SmoothDiagonal.refinedIntersection_push_to_ambient` | For proper supports over `X`, the proper direct image of their refined product equals the ordinary intersection of the two pushed classes. |
| `DiagonalChowIntersection` | `SmoothDiagonal.intersection_comm` | Ordinary intersection on `X` is commutative in every pair of dimensions. `intersectionAt_default` forgets the explicitly displayed common degree. |
| `IntersectionNormalization` | `SmoothDiagonal.intersectionAt_fundamental`, `SmoothDiagonal.point_intersection_value` | The fundamental class intersects itself in the fundamental class when the target and its square are integral; over a field point the pairing is ordinary integer multiplication. |
| `NumericalPairing` | `SmoothDiagonal.numericalClass_zero_iff`, `SmoothDiagonal.numericalDegreePairing_nondegenerate` | For proper `X`, the complementary rational pairing is symmetric, factors through numerical equivalence on both inputs, and has zero left and right radicals on those quotients. Integral test classes already detect numerical vanishing. |

Here `SmoothDiagonal` lies inside `TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation`.
The graded exterior product, deformation Gysin, proper pushforward and degree are the existing
geometric operations; in particular the degree counts residue-field degrees, and the fibre
product retains nonreduced structure. The construction does not assert general associativity or a unit law for every class,
finite-dimensionality of numerical classes, hard Lefschetz or positivity.

**Sources.** Fulton, *Intersection Theory*, second edition, §8.1, Definition 8.1.1 and Proposition 8.1.1(c)
(refined intersection by the diagonal); The Stacks Project,
[Tag 067R](https://stacks.math.columbia.edu/tag/067R) (a section of a smooth morphism is a regular immersion, with arbitrary base),
[Tag 0FDP](https://stacks.math.columbia.edu/tag/0FDP) (the locally Noetherian smooth-diagonal criterion),
[§42.60](https://stacks.math.columbia.edu/tag/0FBR) and
[§42.62](https://stacks.math.columbia.edu/tag/0FC0) (product with supports and symmetry). The numerical equivalence convention is Fulton, Example 19.1.5(a).
