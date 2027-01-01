# Chow correspondence action and degree adjointness

Let X and Y be smooth proper schemes of constant relative dimensions dX
and dY over an arbitrary field k. All Chow groups here use the actual
scheme-theoretic fibre products, rational equivalence and diagonal
refined Gysin maps. In particular, dimensions at points and degrees of
closed points retain their residue-field multiplicities.

## Chow algebras

Import `RationalChowRing` and `NumericalChowRing` in the
`TruthMines.Core.AlgebraicGeometry.EtaleMotives.Deformation` subtree. Their
declarations live in the existing
`TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation.SmoothDiagonal`
namespace.

The rational Chow algebra is the codimension-graded direct sum of
the groups obtained by tensoring integral Chow groups with Q over Z.
The multiplication is the rationalization of the diagonal Gysin
intersection product. The integral ring coefficient map is the
canonical ring homomorphism taking each homogeneous class to
its tensor with 1. Numerical classes use the already existing
complementary-degree radical. The trace associativity theorem implies
that these radicals form an ideal for the intersection product, so the
product, unit and graded rational algebra descend. The degree
functional on this graded algebra is the genuine complementary
intersection pairing in complementary codimensions. No
finite-dimensionality or positivity assumption is needed.

| Construction or property | Declaration |
| --- | --- |
| Rational multiplication and algebra | `rationalIntersectionHom`, `rationalChowRing`, `rationalChowRingAlgebra` |
| Integral coefficient map | `integralToRational`, `integralToRational_of` |
| Trace associativity | `rationalIntersectionDegree_assoc` |
| Product respecting the degree radicals | `ker_le_rationalToNumericalMul_left`, `ker_le_rationalToNumericalMul_right` |
| Numerical multiplication and algebra | `numericalIntersectionHom`, `NumericalChowRing`, `numericalChowRingAlgebra` |
| Canonical surjective graded algebra map | `rationalToNumerical`, `rationalToNumerical_of`, `rationalToNumerical_surjective` |
| Actual complementary degree of a product; zero-cycle normalization | `numericalRingDeg_of_mul`, `numericalRingDeg_integral_top` |

## Correspondences

Import `FultonNumericalCorrespondence` in the same subtree.

For an integral correspondence Γ of dimension p on X ×ₖ Y and an
integral Chow class w of dimension q on X, the correspondence action
cuts on the common fibre product over X and properly pushes to Y.
Its value is in CH_(p+q−dX)(Y). The graph of any morphism of proper schemes with smooth source acts by
that morphism’s proper pushforward in every degree, and the diagonal
acts as the identity, after the canonical integer degree transport.
The transpose is proper pushforward
under the actual factor swap. Rationalization supplies the
Q-bilinear action.

The principal theorem is **degree adjointness**: for complementary
dimensions on both sides, the degree of Γ_*(w) intersected with u
on Y equals the degree of w intersected with (Γᵗ)_*(u) on X. The
proof compares two orders of genuine diagonal refined Gysin cuts on
the four-factor common support and uses the actual proper transports.
It needs neither proper intersection of the supports nor a
finite-dimensional cycle group. It implies that each rational
correspondence preserves numerical equivalence in its Chow-class
argument, so the action and transpose adjointness descend to the
numerical Chow groups.

| Construction or property | Declaration |
| --- | --- |
| Actual integral/rational transpose and involution | `chowCorrespondenceTranspose`, `rationalCorrespondenceTranspose`, `rationalCorrespondenceTranspose_involutive` |
| Actual integral/rational action | `chowCorrespondenceAction`, `rationalCorrespondenceAction` |
| Graph normalization and diagonal identity | `chowGraphAction`, `rationalGraphAction`, `chowDiagonalAction`, `rationalDiagonalAction`, `numericalDiagonalAction` |
| Integral and rational transpose degree adjointness | `chowCorrespondenceAction_adjoint`, `rationalCorrespondenceAction_adjoint` |
| Preservation of the numerical radical | `ker_numerical_le_rationalCorrespondenceAction` |
| Numerical action and adjointness | `numericalCorrespondenceAction`, `numericalCorrespondenceAction_mk`, `numericalCorrespondenceAction_adjoint` |
| Codimension-graded action and numerical ring-degree adjointness | `numericalSquareCodimAction`, `numericalSquareCodimAction_ringDegree_adjoint` |

For homogeneous self-correspondences of codimension c on X of dimension d,
the operators extend linearly to the full graded Chow spaces with shift
i ↦ i+c−d; the canonical graded algebra quotient
intertwines these two full-space actions
(`rationalToNumerical_intertwines`). A general correspondence
is not claimed to act by an algebra homomorphism.

The correspondence argument remains a **rational Chow class**.
The action is constructed in the refined-support form. The comparison
with the ordinary product formula using flat pullback along the first
projection on a smooth product is not separately formalized.
This chapter does not construct a correspondence category,
numerical motives, a cohomological action,
or any standard conjecture. In particular, it does not replace a
canonical adic cycle-class map by an arbitrary linear map.

**Sources.** W. Fulton, [*Intersection Theory*, 2nd ed.](https://doi.org/10.1007/978-1-4612-1700-8),
Definitions 16.1.1–2 (transpose and correspondence actions in the classical presentation),
Proposition 16.1.1(b) (involution), Definition 8.1.1, Theorem 6.4, Proposition 8.1.1(b)–(c) and
Example 8.1.7 (refined product, independent Gysin interchange,
commuting refined products and projection formula), Remark 16.1(iii) and
Example 19.3.9 (numerical equivalence and its graded ideal).
The degree-adjointness identity is the projection-formula consequence
of these constructions, not Proposition 16.1.2(c), which concerns
the action of graphs of morphisms; the pushforward half is implemented
by the graph normalization above, not the transposed-graph Gysin pullback. The three-factor exterior swap in the proof is the
heterogeneous-support extension of the existing same-scheme swap,
not a second definition of the intersection product. Compare also the Stacks Project
[§45.3, Correspondences](https://stacks.math.columbia.edu/tag/0FFZ);
our action is written in homological grading and the covariant direction.
Thus our covariant graph corresponds to the transposed graph in the
contravariant grading of Stacks Lemma 45.3.6(3)(a). The refined-support
product and projection formula are also described in Stacks §42.62.

**Related formalization.** AxiomMath's independent Stacks project,
[GraphAction.lean at d759079](https://github.com/AxiomMath/Stacks/blob/d759079eeb1f37f8ae49e7c725b6b6838ac64a9e/StacksFrontier/AlgebraicGeometry/WeilCohomology/Correspondences/GraphAction.lean),
formalizes graph actions in a separate Chow/Gysin construction, including
smooth-projective rational normalization and proper-scheme graph results.
At the same revision, Transpose.lean includes transpose involutivity and
CompositionAction.lean treats compatibility with composition of
correspondences for its diagonal class families.
Here the integral refined-support action over the existing Core Chow
groups is the starting point, and the central result is its integral and
rational degree adjointness for two schemes, followed by numerical descent.
The external formalization is a comparison only; no dependency or proof
code from it is used.
