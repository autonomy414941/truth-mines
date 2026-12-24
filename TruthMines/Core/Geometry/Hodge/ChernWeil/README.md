# Chern–Weil theory of smooth idempotents

This Foundation module proves the idempotent presentation of the complex
de Rham Chern character on a finite-dimensional real smooth manifold
without boundary. A smooth idempotent matrix `p` has the closed
representatives

\[
\operatorname{ch}_n(p)
  = \left[\frac{\operatorname{Tr}(p\,(dp)^{2n})}{n!\,(2\pi i)^n}\right]
  \in H^{2n}_{\mathrm{dR}}(M;\mathbb C).
\]

The coefficient follows [Karoubi, *Lectures on K-theory*, Lecture 1,
PDF p. 4](https://webusers.imj-prg.fr/~max.karoubi/Publications/71.pdf#page=4).
See also [Khalkhali, *Basic Noncommutative Geometry*, §4.1,
pp. 162–164](https://www.math.uwo.ca/faculty/khalkhali/files/BNCG_1sted.pdf#page=176)
for the Grassmann connection of an idempotent and
[Melrose, *K-theory*, Lecture 20, (L20.30)](https://math.mit.edu/~rbm/18.157-F05-Chapter20.pdf#page=5)
for the tensor-product identity. Applied to the same curvature matrix
`F`, Melrose's factor `i/(2π)` and Karoubi's `1/(2π i)` differ by a minus
sign, hence the two scalar normalizations differ by `(-1)^n` in degree
`2n`. The Lean representative uses Karoubi's normalization.

## Verified scope

- [ProjectorChern.lean](ProjectorChern.lean) constructs the normalized
  closed representatives in the actual quotient of closed forms by
  exact forms.
- [ProjectorHomotopy.lean](ProjectorHomotopy.lean) proves additivity
  under block sum, invariance under polynomial idempotent homotopy,
  and invariance under algebraic equivalence of smooth idempotents.
  Algebraic equivalence is witnessed by rectangular smooth matrices
  with products equal to the respective idempotents. The finite
  polynomial cylinder makes transgression a genuine exterior
  coboundary without any analytic integration assumptions.
- [TensorCurvature.lean](TensorCurvature.lean) proves the curvature
  formula and the Chern-character convolution in every degree:
  `ch_n(p ⊗ q) = Σ_(a+b=n) ch_a(p) ∪ ch_b(q)`. The product on the
  right is the genuine de Rham cup product, not a model on a fixed
  vector space or on an algebra of invariant torus forms.
- [DeRhamCup.lean](DeRhamCup.lean) supplies the associativity, graded
  commutativity and constant unit laws of this cup product, for the
  even graded-ring interface described below.

Forms use Mathlib tangent spaces, manifold derivatives, and continuous
alternating maps. The new modules use the same covector product as the
existing Hodge development; in particular
[ComplexTori/ExteriorShuffle.lean](../ComplexTori/ExteriorShuffle.lean)
now imports the shared shuffle construction in
[CovectorShuffle.lean](../CovectorShuffle.lean). The forms have complex
values, but their closed and exact submodules and quotient use the
underlying real scalars. On a compact complex torus,
[ComplexTori/ChernWeilDeRham.lean](../ComplexTori/ChernWeilDeRham.lean)
(building on the form-level comparison in
[Semiregularity/TorusComparison.lean](../Semiregularity/TorusComparison.lean))
identifies this quotient with the constant alternating covectors,
compatibly with the torus de Rham quotient.

## Genuine smooth complex bundles

[BundleSplitting.lean](BundleSplitting.lean) constructs weighted finite
trivializations for Mathlib smooth complex bundles with a fixed finite
coordinate model fiber `κ → ℂ` over a compact Hausdorff finite-dimensional
real manifold modeled on `𝓘(ℝ,E)`, without boundary. The associated
finite trivial bundle has actual split maps with product the identity of
each original fiber. Matrices obtained from different weighted atlases
are related by rectangular inverse maps on their images, so the
Chern-character component of the actual bundle is independent of those
choices. See [Nestruev, *Smooth Manifolds and Observables*, Ch. 12](https://doi.org/10.1007/978-3-030-45650-4_12)
for the geometric bundle and projective-module construction.

[BundleIsomorphism.lean](BundleIsomorphism.lean) proves that
`bundleChernCharacterComponent_eq_of_smoothIso` identifies the classes of
two different native bundle families via a fiberwise complex-linear
equivalence smooth in both directions on their real total spaces, even
when the coordinate indices differ. The component in degree zero is
the constant de Rham class of the rank
(`bundleChernCharacterComponent_zero_eq_rank`).

[SmoothTensorBundle.lean](SmoothTensorBundle.lean) constructs the genuine
smooth tensor bundle from the product charts and identifies its fibers
with the native complex tensor products. Its smooth projector is the
Kronecker product of the original projectors up to coordinate reindexing.
The theorem `bundleChernCharacterComponent_tensor` proves the tensor
formula on the genuine smooth bundles in all degrees, without a supplied
atlas, in the normalization already used above.
`weightedTensorComplexCore_baseSet` and
`weightedTensorComplexCore_coordChange` characterize its native chart
domains and transition operators.
`bundleChernCharacterComponent_tensor_of_smoothIso` gives the same
formula for any smoothly identified native tensor-bundle model; it
does not depend on the presentation of the tensor bundle.
The classical formula is
[Melrose, Lecture 20, Eq. (L20.30)](https://math.mit.edu/~rbm/18.157-F05-Chapter20.pdf#page=5).

Compactness in these bundle results is used to obtain a finite projector
presentation. The ring construction on finite projective modules does
not require a compact base.

## The even de Rham ring and the Grothendieck Chern character

[EvenDeRhamRing.lean](EvenDeRhamRing.lean) assembles the actual even
de Rham quotients using their graded cup multiplication. Vanishing
above the model dimension guarantees finite support.
[SmoothProjectorKZero.lean](SmoothProjectorKZero.lean) constructs the
unital ring homomorphism
`grothendieckChernCharacter` into that ring, using the defining
isomorphism, direct-sum and tensor relations.

This is a presentation of the Grothendieck ring of actual finite
projective modules over the Mathlib ring of smooth complex functions.
[SmoothProjectiveImage.lean](SmoothProjectiveImage.lean) proves that
every such module has a smooth projector presentation and that
rectangular equivalence is exactly isomorphism of the images. The ring
presentation has its universal property for ring maps.
[ProjectiveModuleKZero.lean](ProjectiveModuleKZero.lean) proves that
the positive class respects actual module isomorphisms, direct sums
and tensor products, and that its degreewise Chern character is the
geometric curvature-trace class of every presentation. Moreover
`exists_projectiveModule_difference` expresses every virtual class as a
difference of two classes of actual finite projective modules. We do not
compare this presentation with a separately constructed additive-group
completion.

[BundleSectionSplitting.lean](BundleSectionSplitting.lean) proves finite
projectivity for the actual smooth sections of native compact bundles
with fixed finite coordinate model fibre.
[BundleChernOperations.lean](BundleChernOperations.lean) identifies
their positive classes with the native bundle classes, and proves
additivity for Mathlib's actual smooth bundle direct sum by identifying
its smooth sections with the pair of component sections. The theorems
`bundleGrothendieckClass_tensor_of_smoothIso` and
`bundleTotalChernCharacter_tensor_of_smoothIso` establish tensor
multiplicativity for any native tensor-bundle model with a smoothly
invertible identification, using the same smoothness interface as the
degreewise result above. Their conclusions do not depend on the charts.
This is the smooth projector route to
[Melrose, Proposition 45 and (L20.32)](https://math.mit.edu/~rbm/18.157-F05-Chapter20.pdf#page=4)
with the complex normalization stated above. It does not claim a
comparison to rational or singular cohomology, an Atiyah–Hirzebruch
isomorphism, or a statement about algebraic cycles. The next sections
describe the Hodge type comparison for holomorphic bundles, first in
degree two and then in every even degree.

## Holomorphic first Chern type

[HolomorphicFirstChernType.lean](HolomorphicFirstChernType.lean) proves
that on any finite-dimensional compact Hausdorff complex manifold, the
degree-two component of the existing native bundle Chern character has
a closed representative of Hodge type (1,1). This weight is the same
pointwise covector weight as in the torus Hodge development, applied to
the manifold's genuine smooth forms.

The proof keeps the actual Mathlib bundle atlas under realification.
In every holomorphic frame, the accepted weighted presentation gives
a split inclusion and retraction. The inherited Hermitian Gram metric
gives the local Chern coefficient. The trace of its difference with
the Grassmann connection descends under both bundle-frame changes and
holomorphic changes of base coordinates. The two-form in
[ChartFirstChern.lean](ChartFirstChern.lean) is the existing normalized
projector curvature trace corrected by the exterior derivative of
that global one-form. Its class is unchanged, and its local expression
is the normalized trace of the type-(1,1) Chern curvature.

This is the degree-two case. It does not identify de Rham with rational
or singular cohomology, construct algebraic cycle classes, or address
the Hodge conjecture.

## Holomorphic Chern character in every degree

[HolomorphicChernTypes.lean](HolomorphicChernTypes.lean) proves that the
existing character component in every degree `2n` has a closed
representative of pointwise Hodge type `(n,n)` on the same compact
complex manifold and native holomorphic bundle. The normalization and
underlying smooth realification are those of the existing character.

The common native-frame and coordinate gluing now retains the complete
endomorphism correction `D = U(A - B)V`, where `A` and `B` are the
Hermitian Chern and Grassmann coefficients. The two ambient connections
with coefficients `[P,dP]` and `[P,dP] + D` both preserve `P`. Their
projected curvature traces are compared by the polynomial cylinder for
geometric exterior forms. The ambient curvature may have an additional
complementary block: only the projection to the split image is shown
to have type `(1,1)`. The genuine wedge preserves the full circle
character, giving the higher balanced types. Formal parameter
integration identifies the classes in the existing de Rham quotient,
including degree zero.

The classical inputs are
[Demailly, Chapter V, Theorem 12.4](https://people.math.harvard.edu/~demarco/Math274/Demailly_ComplexAnalyticDiffGeom.pdf#page=269)
and
[Melrose, Proposition 45](https://math.mit.edu/~rbm/18.157-F05-Chapter20.pdf#page=4).
The theorem asserts neither rationality of the class in a singular
comparison nor algebraic-cycle surjectivity.

## Related mechanization

The [XuGo projection Chern–Weil family](https://github.com/euc-ai/xugo/tree/1f568911d77e/library/proofs/manifold/chern_weil)
contains the related Chern isomorphism, direct-sum, and tensor theorems.
Its documented character uses real parts of complex traces (with its
own curvature sign) in XuGo's model and kernel. The result here makes
no first-formalization claim: it supplies the complex-coefficient
statements, formal polynomial transgression, and Mathlib/Core-native
differential forms and cup product in Lean. The
[LeanPool singular construction](https://github.com/LeanPool/lean-pool/blob/8b229617fa1e149c838ea816f4ecc3c8e9b68c89/LeanPool/AtiyahSinger/Topology/ChernCharacterKZero.lean)
proves the multiplicative Chern character on geometric topological
K-theory with rational singular target. The development here instead
produces classes of genuine complex-valued smooth differential forms
for native Mathlib bundles. It does not identify these two targets or
reuse the external implementation.
[Masa's Hodge reduction](https://github.com/Masa202611/hodge_conjecture_lean/blob/main/HodgeConjectureLean/Algebraic/ConjectureAndReductions.lean)
takes the algebraic Chern equivalence as an input to its structural
reduction. It does not construct a smooth-function module or de Rham
ring Chern character. The related
[Tau Ceti characteristic-classes status](https://github.com/TauCetiProject/TauCetiRoadmap/blob/main/TauCetiRoadmap/CharacteristicClasses/STATUS.md)
describes its Chern-character layer at `065d36b` as formal polynomials,
not yet classes of actual bundles; the project also has a separate
topological first Chern class.
For holomorphic bundles,
[O'Desky, AG.0368](https://andrewodesky.com/rh/lean/GlobalTheory.ChernCalc.dbarCoh_chernFld/)
compares Dolbeault classes of determinant Chern forms of compatible
local matrix families. The statement here instead compares every trace
power with the existing geometric bundle character in the ordinary
smooth de Rham quotient over the same manifold.
