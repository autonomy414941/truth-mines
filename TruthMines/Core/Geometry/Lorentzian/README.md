# Lorentzian geometry

[Basic.lean](Basic.lean) defines smooth nondegenerate metrics, including index-one Lorentzian metrics, on Mathlib's tangent bundle. It is also the starting point for the existing Bel–Robinson files.

## Intrinsic connections and chart components

* [LeviCivitaChart.lean](LeviCivitaChart.lean) defines compatibility via the derivative of the metric pairing. It proves the Koszul identity and uniqueness of a compatible torsion-free Mathlib connection on differentiable fields. The local pairing test also compares two candidate values without requiring globally defined connections.
* [ChartFrame.lean](ChartFrame.lean) pulls the coordinate fields back through any member of the maximal smooth atlas, proves they commute, and identifies the geometric derivative with the coordinate derivative on its source.
* [ChartIndex.lean](ChartIndex.lean) uses nondegeneracy, not positivity, to prove that the metric matrix in a finite tangent basis is invertible and raises covector components.
* [AtlasReference.lean](AtlasReference.lean) builds a torsion-free pointwise reference on actual tangent spaces. [MetricConnection.lean](MetricConnection.lean) constructs a compatible torsion-free covariant derivative using the [existing algebraic musical isomorphism](BelRobinson.lean) and the [continuous bilinear metric correction](MetricAdjustment.lean). No regularity of the reference connection, or positivity of the metric, is assumed.
* [ConnectionRegularity.lean](ConnectionRegularity.lean) identifies the local action in Mathlib's Hom-bundle trivialization and proves that a smooth chart coefficient field carries a smooth vector field to a smooth endomorphism-valued section at the chart center.
* The [four-dimensional chart theorem](../../../BlackHoleUniqueness/ManifoldConnection.lean), `intrinsicChartLeviCivita4_holds`, proves existence of a **smooth** compatible torsion-free connection for every smooth nondegenerate metric on a manifold modeled on ℝ⁴. It gives uniqueness on differentiable tangent-field germs and identifies its coefficients with the application's original `christoffel4` in every maximal-atlas chart. Curvature, the Ricci trace and Killing fields are separate stages.

## Intrinsic curvature and the vacuum Ricci tensor

* [CurvatureOperator.lean](CurvatureOperator.lean) forms the commutator of two covariant derivatives minus the derivative along the Lie bracket. First-slot tensoriality defines a tangent endomorphism and its ordinary trace.
* [CurvatureBianchi.lean](CurvatureBianchi.lean) proves the algebraic first Bianchi identity on smooth germs. [CurvatureTensor.lean](CurvatureTensor.lean) obtains a continuous trilinear curvature tensor in each tangent fibre, proves its cyclic identity, and contracts it to a bilinear Ricci tensor. With the application's convention, `Ric(z,y) = tr (x ↦ R(x,y)z)`.
* [The four-dimensional chart theorem](../../../BlackHoleUniqueness/ManifoldCurvature.lean) recovers the original `riemann4` and `ricci4` components in every maximal-atlas chart of the intrinsic metric. [The Weyl–Papapetrou application](../../../BlackHoleUniqueness/IntrinsicWeylErnstRicci.lean) concludes that the whole bilinear Ricci tensor vanishes, not just a formal coordinate array.

## Stationary axisymmetric reduction

[Ernst/](Ernst/README.md) proves the weighted nonnegative Robinson–Mazur
divergence identity for the axial norm and twist. It connects to the
actual Weyl–Papapetrou Ricci equations and does not assume or establish
the global black-hole boundary conditions.

## Differential Bianchi and curvature divergence

* [ConnectionFormBianchi.lean](ConnectionFormBianchi.lean) computes the covariant exterior derivative of the true curvature of a smooth local connection form. The [native four-dimensional application](../../../BlackHoleUniqueness/DifferentialBianchi4.lean) proves both the non-vacuum once-contracted identity and the source-free vacuum equation.
* [CurvatureDivergence.lean](CurvatureDivergence.lean) takes the basis-independent trace of the genuine differentiated Riemann tensor. The [component comparison](../../../BlackHoleUniqueness/ManifoldCurvatureDerivative.lean) uses the same Levi–Civita connection in all four index corrections; [tensoriality](CurvatureDerivativeTensorial.lean) extends the conclusion to arbitrary smooth field germs. The [vacuum theorem](../../../BlackHoleUniqueness/ManifoldVacuumBianchi.lean) gives the linear curvature-divergence equation used in the separate quadratic conservation theorem below.

## Signed Lorentzian vacuum realization

* [TimelikeFrame.lean](TimelikeFrame.lean) derives the positive orthogonal complement from a coordinate frame, without assuming an existing Lorentzian metric. The converse reuses the prescribed unit observer basis in [BelRobinsonObserver.lean](BelRobinsonObserver.lean). [The dimension-four signature comparison](../../../BlackHoleUniqueness/IntrinsicSignature.lean) constructs the actual intrinsic index-one witness from a coordinate certificate and recovers the complete matrix criterion in every basis.
* The model-independent [intrinsic vacuum predicate](Vacuum.lean) is defined on the existing Lorentzian metric using its actual smooth tangent connection and fibrewise Ricci tensor. [The vacuum realization theorem](../../../BlackHoleUniqueness/IntrinsicVacuumRealization.lean) identifies the existing coordinate vacuum predicate with an actual smooth Lorentzian metric on the open manifold whose full Ricci tensor vanishes. [The polar application](../../../BlackHoleUniqueness/IntrinsicPolarVacuum.lean) realizes the original north/south distorted-Kerr metrics and their Killing generator chartwise on one common collar, not as a global glued spacetime.

## Superenergy of actual vacuum curvature

* [MetricCurvatureSymmetry.lean](MetricCurvatureSymmetry.lean) proves skew-adjointness of the actual curvature endomorphism using metric compatibility in commuting chart fields. [LoweredRiemann.lean](LoweredRiemann.lean) lowers the real trilinear curvature to the project's Weyl tensor interface and identifies its inverse-metric contraction, including its sign and slot order. [VacuumSuperenergy.lean](VacuumSuperenergy.lean) proves the full future-causal dominant inequality and the pointwise equivalence between zero observer energy and zero actual Riemann curvature for a vacuum spacetime.

* [The local conservation theorem](../../../BlackHoleUniqueness/ManifoldBelRobinsonConservation.lean) shows that the covariant divergence of this very same quadratic tensor vanishes on arbitrary smooth local test fields in every four-dimensional Ricci-flat spacetime. The supplied connection differentiates both the curvature and the four vector arguments. The proof uses a genuinely moving normal frame, its varying inverse Gram matrix, and the [exact polarized Maxwell decomposition](BelRobinsonPolarization.lean). The [polar application](../../../BlackHoleUniqueness/IntrinsicPolarSuperenergy.lean) supplies the conservation law on both original distorted-Kerr collars. This is local tensor conservation, not a global flux or cosmic-censorship theorem.

## Intrinsic Killing fields

* [KillingEquation.lean](KillingEquation.lean) identifies the metric Lie derivative with the symmetrized covariant derivative of a differentiable field. It gives a bilinear vanishing criterion on arbitrary local tests.
* [The chart comparison](../../../BlackHoleUniqueness/ManifoldKilling.lean) identifies this condition with the existing four-dimensional Killing equation, without assuming a coordinate identity. The [polar realization](../../../BlackHoleUniqueness/IntrinsicPolarKilling.lean) constructs the two chartwise smooth metrics from their actual distorted-Kerr coefficients.

## Marked spacelike developments: pointwise comparison and rigidity

* [LocalIsometry](LocalIsometry.lean) defines smooth isometries of open sets by equality of the true tangent pairings and shows that they preserve the induced metric of any marking. [SpacelikeMarking](SpacelikeMarking.lean) models genuine smooth embeddings with unit timelike normal and positive induced form. In any finite codimension-one model its two-sided collar is **constructed**, with the original tangential parametrization and prescribed normal. [SpacelikeCollar](SpacelikeCollar.lean) supplies the transverse inverse function argument used here.
* [AffineGermRigidity](AffineGermRigidity.lean) proves local determination of a smooth affine map by one first jet directly from its connection equation. The [Lorentzian specialization](../../../VacuumTrappedSurfaces/IsometryGermRigidity.lean) derives that equation from the real chart metric and extends uniqueness across connected sets.
* [Marked geometric uniqueness](../../../VacuumTrappedSurfaces/EmbeddedGeometricUniqueness.lean) constructs, near each initial point, a smooth local isometry of two Ricci-flat four-dimensional spacetimes with identical first and signed second forms on a common abstract spacelike hypersurface. The identification preserves the marking and chosen normal and is unique as a germ. This is the pointwise classical geometric uniqueness theorem ([Choquet-Bruhat, VIII.5.1(2)](https://academic.oup.com/book/56195/chapter/443488559)); it is **not** yet a common globally hyperbolic development of the whole surface or the maximal development theorem ([Sbierski, §2](https://arxiv.org/html/1309.7591v3#S2)).
