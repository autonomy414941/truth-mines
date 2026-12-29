# Intrinsic Gauss-Codazzi geometry

Classical reference: E. Gourgoulhon,
[3+1 Formalism and Bases of Numerical Relativity](https://arxiv.org/abs/gr-qc/0703035),
§2.5, equations (2.92), (2.95), (2.101), (2.103), and §4.3 (vacuum constraints).
The ambient signature is mostly positive, with the signed second form
$K(U,V)=G(n,\nabla^M_U V)=-G(\nabla^M_U n,V)$ on the embedded
hypersurface. All derivatives, connections and tensors below are those
of the native Mathlib manifold and its actual tangent bundle.

* [InducedMetric.lean](InducedMetric.lean) constructs the positive definite
  induced metric as a smooth bilinear section, not another coordinate
  metric type.
* [AdaptedFrame.lean](AdaptedFrame.lean) identifies the actual normal and
  pushforward of spatial chart directions in the Gaussian atlas.
* [SecondForm.lean](SecondForm.lean) and [InitialForms.lean](InitialForms.lean)
  construct the symmetric smooth second fundamental form from the
  derivative of a genuine normal extension. The result satisfies
  the existing `SpacelikeMarking.HasSecondForm` for every allowed
  differentiable field extension and every compatible torsion-free
  ambient connection.
* [ConnectionSplit.lean](ConnectionSplit.lean) proves the actual
  Gauss–Weingarten first-derivative identities.
* [CurvatureSplit.lean](CurvatureSplit.lean) restricts the true full
  coordinate curvature equation to the initial slice, deriving the
  tangential derivatives and both ambient curvature components.
* [GaussCodazzi.lean](GaussCodazzi.lean) and
  [CovariantSecondForm.lean](CovariantSecondForm.lean) identify the
  uncontracted Gauss and Codazzi tensors on arbitrary tangent values.
  The latter proves that the two connection corrections cancel the
  derivative of arbitrary field extensions.
* [ConstraintTrace.lean](ConstraintTrace.lean) and
  [VacuumConstraints.lean](VacuumConstraints.lean) construct signed
  orthonormal tangent frames and contract the native Ricci and
  second-form derivative tensors. [MeanCurvature.lean](MeanCurvature.lean)
  defines the scalar mean curvature as the ordinary trace of the native
  shape operator and proves that its actual manifold differential equals
  the trace of the covariant second-form derivative, via metric compatibility.
  The classical vacuum Hamiltonian and momentum equations thus contain
  the genuine scalar trace and its differential, not assumptions.

The central entry point is
`SpacelikeMarking.exists_nativeGaussCodazzi`:
it constructs the actual induced Levi-Civita connection and the
intrinsic smooth symmetric second fundamental form, with the full
Gauss and Codazzi identities on the whole marked manifold and
vacuum constraints at any point where the ambient Ricci tensor is zero.
`SpacelikeMarking.vacuum_initialForms` starts directly from the
existing intrinsic vacuum predicate. Arbitrary finite spatial dimensions
are covered, without compactness, a single global chart, a prior
coordinate metric, or a Cauchy or Einstein evolution assumption.

## Intrinsic initial data and the converse evolution theorem

[InitialData.lean](InitialData.lean) defines `VacuumInitialData` directly on
an arbitrary smooth spatial manifold: a positive intrinsic metric, a smooth
symmetric second form and the genuine Hamiltonian/momentum equations. The
shared [MetricContractions.lean](MetricContractions.lean),
[ChartData.lean](ChartData.lean) and
[CovariantSecondTensor.lean](CovariantSecondTensor.lean) identify the ordinary
inverse-Gram contractions and chart covariant derivatives with their actual
tangent versions. The generalized mean curvature is the same trace and
trace differentiation theorem as above, not a new coordinate proxy.
[InitialDataChart](../../../../Results/VacuumTrappedSurfaces/InitialDataChart.lean)
uses the existing marked-development `formCoordinates` for both initial
tensors and identifies its metric entries with `ManifoldDivergence.chartGram`
on every boundaryless chart. [ChartGramPosDef](../ChartGramPosDef.lean) gives
the shared basis positivity proof used by both the established boundary
geometry and the initial-data bridge. This proves that all actual
three-dimensional atlas charts satisfy the existing Einstein PDE constraints. The converse whole-slice evolution result is
[WholeInitialCauchyDevelopment](../../../../Results/VacuumTrappedSurfaces/WholeInitialCauchyDevelopment.lean).
