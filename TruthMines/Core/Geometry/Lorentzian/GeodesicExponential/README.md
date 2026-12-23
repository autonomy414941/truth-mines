# Intrinsic geodesics, exponential map and local endpoint problem

Classical reference: C. Wendl, *Differential Geometry I*,
[lecture 22 (geodesic reparametrization, Proposition 22.2, and the exponential map), and §23.1 (normal coordinates)](https://www.mathematik.hu-berlin.de/~wendl/Winter2024/Diffgeo1/lecturenotes.pdf#page=198).
The package uses the actual smooth tangent connection on a finite-dimensional
real manifold without boundary. It requires the same smoothness hypothesis
on the covariant derivative used by the existing intrinsic curvature
modules. In particular it applies to smooth Levi-Civita connections of
either signature; metric positivity, completeness, and a prescribed
geodesic flow are not assumed.

* [SprayFlow.lean](SprayFlow.lean) applies the shared smooth ODE flow to the
  quadratic connection spray and proves affine rescaling, including
  negative and zero scale, by uniqueness.
* [ChartConnection.lean](ChartConnection.lean) proves that the spray induced
  by the actual intrinsic connection is smooth on every atlas tangent
  domain. Its finite basis expansion uses the same connection symbol as
  the existing chart curvature bridge.
* [Endpoint.lean](Endpoint.lean) proves that the normalized endpoint
  has identity differential at a zero initial velocity. It applies the
  existing smooth inverse function theorem.
* [CurveConnection.lean](CurveConnection.lean) derives the inhomogeneous
  chart transition law directly from the action of the actual
  covariant derivative. The predicate `IsGeodesicOn` uses the true
  tangent velocity and the affine geodesic equation in every maximal-atlas
  chart, with no independently supplied jet.
* [Realization.lean](Realization.lean) constructs actual smooth affine
  geodesics on the manifold for each initial state near the zero
  section, and verifies the condition in all charts.
* [Intrinsic.lean](Intrinsic.lean) proves
  `geodesic_exp_local_diffeomorphism`: at every point the local exponential
  is a smooth local diffeomorphism from the native tangent model with
  identity differential and realizes the prescribed actual tangent
  vector by a unit-affine-time endpoint.
* [EndpointPair.lean](EndpointPair.lean) derives the invertible shear
  differential of the joint map recording base point and endpoint.
  [ShortGeodesic.lean](ShortGeodesic.lean) proves `short_geodesic_bvp`:
  in a neighborhood of each point any two nearby endpoints determine
  an actual short geodesic, uniquely among the specified open initial
  state neighborhood and paths staying in the chosen chart.

These are the local exponential and two-point boundary-value
theorems, not a global geodesic-completeness or Whitehead convexity
assertion. The latter requires additional control of geodesic paths
inside the smaller neighborhood.

For related formal work, see
[ClassicalScaledSpray](https://github.com/drdedge/pseudo-riemannian-lean/blob/main/PseudoRiemannian/Matter/EnergyConditions/ClassicalScaledSpray.lean)
(`scaledEndpoint_regular`, `spray_rescale_geodesic`) and
[ClassicalNormalNeighbourhood](https://github.com/drdedge/pseudo-riemannian-lean/blob/main/PseudoRiemannian/Matter/EnergyConditions/ClassicalNormalNeighbourhood.lean)
of the coordinate-based PseudoRiemannian development. This package
constructs the corresponding smooth geodesic data using the existing
intrinsic Mathlib manifold and connection interface in arbitrary finite
dimension, with the exact zero-section differential. No external
code is copied and no new mathematical novelty is claimed.
