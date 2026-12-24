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
* [AffineParameter.lean](AffineParameter.lean) is the shared actual affine
  reparameterization law, for all slopes and smooth affine connections.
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

These local exponential and short two-point boundary-value theorems do
not by themselves assert Whitehead convexity. The convex-neighborhood
theorem below adds the required control of every geodesic path within the
smaller neighborhood. None of these results asserts global geodesic completeness.

For related formal work, see
[ClassicalScaledSpray](https://github.com/drdedge/pseudo-riemannian-lean/blob/main/PseudoRiemannian/Matter/EnergyConditions/ClassicalScaledSpray.lean)
(`scaledEndpoint_regular`, `spray_rescale_geodesic`) and
[ClassicalNormalNeighbourhood](https://github.com/drdedge/pseudo-riemannian-lean/blob/main/PseudoRiemannian/Matter/EnergyConditions/ClassicalNormalNeighbourhood.lean)
of the coordinate-based PseudoRiemannian development. This package
constructs the corresponding smooth geodesic data using the existing
intrinsic Mathlib manifold and connection interface in arbitrary finite
dimension, with the exact zero-section differential. No external
code is copied and no new mathematical novelty is claimed.

## Whitehead convex normal neighborhoods

[Whitehead.lean](Whitehead.lean), `whitehead_convex_normal_neighborhood`, constructs arbitrarily small **actual open convex normal neighborhoods** of every point for any smooth affine tangent connection on a finite-dimensional real Euclidean-model manifold. The joint normal exponential map is a smooth diffeomorphism from an open velocity domain (star-shaped over each base point) to the product of the neighborhood with itself, written in one actual smooth chart. Every pair has a genuine affine geodesic segment wholly inside this neighborhood, with joint smooth dependence as a manifold-valued map. It is unique among **all** smooth affine geodesic segments with these endpoints lying in the neighborhood, not merely the solutions satisfying an initial velocity bound or extending in the same chart beyond the endpoints.

[WhiteheadBounds.lean](WhiteheadBounds.lean) proves the missing estimates: a geodesic confined to a sufficiently small chart ball cannot begin with excessive initial speed, by a first-exit estimate on scaled time and the displacement bound; its squared chart radius is convex wherever radius times the quadratic acceleration bound is at most one. [WhiteheadChart.lean](WhiteheadChart.lean) supplies the uniform acceleration bound from compactness and actual spray continuity, and extends the existing connected open-interval uniqueness to closed segments. The construction uses the original explicit spray realization and endpoint inverse. It does not assume an inner product on the tangent connection or a positive spacetime metric.

Classical reference: J. H. C. Whitehead, [*Convex regions in the geometry of paths*, Quarterly Journal of Mathematics os-3 (1932), 33–42](https://doi.org/10.1093/qmath/os-3.1.33); see also N. Hicks, [*Notes on Differential Geometry*, §9.4](https://www.sas.rochester.edu/mth/sites/doug-ravenel/otherpapers/hicks.pdf#page=197). The theorem is local and does not assert global geodesic completeness or metric length minimization.


## Gauss's lemma and the first jet of the normal metric

[GaussLemma.lean](GaussLemma.lean), `intrinsic_gauss_lemma`, constructs the actual Levi-Civita connection and a genuine local exponential chart on a tangent ball for **any smooth pseudo-Riemannian metric**, with no restriction on signature. For every vector in this ball, the differential of the actual exponential preserves the metric pairing of its radial multiples with every second vector, including null vectors. The true chart connection symbol at the center is zero, and the first derivative of the actual pulled-back bilinear metric is zero. Normal radial curves are the actual affine geodesics, not an assumed coordinate property.

The more general `intrinsic_gauss_of_radial_chart` derives the same mixed radial pairing and zero first jet in **every actual smooth normal chart with an open star-shaped source**, including non-ball sources, from its compatible torsion-free connection and genuine radial geodesics. The radial geodesic equation yields the zero radial Christoffel correction on the interior of the ray; smoothness extends it to both ends. `GaussMetricAlgebra.radial_pairing_star` then proves the identity on the full open star-shaped source. The tangent-ball theorem above specializes this argument. See also [Minguzzi, Theorem 2.6](https://doi.org/10.1007/s41114-019-0019-x).

The existing [intrinsic exponential construction](Intrinsic.lean) now exposes its exact radial identity on the tangent ball while retaining the earlier local-diffeomorphism theorem. [NormalMetricChart.lean](NormalMetricChart.lean) obtains the genuine chart metric rate and symmetric connection symbol from metric compatibility and torsion-freeness. [GaussMetricAlgebra.lean](GaussMetricAlgebra.lean) derives mixed radial pairings by differentiating the constant radial energy and integrating along the actual normal rays. This proves the full mixed identity locally, not just the orthogonal-vector consequence or a positive definite specialization.

Classical references: B. Ammann, [*Differential Geometry II*, §2.6, Lemma 2.6.1](https://ammann.app.uni-regensburg.de/lehre/2021s_diffgeo2/Diffgeo2.pdf#page=74); A. L. Besse, [*Einstein Manifolds*, 1.45–1.46](https://people.math.osu.edu/derdzinski.1/courses/6702/Einstein-Manifolds-1.pdf#page=13). The normal metric first-jet statement uses the original chart basis, so no choice of orthonormal frame is required. It does not assert length minimization, a global exponential map, or geodesic completeness.

The [global maximal geodesic flow and exponential domain](../GeodesicFlow/README.md) now build on these same local and normal-neighborhood results. The global construction identifies its local fiber restrictions with the genuine normal exponential and proves finite-endpoint extension and precise completeness criteria.
