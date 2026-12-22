# Local Weyl coordinates from the vacuum Ricci tensor

This package addresses target 4 of the `lorentzian-einstein-pde`
foundation track. It starts from an actual smooth circular spacetime
chart and its actual compatible, torsion-free, smooth connection.
In the supplied chart, the two orbit coordinates are orthogonal to the
two cyclic coordinates, the positive orbit metric is `q`, and the
Lorentzian Gram block is `G`. Both blocks depend only on the orbit
coordinates. The model is the standard `EuclideanSpace ℝ (Fin 4)`
used by the existing Lorentzian chart API, with standard coordinate
order (stationary, orbit₀, orbit₁, axial). The sum type is only the
indexing of the displayed block matrices.

## What is proved

* [CircularRicci.lean](CircularRicci.lean) computes the cyclic entries of
  the actual Ricci tensor. The coordinate frame is obtained from the
  Mathlib atlas, and the connection is identified by Core's Koszul
  formula and linear index raising. The generic
  [ChartCurvature.lean](../ChartCurvature.lean) takes the native
  curvature trace in an arbitrary finite model basis; the circular
  computation specializes this common result and reduces its coefficients.
  No problem-specific coordinate Ricci expression is a hypothesis.
  The two cyclic fields satisfy the genuine intrinsic Killing equation.
* [WeylArea.lean](WeylArea.lean) contracts that identity by the inverse
  cyclic Gram. In vacuum, the real function $\rho=\sqrt{-\det G}$ has
  zero Laplace–Beltrami operator for the orbit metric. The same
  operator is expressed both by the covariant Hessian and by volume
  density divergence.
* [WeylOrbitChart.lean](WeylOrbitChart.lean) supplies the smooth
  conjugate and conformal orbit-plane chart. Its named positive
  conformal factor is smooth, as are the chart and its inverse.
* [WeylCoordinates.lean](WeylCoordinates.lean) proves the two cyclic
  fields are intrinsic Killing fields and identifies the actual radius
  with their Gram radius. On a convex orbit patch the real Hodge
  conjugate satisfies $dz=*_{q}d\rho$. At each noncritical point the
  actual local chart $(\rho,z)$ has
  $q=\lambda(d\rho\otimes d\rho+dz\otimes dz)$ with $\lambda>0$.
  The fields and coefficient smoothness are derived from the supplied
  spacetime metric, not asserted as independent data.
* [OrbitChartLift.lean](OrbitChartLift.lean) changes the two orbit
  coordinates and leaves the cyclic pair fixed. This gives a smooth
  chart in the same four-dimensional maximal atlas. Its actual metric
  has the unchanged cyclic Gram block and scalar Euclidean orbit
  block on a full coordinate neighborhood of each lifted slice point.

The entry point is
`TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative.vacuum_circle_chart_has_local_weyl_coordinates`.
It is a local step toward the [Ernst–Mazur reduction](README.md), not a
direct construction of its full input. The further $(r,y)$ change of
variables, the positive axial-norm and potential form in that chart,
and the actual twist potential are separate. No claim is made about
constructing initial circular charts, ruling out critical points,
extending charts across rods or to infinity, or global uniqueness.

## Native Minkowski instance

[MinkowskiWeylCoordinates.lean](MinkowskiWeylCoordinates.lean) applies the
full theorem to the actual smooth Minkowski metric in Mathlib's
cylindrical polar chart, on the positive-radius half-plane. The
coordinate metric is computed by the derivative of the actual inverse
polar chart, and vanishing Ricci is proved for the actual affine
connection. The common affine model connection lemmas also replace the
previous specialized copies used by the regular rod corner example.

## Classical source

Chruściel, Costa and Heusler,
[*Stationary Black Holes: Uniqueness and Beyond*, §8.2](https://doi.org/10.12942/lrr-2012-7),
Eq. (8.9) and the paragraph leading to Eq. (8.12). The physical positive
orbit block here is used without a conformal rescaling; on a
two-dimensional base the harmonic equation and the one-form Hodge star
are unchanged by conformal rescaling. The result is a formalization of
the classical local construction, not a new black-hole theorem.
