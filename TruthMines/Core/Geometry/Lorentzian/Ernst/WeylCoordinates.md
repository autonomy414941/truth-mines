# Local Weyl coordinates from the vacuum Ricci tensor

This package addresses target 4 of the `lorentzian-einstein-pde`
foundation track. It starts from an actual smooth circular spacetime
chart and its actual compatible, torsion-free, smooth connection.
In the supplied chart, the two orbit coordinates are orthogonal to the
two cyclic coordinates, the positive orbit metric is `q`, and the
Lorentzian Gram block is `G`. Both blocks depend only on the orbit
coordinates.

## What is proved

* [CircularRicci.lean](CircularRicci.lean) computes the cyclic entries of
  the actual Ricci tensor. The coordinate frame is obtained from the
  Mathlib atlas, and the connection is identified by Core's Koszul
  formula and linear index raising. The curvature is Core's commutator
  curvature and Ricci is its actual trace; no problem-specific coordinate
  Ricci expression is imported or taken as a hypothesis. The two cyclic
  coordinate fields satisfy the genuine intrinsic Killing equation.
* [WeylArea.lean](WeylArea.lean) contracts that identity by the inverse
  cyclic Gram. In vacuum, the real function $\rho=\sqrt{-\det G}$ has
  zero Laplace–Beltrami operator for the orbit metric. The same
  operator is expressed both by the covariant Hessian and by volume
  density divergence.
* [WeylCoordinates.lean](WeylCoordinates.lean) identifies $\rho$ with
  the actual Killing Gram radius and constructs $z$ on a convex local
  patch with $dz=*_{q}d\rho$. At any point with $d\rho\ne0$,
  $(\rho,z)$ is an actual Mathlib `OpenPartialHomeomorph` between
  open subsets of the orbit plane. The proof uses the positive Jacobian
  at the chosen point. The original orbit metric has the form
  $q=\lambda(d\rho\otimes d\rho+dz\otimes dz)$ for $\lambda>0$.
  The local chart is shrunk so that this holds throughout its source.

The entry point is
`TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative.vacuum_circle_chart_has_local_weyl_coordinates`.
`native_killing_area_eq` supplies the radius identification.
This is the local coordinate input to the existing
[Ernst–Mazur reduction](README.md). It does not construct the given
circular chart from Killing fields, establish that the radius has no
critical points, extend it across rods or to infinity, or give a
global uniqueness theorem.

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
