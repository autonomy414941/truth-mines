# Ordinary local three-dimensional quaternionic spin geometry

Import `TruthMines.Core.Geometry.Lorentzian.SpinThree`.

This is the canonical local quaternionic three-dimensional spin
construction, not a general spin-bundle definition in disguise.

* Lawson and Michelsohn, [*Spin Geometry*](https://press.princeton.edu/books/hardcover/9780691085425/spin-geometry),
  Chapter II, §5, pp. 119–120: the three-dimensional Dirac operator
  in the fundamental quaternionic representation. Theorem II.8.8,
  equation (8.18): the Schrödinger–Lichnerowicz identity. The present
  construction proves its local three-dimensional form from the
  genuine smooth Levi-Civita derivative, rather than assuming the
  spin curvature.
* Chruściel, [*Lectures on Energy in General Relativity*](https://homepage.univie.ac.at/piotr.chrusciel/teaching/Energy/Energy.pdf),
  §3.2 equations (3.2.2), (3.2.13), (3.2.14), and the explicitly
  three-dimensional curvature contraction in (3.2.17): the ordinary
  Witten current and energy identity. Ginoux, *The Dirac Spectrum*,
  §8.8, integrates the same standard spinor identity with a normal flux.
* John M. Lee, [*Introduction to Riemannian Manifolds*](https://doi.org/10.1007/978-3-319-91755-9)
  (2nd edition), Proposition 5.13: naturality of the Levi-Civita
  connection. The generic `MetricIsometryNaturality` module proves
  the covariant-derivative and divergence naturality using actual
  vector-field pullbacks and the Koszul formula, including models
  with corners.

The three-dimensional quaternionic representation extends through
Mathlib's actual Clifford algebra, and the operator itself uses its
native generators. The smooth real spin connection is built from
the metric-compatible torsion-free connection, whose existence and
smoothness use the existing metric API. The chosen orthonormal
frame is local; scalar curvature and the operator under a genuine
smooth spin transition are independent of it in the stated sense.

| Module | Contents |
| --- | --- |
| CliffordThree | Native negative Euclidean Clifford representation on quaternions, pure symbols, infinitesimal spin rotation |
| FramedConnection | Genuine Levi-Civita frame and curvature, scalar-curvature contraction and frame independence |
| DirectionalCalculus | Manifold directional derivatives and actual bracket commutator |
| SpinConnection | Ordinary spin connection, Clifford compatibility, actual differential spin curvature |
| DiracLichnerowicz | Covariant spin Hessian and classical local Lichnerowicz formula |
| SpinGauge | Covariance from Koszul uniqueness, Dirac and rough Laplacian covariance |
| ConformalSpin | Three-dimensional conformal covariance |
| DiracCurrent | Ordinary Witten current and pointwise divergence |
| WittenFlux | Standard compact energy identity with actual transported outward normal, from derived metric naturality and the geometric divergence theorem |

No global spin bundle, global Dirac solution theory, black-hole
classification, or stationary-manuscript-specific regularized
energy is claimed by this classical local package.
