# Local three-dimensional spin geometry and Witten energy

Downstream import: `TruthMines.Core.Geometry.Lorentzian.HorizontalSpin`.
Its `horizontal_frame_orthonormal`, `horizontal_dirac_basic` and
`horizontal_spinCurvature_basic` express
the spatial metric restriction and pullback of basic spinors to the
stationary horizontal lifts, using the same orbit connection, including
the true lifted bracket with vertical twist.

The quaternionic dimension-three spin representation is the canonical
real model of the two-complex-dimensional spin module in three spatial
dimensions. This package develops its local spin geometry in a stationary quotient
chart and on a genuine Riemannian orthonormal spin trivialization.
It distinguishes the nonintegrability of the horizontal lifts from
the torsion-free connection on the spatial metric.

Mathematical references:
* Dehao Lin, [paper II, exterior classification](https://github.com/LeoLam233/einstein-maxwell-black-holes/blob/ac84bdc014bfad2a01b9e24c619d36029f6d975c/02-exterior-classification/exterior-classification.tex#L3173-L3219),
  §11 (curvature of the horizontal lifts), §14 (scalar flux, equation
  `outer-flux`), §15 (equations `spin-curv`, `spin-conformal`,
  `spin-energy`). The computations here use the genuine metric-compatible
  torsion-free connection and actual manifold differential calculus.
* The classical Schrödinger–Lichnerowicz formula (Lawson and Michelsohn,
  *Spin Geometry*, Theorem II.8.8, equation (8.18)) is proved in its
three-dimensional local form as
  `FramedGeometry.lichnerowicz` in the real Clifford representation
  of Spin(3) on quaternions. The spin connection, gauge law and conformal
  covariance likewise use this standard representation. The symbol extends
through Mathlib’s native Clifford algebra by its universal property.

The ambient curvature convention is R(X,Y)Z = ∇ₓ∇ᵧZ−∇ᵧ∇ₓZ−∇_[X,Y]Z,
Ric(z,y) = tr(x ↦ R(x,y)z), and C(v)² = −|v|².
The local spin trivialization is an ordered positive orthonormal tangent
frame; a separate global spin structure supplies transition functions.
The local Spin(3) gauge law proves equality of connection and Dirac
expressions on the common domain of supplied smooth frames under their
transition functions. No global gluing or restriction construction is
asserted. The theorem uses the Levi-Civita action on differentiable fields,
not equality on arbitrary functions. The metric itself is
the existing `PseudoRiemannianMetric`, and the connection is the existing
Mathlib covariant derivative with genuine compatibility, torsion and
smoothness conditions.

| Module | Contents |
| --- | --- |
| HorizontalLift | Actual lapse and shift, genuine horizontal lift bracket and gauge invariance, basic spinor directional differentiation, nonintegrable three-dimensional example |
| CliffordThree | Quaternion Clifford and spin Lie-algebra formulas and curvature contraction |
| FramedConnection | Actual Levi-Civita frame rotation and Cartan curvature, genuine Ricci/scalar curvature contraction |
| DirectionalCalculus | Actual manifold directional product rules and Lie-bracket commutator |
| SpinConnection | Ordinary untwisted spin connection and its actual curvature |
| DiracLichnerowicz | Corrected covariant Hessian, Dirac square and Lichnerowicz identity |
| SpinGauge | Actual Clifford compatibility under spin gauge transitions, scalar curvature and rough-Laplacian covariance, basis-invariant Dirac contraction |
| ConformalSpin | Koszul conformal difference, lift of the connection change, 3D Dirac covariance |
| DiracCurrent | True connection-trace divergence and real unweighted Dirac energy |
| RegularizedFlux | Positive fourth-root regularization, variable-regularizer square completion and genuine weighted current |
| BoundaryFlux | Actual normal current and quantitative scalar/Dirac flux comparison, finite-area mixed growing/zero-spinor rim integral, compact geometric boundary comparison, trace naturality and integrated energy under connection-preserving isometric transport |

No global spin structure, existence of Dirac solutions, stationarity of
a given spacetime, automatic connection preservation across arbitrary
truncation maps (the integrated theorem explicitly requires it), black-hole exterior classification, or global rigidity
is asserted by these local formulas alone.
