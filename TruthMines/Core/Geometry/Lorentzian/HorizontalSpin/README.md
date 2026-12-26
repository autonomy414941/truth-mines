# Horizontal geometry and ordinary spatial spinors

Downstream import: `TruthMines.Core.Geometry.Lorentzian.HorizontalSpin`.
Its `horizontal_frame_orthonormal` and `horizontal_dirac_basic` are
the direct bridge from stationary horizontal lifts to the same spatial
Levi-Civita spin geometry.

This package develops the local spin geometry in a stationary quotient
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
  *Spin Geometry*, Chapter II, §8) is proved as
  `FramedGeometry.lichnerowicz` in the real Clifford representation
  of Spin(3) on quaternions. The spin connection, gauge law and conformal
  covariance likewise use this standard representation.

The ambient curvature convention is R(X,Y)Z = ∇ₓ∇ᵧZ−∇ᵧ∇ₓZ−∇_[X,Y]Z,
Ric(z,y) = tr(x ↦ R(x,y)z), and C(v)² = −|v|².
The local spin trivialization is an ordered positive orthonormal tangent
frame; a separate global spin structure supplies transition functions.
The local Spin(3) gauge law permits the spin connection and Dirac operator
to glue under those transitions. The metric itself is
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
| SpinGauge | Actual Clifford compatibility under spin gauge transitions and basis-invariant Dirac contraction |
| ConformalSpin | Koszul conformal difference, lift of the connection change, 3D Dirac covariance |
| DiracCurrent | True connection-trace divergence and real unweighted Dirac energy |
| RegularizedFlux | Positive fourth-root regularization, variable-regularizer square completion and genuine weighted current |
| BoundaryFlux | Actual normal current and quantitative scalar/Dirac flux comparison, finite-area rim integral, compact isometric truncation bridge to the genuine divergence theorem |

No global spin structure, existence of Dirac solutions, stationarity of
a given spacetime, black-hole exterior classification, or global rigidity
is asserted by these local formulas alone.
