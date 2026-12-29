# Ordinary differential equations

The local nonlinear flow and smooth-dependence machinery is in
`LocalFlow.lean`, `Nemytskii.lean`, `SmoothFlow.lean`, and `Flowbox.lean`.

## Finite-interval linear transport

`WeightedLinearVolterra.lean` gives the exponential-weight construction on
Mathlib's `unitInterval`, for continuous functions with values in
`Fin n → ℝ`. The coefficient takes values in continuous linear endomorphisms;
no spacetime chart, curvature, or other geometric assumptions are required.

- `weightedVolterraI01` is the bounded bilinear Volterra operator
  `WΛ(M,w)(t) = exp(-Λ t) ∫₀ᵗ exp(Λ s) M(s) w(s) ds`.
  `norm_weightedVolterraI01_le` proves its operator bound
  `‖WΛ(M)‖ ≤ ‖M‖ / Λ` for `Λ > 0`.
- `weightedLinearCurveI01` uses this operator and the Neumann inverse to
  construct the scaled inhomogeneous solution. For a real time-rescaling
  factor `ρ`, continuous coefficients `M,F` and initial vector `x`, the
  contraction condition is `‖WΛ(ρ • M)‖ < 1`. It is satisfiable by choosing
  the positive weight `Λ` sufficiently large.
- `weightedLinearCurveI01_integral_eq` proves the unweighted integral
  equation `u(t) = x + ρ ∫₀ᵗ (M(s)u(s)+F(s)) ds` under that
  contraction condition. `eq_weightedLinearCurveI01_of_integral`
  proves uniqueness among continuous curves satisfying the same equation.

This is the operator and integral-equation engine extracted from the
verified characteristic transport construction in
`Results/SubextremalKerrHorizonGluing/NullConstraintSystem.lean`.
The geometry-specific ray parameterization, finite-regularity chart smoothness
proof and original public result-facing declarations remain in that package.
