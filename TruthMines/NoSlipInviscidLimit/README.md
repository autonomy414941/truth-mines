# The no-slip inviscid limit in two dimensions

**Status: open. Nothing in this package proves or refutes the problem.** The package contains a
formal statement of the problem, a proved reformulation of it, and a criterion for convergence in
terms of the time derivative of the velocity near the wall.

## The problem

Let `Ω` be a smooth bounded simply connected planar domain and `u₀` a smooth divergence-free field
with compact support in `Ω`. Let `u^ν` solve the Navier-Stokes equations with viscosity `ν`, no-slip
boundary condition and initial velocity `u₀`, and let `e` solve the Euler equations with the same
initial velocity. Does `u^ν` converge to `e` in `L²(Ω)`, uniformly on every interval `[0, T]`, as
`ν → 0`? The formal statement is `InviscidLimitProblem` in `Basic.lean`.

## What is proved

Write `e = ∇^⊥ψ` with `ψ = 0` on the boundary. For a layer thickness `h`, let `v_h = ∇^⊥((1 - ζ_h) ψ)`
be the part of `e` in the wall layer of thickness about `h`, where `ζ_h` is a smooth cutoff. The wall
flux is

    F_h(t) = ∫_Ω u^ν · (u^ν · ∇) v_h dx.

It involves only products of two velocity components, with no derivative of `u^ν`.

* `energy_flux_balance`: an exact identity for `∫₀ᵗ F_h`.
* `IsEulerFlow.gap_le_of_flux_le`: if `∫₀ᵗ F_h ≤ Φ` for all `t ≤ T`, then
  `sup ‖u^ν - e‖² ≤ K (Φ + √h + ν/h)`.
* `IsEulerFlow.abs_flux_le_of_gap_le`: if `sup ‖u^ν - e‖² ≤ Y`, then
  `|∫₀ᵗ F_h| ≤ K (√Y + Y + √h + √(ν/h))`.
* `convergesToEuler_iff_flux_scale`: convergence is equivalent to `∫₀ᵗ F_{δ(ν)} → 0` uniformly in
  `t`, for any `δ(ν) → 0` with `ν/δ(ν) → 0`.
* `convergesToEuler_iff_flux_macroscopic`: the same with `ν → 0` first and `h → 0` afterwards.
* `IsEulerFlow.exists_flux_of_gap`: if convergence fails, the time-integrated flux is bounded below
  at every thickness `h` between a large multiple of `ν` and a small constant.
* `convergesToEuler_iff_correlation`: convergence is equivalent to `∫_Ω u^ν(t) · e(t) dx → ‖u₀‖²`
  uniformly in `t`.
* `inviscidLimitProblem_iff_wallFluxProblem`: the open problem is equivalent to `WallFluxProblem`.

The constants depend only on `Ω`, `T` and the Euler flow, not on `ν`, `h` or the solution.

## A time-derivative criterion

`Unsteady` adds two hypotheses on the solutions and derives convergence from them.

* `IsClassicalNoSlipFlow`: for `0 < t < T` the solution is smooth up to the boundary and satisfies the
  momentum equation pointwise. This is classical in two dimensions, but it is assumed here, not proved.
* The speed is bounded by a constant `M`, uniformly in `ν`, in the layers of thickness `K ν`.

Let `unsteadiness Ω T h u` be the integral of `|∂ₜ u|` over `0 < t < T` and the wall layer of
thickness about `h`.

* `convergesToEuler_of_unsteadiness`: if `unsteadiness Ω T (K ν) (u ν) → 0` as `ν → 0` for every `K`,
  then `u ν` converges to the Euler flow.
* `IsEulerFlow.exists_unsteadiness_criterion`: the quantitative form, with one `K` and one threshold
  for each tolerance `ε`.
* `exists_unsteadiness_of_not_convergesToEuler`: if convergence fails, then for some `K` the
  unsteadiness of the layer of thickness `K ν` stays above a positive constant along a sequence
  `ν → 0`.

The integral does not change under the scaling `x ↦ ν x`, `t ↦ ν t`. A wall layer that is steady in
the frame of the wall, or changes slowly on its own time scale, therefore cannot cause a failure of the
limit. The proof tests the momentum equation at a fixed time with a truncated stream function
(`Truncation`), absorbs the errors by hole filling over many scales (`exists_hole_filling`), and bounds
the wall flux by the vorticity in the layer (`abs_wallFlux_le`).

## Relation to the literature

The argument is the relative energy method of Kato (1984), applied with a test field cut off at an
arbitrary scale `h` instead of the scale `ν`. Momentum flux at the wall in the inviscid limit is
studied by Quan and Eyink (arXiv:2206.05325); Constantin, Elgindi, Ignatova and Vicol
(arXiv:1512.05674) give sufficient conditions on the product of the velocity components near the
wall.

## Files

`Basic` (definitions and statement), `Calculus`, `Domain`, `Cutoff`, `Layer`, `LayerBounds`,
`Euler`, `Integrability`, `Gronwall`, `FluxBalance`, `Estimates`, `TwoSided`, `Equivalence`. For the
time-derivative criterion: `Vorticity`, `Truncation`, `TraceGradient`, `HoleFilling`, `Unsteady`.
