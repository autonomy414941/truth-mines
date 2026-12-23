# The no-slip inviscid limit in two dimensions

**Status: open. Nothing in this package proves or refutes the problem.** The package contains a
formal statement of the problem and a proved reformulation of it.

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

## Relation to the literature

The argument is the relative energy method of Kato (1984), applied with a test field cut off at an
arbitrary scale `h` instead of the scale `ν`. Momentum flux at the wall in the inviscid limit is
studied by Quan and Eyink (arXiv:2206.05325); Constantin, Elgindi, Ignatova and Vicol
(arXiv:1512.05674) give sufficient conditions on the product of the velocity components near the
wall.

## Files

`Basic` (definitions and statement), `Calculus`, `Domain`, `Cutoff`, `Layer`, `LayerBounds`,
`Euler`, `Integrability`, `Gronwall`, `FluxBalance`, `Estimates`, `TwoSided`, `Equivalence`.
