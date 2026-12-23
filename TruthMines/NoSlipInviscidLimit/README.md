# The no-slip inviscid limit in two dimensions

**Status: open. Nothing in this package proves or refutes the problem.** The package contains a
formal statement of the problem, a proved reformulation of it, and criteria for convergence in terms
of the time derivative of the velocity and of the vorticity near the wall.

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

## One frozen shell is enough

`FrozenShell` strengthens this criterion in two ways: smallness is needed in a single shell only, and
the observer may move along the wall. It assumes `IsSmoothNoSlipFlow`, that is, a stream function and
a pressure that are smooth in space and time for `0 < t < T`, up to the boundary.

Let `c` be a real number. For an observer who moves with the velocity `c e` the velocity `u` changes at
the rate `∂ₜ u + c (e · ∇) u`. Let `frameUnsteadiness Ω T h k (c e) u` be the integral of the modulus of
this rate over `0 < t < T` and the shell `2h < -ρ ≤ 2k`. The constants `A`, `N`, `s₀`, `h₀`, `η` below do
not depend on `ν`, on the shell or on the solution. The speed is assumed bounded by `M` below the top of
the shell.

* `IsEulerFlow.exists_frozen_shell_law`: let `s ≥ s₀` and `(A s)^N ν ≤ h₀`. If the unsteadiness of the
  shell between the heights `s ν` and `(A s)^N ν` is at most `η`, then the dissipation in the layer
  equals `c` times the momentum flux through it, up to a prescribed error. This holds for every `c`.
* `IsEulerFlow.exists_frozen_shell_criterion`: if in addition `c ≤ 0` or `1 ≤ c`, then the flow stays
  `ε`-close to the Euler flow. Nothing is assumed about the time derivative below the shell.
* `convergesToEuler_of_bounded_unsteadiness`: for such `c`, it is enough that the unsteadiness of the
  layers of thickness `K ν` has a bound that does not depend on `K`. The bound need not be small.
* `exists_unsteady_shells_of_not_convergesToEuler`: if convergence fails, then along a sequence
  `ν → 0` every shell as above has unsteadiness larger than a fixed positive constant.
* `exists_unbounded_unsteadiness_of_not_convergesToEuler`: if convergence fails, then the unsteadiness
  of the layers of thickness `K ν` is unbounded.

The case `0 < c < 1` is not covered. There the law allows, for example, a layer that moves with the
velocity `c e`, takes up momentum at some rate `Φ` and dissipates energy at the rate `c Φ`. Whether
such layers exist is not known here.

The proof rewrites the momentum equation in the moving frame (`Frame`), tests it with a truncated
stream function that equals the velocity itself below the shell, so that the time derivative there is
the exact derivative of a small kinetic energy, and picks one of many disjoint shells by the
pigeonhole principle. For `1 ≤ c` it uses that only the flux in excess of the dissipation matters
(`IsEulerFlow.exists_excess_gap_criterion`).

## Vorticity of both signs at every scale

`VorticityShell` shows that a failure of the limit needs vorticity at every distance from the wall, not
only in a layer of thickness about `ν`. It assumes `IsClassicalNoSlipFlow` and a bound `M` for the speed
in a neighbourhood of the wall.

Let `ω` be the vorticity of `u^ν`. For the shell `2h < -ρ ≤ 2k` let `minorVorticity Ω T h k u` be the
integral over `0 < t < T` of the smaller of the two numbers `∫ ω⁺` and `∫ ω⁻`, taken over the shell.
The constants `s`, `Λ`, `k₀`, `η` below do not depend on `ν`, on the shell or on the solution.

* `IsEulerFlow.exists_minorVorticity_criterion`: let `s ν ≤ h` and `Λ h ≤ k ≤ k₀`. If
  `minorVorticity Ω T h k u ≤ η log (k / h)`, then the flow stays `ε`-close to the Euler flow.
* `convergesToEuler_of_minorVorticity`: convergence holds if near the wall the part of the vorticity
  with the less frequent sign is `o(log (1 / ν))` in `L¹`. This covers vorticity of one sign and
  vorticity that is bounded in `L¹`.
* `convergesToEuler_of_interior_vorticity`: the shell may also stay at a fixed distance from the wall
  while `ν → 0`. It is enough that the same quantity for the points with `-ρ > 2h` is at most
  `c log (1 / h)` for small `ν`, for every `c > 0` and some arbitrarily small `h`.
* `exists_minorVorticity_of_not_convergesToEuler`: if convergence fails, then along a sequence `ν → 0`
  every shell as above carries more than `η log (k / h)` of vorticity of each sign.
* `IsEulerFlow.exists_vorticity_criterion`, `exists_vorticity_of_not_convergesToEuler`: the same with
  `∫ (|ω| + a ω)`, where `a` is any slowly varying function with values in `[-1, 1]`. With such a weight
  the sign that is tested may change along the wall.

The proof starts from an exact identity for `∫ g(ρ) |ρ ∇φ - φ ∇ρ|²`, where `φ` is the stream function
(`integral_relGradSq`). With `g = |ρ|⁻³` it bounds the normal velocity in all dyadic layers of the shell
together by the vorticity in the shell (`exists_relGradSq_bound`). The flux through one layer is bounded
by the normal velocity in that layer (`exists_flux_shell_bound`). Since the shell has about
`log (k / h)` dyadic layers, one of them has a small flux.

## Relation to the literature

The argument is the relative energy method of Kato (1984), applied with a test field cut off at an
arbitrary scale `h` instead of the scale `ν`. Momentum flux at the wall in the inviscid limit is
studied by Quan and Eyink (arXiv:2206.05325); Constantin, Elgindi, Ignatova and Vicol
(arXiv:1512.05674) give sufficient conditions on the product of the velocity components near the
wall. Constantin, Kukavica and Vicol (arXiv:1403.5748) prove convergence under a one-sided bound for the
vorticity in a layer of thickness about `ν`, when the Euler velocity does not change sign on the
boundary. Constantin, Lopes Filho, Nussenzveig Lopes and Vicol (arXiv:1809.03661) show that interior `L¹`
bounds for the vorticity and a condition against concentration make the weak limits weak solutions of the
Euler equations.

## Files

`Basic` (definitions and statement), `Calculus`, `Domain`, `Cutoff`, `Layer`, `LayerBounds`,
`Euler`, `Integrability`, `Gronwall`, `FluxBalance`, `Estimates`, `TwoSided`, `Equivalence`. For the
time-derivative criterion: `Vorticity`, `Truncation`, `TraceGradient`, `HoleFilling`, `Unsteady`. For
the frozen shell: `Tangency`, `Frame`, `Dissipative`, `SmoothFlow`, `ShellTime`, `FrozenShell`. For the
vorticity in shells: `HardyShell`, `NormalVelocity`, `FluxNormal`, `VorticityShell`.
