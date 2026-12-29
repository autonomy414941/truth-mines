# Single-rod boundary uniqueness for the vacuum Ernst equations

This is the boundary comparison step for the approved
`lorentzian-einstein-pde` track. The downstream declaration is
`TruthMines.Results.BlackHoleUniqueness.WeylMazur.vacuum_weyl_prolate_boundary_unique`
in [WeylErnstBoundaryUnique.lean](../../../../Results/BlackHoleUniqueness/WeylErnstBoundaryUnique.lean).
It applies to two actual Lorentzian Ricci-flat Weyl charts with a common
single rod and matching boundary data. It returns pointwise equality on the
full exterior of the axial norms and of the normalized orbit-space twists.
The equation for the comparison function is **derived from the vacuum
charts**, using the axial Mazur identity in this package.
The corresponding Core entry for already reduced solutions is
`TruthMines.Core.Geometry.Lorentzian.Ernst.Prolate.vacuum_ernst_boundary_unique`
in [RodComparison.lean](RodComparison.lean); it takes matrix-current conservation
rather than two spacetime chart inputs.

### Native Core boundary uniqueness and Kerr instantiation

Without importing `TruthMines.Results.BlackHoleUniqueness`, two Core modules in this
directory connect `NativeWeylVacuumChartOn` directly to
`Prolate.vacuum_ernst_boundary_unique`:

- [WeylBoundaryUnique.lean](WeylBoundaryUnique.lean)
  (`TruthMines.Core.Geometry.Lorentzian.Ernst.WeylNative`):
  - `native_weyl_prolate_boundary_unique`: for two native Ricci-flat
    circular Weyl charts over a common single rod half-length `c ≥ 0`
    (covering both non-degenerate `c > 0` and extremal `c = 0`) satisfying
    `Prolate.MatchedRodData`, proves pointwise equality of the axial norms
    `X₁ = X₂` and normalized twists `Y₁ = Y₂` across the full exterior
    `domain c`.
  - `native_weyl_eq_ernst_solution`: compares one `NativeWeylVacuumChartOn`
    chart against any conserved Ernst solution satisfying `MatchedRodData`.
  - `native_weyl_spherical_boundary_unique`: restates the uniqueness result
    on the spherical exterior (`s > c`, `|t| < 1`).
- [KerrWeylUnique.lean](KerrWeylUnique.lean)
  (`TruthMines.Core.Geometry.Lorentzian.Ernst.Kerr`):
  - Explicit prolate Kerr data (`kerrRod`, `kerrRadius`, `kerrSigma`,
    `kerrDelta`, `kerrA`, `kerrAxisFactor`, `kerrAxialNorm`,
    `kerrDragging`, `kerrTwist`, `kerrOrbitFactor`) for all `m > 0` and
    `|a| ≤ m`, covering non-degenerate Kerr (`|a| < m`), Schwarzschild
    (`a = 0`, `c = m`), and degenerate extremal Kerr (`|a| = m`, `c = 0`).
  - Unconditional reduced Ernst verification: `kerr_isWeylTwist`,
    `kerr_twistResidual_zero`, `kerr_normResidual_zero`, and
    `kerr_current_conservation`.
  - Rod and asymptotic matching via `Prolate.MatchedRodData.of_regular_axis`:
    `kerr_matchedRod_of_regular_axis` and `kerr_matched_self`.
  - Unconditional uniqueness corollaries: `native_weyl_unique_eq_kerr`,
    `native_weyl_unique_eq_kerr_of_regular_axis`,
    `native_weyl_unique_eq_schwarzschild`, and
    `native_weyl_unique_eq_extremal_kerr`.
  - Smooth 4D Lorentzian metric construction on `weylExterior`:
    `weylModelForm`, `weylLorentzianMetric`, and `kerrLorentzianMetric`
    (verifying smoothness and signature `(−, +, +, +)` even inside
    ergoregions; full 4D `ricciTensor = 0` of `kerrLorentzianMetric` is not
    proved or claimed here).

## Coordinates and cutoff

For rod half-length `c ≥ 0`, set `a = r² − c²` and `b = 1 − y²` on
`r > c`, `−1 < y < 1`. The Weyl coordinates are
`ρ = √(ab)`, `z = ry`. The prolate-to-spherical change
`s = √(ρ²+z²)`, `t = z/s` preserves the Weyl coordinates and covers
the spherical exterior. The inverse uses the distances to the focal
points `z = ±c`. The Lean proof checks the second-order transformation

$$
L_c(f(s,t))=\frac{r^2-c^2y^2}{s^2}(L_0f)(s,t),
\qquad L_c F=\partial_r(a\,\partial_r F)+\partial_y(b\,\partial_y F).
$$

Thus the real comparison scalar furnished by the vacuum Mazur identity
is subharmonic for `L_c` in the correct prolate chart. It has no imposed
axis Dirichlet value or assumed vanishing boundary flux. On a finite
truncation with `ab ≥ δ`, the comparison proof uses the harmonic
logarithmic cutoff `log(ab)` and a small strictly subharmonic radial
perturbation. The cutoff is removed before sending the outer radius to
infinity. Bounds on each finite truncation suffice; no uniform estimate
for every radius is needed in the finite-cutoff argument.

## Required geometric data and scope

`MatchedRodData` states the raw orbit-space estimates: positive lower and
finite upper bounds for each `X/b` on finite rod neighborhoods, a finite
bound for `(Y₂−Y₁)/b` there, and the common normalized asymptotic data
`X/(r²b) → 1` and `(Y₂−Y₁)/(r²b) → 0` uniformly in `y`. In particular it
contains **no** assumption on the subharmonicity, boundedness, or boundary
value of the Mazur deviation. Those properties follow in the proof.
`MatchedRodData.of_regular_axis` is a sufficient specialization: it builds
the finite-strip estimates from positive continuous scaled norms up to
the rod, equal normalized twist values on both exterior axis components,
and an angular derivative bound on each finite strip. This bound may
depend on the strip radius. The asymptotic twist estimate is separate.
For example, if the angular derivative of the twist difference is
uniformly bounded only near infinity, the same two endpoint conditions
and the mean-value estimate bound `|(Y₂−Y₁)/b|` there. Dividing by `r²`
then gives the required asymptotic estimate.

| Classical ingredient | Lean data or conclusion |
| --- | --- |
| Prolate operator in [§8.3, equation (8.18)](https://doi.org/10.12942/lrr-2012-7) | For `c > 0` the radial rescaling `r=cx` gives `L_c`. The checked coordinate covariance also covers `c=0` and is used on the actual Weyl-chart deviation. |
| Nonnegative subsolution in [§8.4, equations (8.24) and (8.27)](https://doi.org/10.12942/lrr-2012-7) | The physical chart supplies `X>0` and the vacuum Mazur identity; prolate covariance multiplies it by a positive factor. |
| Control near the axis and rod in equation (8.28) | `localScale` bounds the trace deviation on every finite truncation, including approaches to the endpoints. It is geometric input, not a boundary value or flux for the deviation. |
| Decay in equation (8.29) | `infinityScale` gives uniform decay of the trace deviation. The spherical radius satisfies `s²=r²−c²b`, so the two radial exhaustions have the same infinity. |
| Geometric derivation of the input bounds | Not formalized here. For example, [Chruściel–Costa §6.5, (6.38)–(6.42)](https://arxiv.org/abs/0806.0016) analyze the horizon-axis junction in spacetime. |

### Examples of the scale

For Schwarzschild of mass `m>0`, take the half-length `c=m` and write
the areal radius as `r+m`. Then `X=(r+m)²b` and the normalized twist is
zero. Thus `X/b=(r+m)²` is positive on the closed strip and
`X/(r²b)=(1+m/r)²` tends uniformly to one. In these conventions
the radial flux of `log X` is `2(r−m)` and the polar flux is `−2y`,
which give `L_c log X=0`. The example at the end of
[RodComparison.lean](RodComparison.lean) checks these boundary data through
`MatchedRodData.of_regular_axis` in Lean.

For the degenerate Kerr example, `c=0`, write `R=r+m`,
`Σ=R²+m²y²` and `|J|=m²`. The standard axial data
([Dain, Appendix A, (A1)–(A3)](https://arxiv.org/abs/1008.0019)) give

$$
\frac Xb=\frac{(R^2+m^2)^2-m^2r^2 b}{\Sigma},
\qquad
\omega=2J(y^3-3y)-\frac{2Jm^2 y b^2}{\Sigma}
$$

in the stated twist normalization. The norm factor at the point end is
`4m²/(1+y²)`, strictly positive, and the rational twist is smooth with
bounded angular derivative on every closed finite strip. Its endpoint
values are opposite constants determined by `J`. The normalized norm
tends uniformly to one at infinity. These checks concern the displayed
example, not every regular zero-length limit: for example, the flat
axial factor `X=r²b` does not satisfy the positive rod lower bound.

This formalizes the single-rod *uniqueness implication* of the classical
Robinson–Mazur/Bunting comparison; compare
[Chruściel–Costa–Heusler, §8.4, equations (8.27)–(8.29)](https://doi.org/10.12942/lrr-2012-7)
and [Chruściel–Costa, §6.6, Theorem 6.2 and Corollary 6.3](https://arxiv.org/abs/0806.0016).
Their separate derivation of boundary estimates from global spacetime
regularity, notably at the rod endpoints, is not claimed here. Neither
the existence of a global axial reduction and normalized twist nor
global spacetime Kerr uniqueness is a conclusion of this PR.
