# Single-rod boundary uniqueness for the vacuum Ernst equations

This is the boundary comparison step for the approved
`lorentzian-einstein-pde` track. The downstream declaration is
`TruthMines.BlackHoleUniqueness.WeylMazur.vacuum_weyl_prolate_boundary_unique`
in [WeylErnstBoundaryUnique.lean](../../../../BlackHoleUniqueness/WeylErnstBoundaryUnique.lean).
It applies to two actual Lorentzian Ricci-flat Weyl charts with a common
single rod and matching boundary data. It returns pointwise equality on the
full exterior of the axial norms and of the normalized orbit-space twists.
The equation for the comparison function is **derived from the vacuum
charts**, using the axial Mazur identity in this package.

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
`MatchedRodData.of_regular_axis` builds the data from continuous positive
scaled norms on the closed strip, the same normalized twist on both
exterior axis components, an angular derivative bound for the twist
difference, and the asymptotic norm estimate.

This formalizes the single-rod *uniqueness implication* of the classical
Robinson–Mazur/Bunting comparison; compare
[Chruściel–Costa–Heusler, §8.4, equations (8.27)–(8.29)](https://doi.org/10.12942/lrr-2012-7)
and [Chruściel–Costa, §6.6, Theorem 6.2 and Corollary 6.3](https://arxiv.org/abs/0806.0016).
Their separate derivation of boundary estimates from global spacetime
regularity, notably at the rod endpoints, is not claimed here. Neither
the existence of a global axial reduction and normalized twist nor
global spacetime Kerr uniqueness is a conclusion of this PR. The result
covers both a positive half-length and the zero-length case **when** the
corresponding estimates hold.
