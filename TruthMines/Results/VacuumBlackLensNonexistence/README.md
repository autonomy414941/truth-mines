# Smooth Five-Dimensional Pure-Vacuum Black Lens Non-Existence

Formalization of the manifold-level specification, cohomogeneity-one `T²` solid-torus
gluing and lens-exclusion bridge (`B3`), and non-vacuity witnesses (`κ > 0` and `κ = 0`)
for smooth (`C^∞`) five-dimensional asymptotically flat stationary bi-axisymmetric
pure-vacuum (`Ric(g) = 0`) black-lens non-existence (`p ≥ 2`).

## Scope and Results

* **Flagship target (`Statement.lean`):** `Target.vacuumBlackLensNonexistence` states that
  every smooth 5D asymptotically flat stationary bi-axisymmetric pure-vacuum black hole
  exterior `S : SmoothVacuumBlackHoleExterior` has horizon cross-section homeomorphic to
  `S³` or `S¹ × S²`, and never homeomorphic to any lens space `L(p, q)` with `p ≥ 2` and
  `gcd(p, q) = 1`.
* **`B3` Weyl lens-exclusion bridge (`Claim.weylLensExclusion`, proved in `LensTopology.lean`):**
  Every `S : SmoothVacuumBlackHoleExterior` admitting a `WeylReduction S w e` into the
  merged Weyl exterior `TruthMines.Results.WeylBlackLens.VacuumExterior w e` satisfies
  `|det(v_L, v_R)| ∈ {0, 1}` (via `TruthMines.Results.WeylBlackLens.Claim.vacuumLens`),
  has horizon cross-section homeomorphic to `S³` (when `|det| = 1`) or `S¹ × S²`
  (when `det = 0`), and cannot be homeomorphic to any lens space `L(p, q)` with `p ≥ 2`
  and `gcd(p, q) = 1` (separated via fundamental groups `π₁(S³) ≃ 1`, `π₁(S¹ × S²) ≃ ℤ`,
  and `π₁(L(p, q)) ≃ ℤ/pℤ`).
* **Joint non-vacuity (`Claim.nonvacuousWitnesses`, proved in `Witnesses.lean`):**
  `SmoothVacuumBlackHoleExterior` is unconditionally inhabited in both surface-gravity
  regimes on the open manifold `{x ∈ ℝ⁵ | 0 < r(x)}` equipped with the Kerr–Schild
  equal-spin Myers–Perry family (`MyersPerryRigidity.reference a a`):
  * **`a = 0` (5D Schwarzschild–Tangherlini):** nondegenerate future horizon (`κ = 1 > 0`,
    `Ω₁ = Ω₂ = 0`, `H ≃ₜ S³`).
  * **`a = 1` (5D extremal equal-spin Myers–Perry):** degenerate future horizon (`κ = 0`,
    `Ω₁ = Ω₂ = 1 / 2`, `H ≃ₜ S³`).

## Non-Vacuity Design Choices in `Statement/Spacetime.lean`

`SmoothVacuumBlackHoleExterior` avoids standard vacuous-hypothesis pitfalls:

* Uses a `U(1)²`-invariant acausal partial Cauchy slice `Σ` rather than an `ℝ_t`-invariant
  acausal hypersurface (which is impossible wherever `T` is timelike).
* Defines the future event horizon as `ℋ⁺ = ∂ℰ ∩ I⁺(ℳ_ext)` rather than `∂ℰ ∩ J⁻(ℳ_ext)`
  (which is empty in the outer domain of communications).
* Formulates asymptotic flatness via differentiated `O_∞(r^{-α})` bounds on
  `g_{ij} - η_{ij}` in a single `ℝ_t × U(1)²`-equivariant end chart.
* Requires regular-orbit Gram signature `(+, +)` on `span(Φ₁, Φ₂)` and `det G_{3×3} < 0` on
  `span(T, Φ₁, Φ₂)` away from the rotation axes, without smuggling rod-diagram
  classification, spectral balance, or constant near-horizon shift into the hypotheses.
* Encodes the `T²`-invariant horizon cross-section topology (`CohomogeneityOneTorusHorizon`)
  purely via the solid-torus gluing `TorusGluedSpace v_L v_R` along two primitive lattice
  vectors `v_L, v_R ∈ ℤ²`.

## Module Layout

* `Statement/Lens.lean` — `S³`, `S¹ × S²`, `LensSpace p q`, `TorusGluedSpace v_L v_R`,
  `PrimitiveLatticeVec`, and `latticeDet`.
* `Statement/Spacetime.lean` — `SmoothVacuumBlackHoleExterior`, `TimeOrientation`,
  `SmoothAsymptoticDecay`, and `CohomogeneityOneTorusHorizon`.
* `Statement.lean` — `WeylReduction`, `Target.vacuumBlackLensNonexistence`,
  `Claim.weylLensExclusion`, and `Claim.nonvacuousWitnesses`.
* `LensTopology.lean` — Fundamental-group separation of `S³`, `S¹ × S²`, and `L(p, q)`,
  explicit homeomorphisms `TorusGluedSpace v_L v_R ≃ₜ S³` (`|det| = 1`) and
  `TorusGluedSpace v_L v_R ≃ₜ S¹ × S²` (`det = 0`), and `weylLensExclusion_proof`.
* `Witnesses.lean` — Full verification of `mpWitness 0` (5D Schwarzschild–Tangherlini)
  and `mpWitness 1` (5D extremal equal-spin Myers–Perry), proving `nonvacuousWitnesses_proof`.
* `Solution.lean` — Public entry point re-exporting `weylLensExclusion` and
  `nonvacuousWitnesses`.

## Connection to Manifold-to-Weyl Reduction (`B1`/`B2`)

Once the companion manifold-to-Weyl reduction modules construct a `WeylReduction S w e`
(handling both `κ > 0` and radially resolved `(R, t)` behavior at `κ = 0`) from an
arbitrary `S : SmoothVacuumBlackHoleExterior`, composing that reduction with
`weylLensExclusion` immediately discharges `Target.vacuumBlackLensNonexistence`.

## References

* S. Hollands and S. Yazadjiev, *Uniqueness theorem for 5-dimensional black holes with two
  axial Killing fields*, Commun. Math. Phys. 283 (2008), 749–768 (`arXiv:0707.2775`).
* P. T. Chruściel, *On higher dimensional black holes with abelian isometry group*,
  J. Math. Phys. 50 (2009), 052501 (`arXiv:0812.3424`).
* J. Lucietti and F. Tomlinson, *Moduli space of stationary vacuum black holes from a
  bimetric perspective*, Adv. Theor. Math. Phys. 25 (2021), 371–402 (`arXiv:2012.00381`).
* Merged chart-level Weyl exclusion: `TruthMines.Results.WeylBlackLens.Claim.vacuumLens`.
* Merged 5D Myers–Perry Kerr–Schild reference exterior:
  `TruthMines.Results.MyersPerryRigidity.ReferenceWitness`.
