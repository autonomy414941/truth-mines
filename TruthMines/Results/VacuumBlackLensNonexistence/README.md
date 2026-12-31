# Smooth Five-Dimensional Pure-Vacuum Black Lens Non-Existence

Formalization of the manifold-level specification, cohomogeneity-one `T²` solid-torus
gluing and lens-exclusion bridge (`B3`), and joint non-vacuity witnesses (`κ > 0` and
`κ = 0`, including explicit geometrically faithful Weyl reductions) for smooth (`C^∞`)
five-dimensional asymptotically flat stationary bi-axisymmetric pure-vacuum (`Ric(g) = 0`)
black-lens non-existence (`p ≥ 2`).

## Scope and Results

* **Flagship target (`Statement.lean`):** `Target.vacuumBlackLensNonexistence` states that
  every smooth 5D asymptotically flat stationary bi-axisymmetric pure-vacuum black hole
  exterior `S : SmoothVacuumBlackHoleExterior` has horizon cross-section homeomorphic to
  `S³` or `S¹ × S²`, and never homeomorphic to any lens space `L(p, q)` with `p ≥ 2` and
  `gcd(p, q) = 1`. It is structured to become the sole `Claim.*` upon Stage 2 closure of
  the manifold-to-Weyl reduction.
* **`B3` Weyl lens-exclusion bridge (`Claim.weylLensExclusion`, proved in `LensTopology.lean`):**
  Every `S : SmoothVacuumBlackHoleExterior` admitting a geometrically faithful
  `WeylReduction S w e` into `TruthMines.Results.WeylBlackLens.VacuumExterior w e`
  satisfies `|det(v_L, v_R)| ∈ {0, 1}` (via `TruthMines.Results.WeylBlackLens.Claim.vacuumLens`),
  has horizon cross-section homeomorphic to `S³` (when `|det| = 1`) or `S¹ × S²`
  (when `det = 0`), and cannot be homeomorphic to any lens space `L(p, q)` with `p ≥ 2`
  and `gcd(p, q) = 1` (separated via fundamental groups `π₁(S³) ≃ 1`, `π₁(S¹ × S²) ≃ ℤ`,
  and `π₁(L(p, q)) ≃ ℤ/pℤ`).
* **Joint non-vacuity (`Claim.nonvacuousWitnesses`, proved in `WitnessBase.lean`,
  `Witnesses.lean`, and `WitnessReductions.lean`):**
  Both `SmoothVacuumBlackHoleExterior` and the tightened `WeylReduction` interface are
  unconditionally inhabited in both surface-gravity regimes on the open manifold
  `{x ∈ ℝ⁵ | 0 < r(x)}` equipped with the Kerr–Schild equal-spin Myers–Perry family
  (`MyersPerryRigidity.reference a a`):
  * **`a = 0` (5D Schwarzschild–Tangherlini):** nondegenerate future horizon (`κ = 1 > 0`,
    `Ω₁ = Ω₂ = 0`, `H ≃ₜ S³`) with explicit `WeylReduction` onto
    `WeylBlackLens.Tangherlini.field` / `Tangherlini.rods` (`timeScale = 1`, `basis = I₂`).
  * **`a = 1` (5D extremal equal-spin Myers–Perry):** degenerate future horizon (`κ = 0`,
    `Ω₁ = Ω₂ = 1 / 2`, `H ≃ₜ S³`) with explicit `WeylReduction` onto
    `WeylBlackLens.ExtremeMP.field` / `ExtremeMP.rods` (`timeScale = 1`, `basis = -I₂`).

## Geometric Formulation in `Statement/Spacetime.lean` and `Statement.lean`

`SmoothVacuumBlackHoleExterior` and `WeylReductionData` encode the standard geometric
hypotheses faithfully without vacuous-hypothesis pitfalls or multi-horizon loopholes:

* **Manifold and global regularity:** 5D smooth second-countable Hausdorff manifold with
  a globally defined smooth `ℝ_t × U(1)²` Killing isometry action (`T, Φ₁, Φ₂`), pure-vacuum
  Ricci flatness (`Ric(g) = 0`), a smooth time orientation (`TimeOrientation`), and an
  `ℝ_t × U(1)²`-equivariant asymptotically flat end diffeomorphism (`endChart` /
  `endChartInv`) with standard 5D Newtonian differentiated falloff `g_{ij} - η_{ij} = O_∞(r^{-α})`
  for `α ≥ 2`.
* **Global hyperbolicity and topology of the domain of outer communications:**
  `ℰ = I⁺(ℳ_ext) ∩ I⁻(ℳ_ext)` is strongly causal with compact causal diamonds (`J⁺(p) ∩ J⁻(q)`)
  and simply connected (`SimplyConnectedSpace ℰ`).
* **Chruściel Def. 4.1 slice regularity & single connected smooth embedded event horizon:**
  A closed connected `U(1)²`-invariant acausal partial Cauchy slice `Σ ⊆ ℰ ∪ ℋ⁺` with a
  smooth embedded `SpacelikeMarking` on `Σ ∩ ℰ` everywhere transverse to `T` (`slice_T_transverse`,
  valid inside ergoregions), asymptotically flat end compatibility `Σ ∩ ℳ_ext = endChart '' {x⁰ = 0}`
  (`slice_end_compat`, ruling out asymptotically null graphs), a smooth `U(1)²`-equivariant
  two-sided spacelike collar (`sliceCollar`) extending `Σ` across the compact connected
  3-manifold boundary `H = Σ ∩ ∂ℰ` transversely to `ℋ⁺`, and an intrinsic `KillingHorizon`
  (`HorizonGeometry.lean`) on `ℝ × H` parameterized by `stationFlow` covering the entire future
  event horizon `ℋ⁺ = ∂ℰ ∩ I⁺(ℳ_ext)` with future-directed null generator
  (`horizon_generator_future`) and constant surface gravity `κ ≥ 0` everywhere on `ℋ⁺`.
* **Explicitly recorded classical interior hypotheses:**
  `exterior_simplyConnected` (`SimplyConnectedSpace ℰ`), `regular_orbit_gram` (`det G < 0` and
  positive-definite `2 × 2` axial Gram block on regular interior orbits), and
  `axis_corners_finite` (finitely many torus fixed points `Φ₁ = Φ₂ = 0` on `Σ`, allowing
  arbitrary finite rod structures while excluding `C^∞` infinite corner accumulation) are
  stated explicitly as fields of `SmoothVacuumBlackHoleExterior`.
* **Geometrically faithful `WeylReductionData`:** Rather than storing an uncoupled
  torus-gluing structure inside `SmoothVacuumBlackHoleExterior`, `WeylReductionData S w e`
  ties `S` directly to `(w, e)` via an `ℝ_t × U(1)²`-invariant orbit map
  `orbitMap : S.M → Plane` on `S.exterior` (continuous on `ℰ`, smooth on `{y > 0}`,
  surjective onto `{y > 0}`) pulling back `w.g` to `S.killingGram` up to `timeScale > 0`
  and a unimodular angular lattice basis change `basis ∈ GL(2, ℤ)`, matching
  `e.generator` to `T + Ω₁ Φ₁ + Ω₂ Φ₂`, and equipping `S.H` with a `U(1)²`-equivariant
  homeomorphism onto `TorusGluedSpace (e.left.rod e.h) (e.right.rod e.h)`.

## Module Layout

* `Statement/Lens.lean` — `S³`, `S¹ × S²`, `LensSpace p q`, `TorusGluedSpace v_L v_R`,
  `torusGluedAct`, `PrimitiveLatticeVec`, and `latticeDet`.
* `Statement/Spacetime.lean` — `SmoothVacuumBlackHoleExterior`, `SmoothAsymptoticDecay`,
  `HorizonCylinder`, `endRegionOf`, `exteriorOf`, and `futureHorizonOf`.
* `Statement.lean` — `killingBasisMatrix`, `WeylReductionData`, `WeylReduction`,
  `Target.vacuumBlackLensNonexistence`, `Claim.weylLensExclusion`, and
  `Claim.nonvacuousWitnesses`.
* `LensTopology.lean` — Fundamental-group separation of `S³`, `S¹ × S²`, and `L(p, q)`,
  explicit homeomorphisms `TorusGluedSpace v_L v_R ≃ₜ S³` (`|det| = 1`) and
  `TorusGluedSpace v_L v_R ≃ₜ S¹ × S²` (`det = 0`), `U(1)²`-equivariant
  `torusGlued01_10_equiv_S3`, `simplyConnectedSpace_S3`, and `weylLensExclusion_proof`.
* `WitnessBase.lean` — Core geometry of the equal-spin Myers–Perry family on
  `mpOpen = {x ∈ ℝ⁵ | 0 < r(x)}`: intrinsic Ricci flatness, Killing fields, untwisted
  `O_∞(r⁻²)` asymptotically flat end diffeomorphism `mpEndChart` / `mpEndChartInv`,
  exact causal domains (`ℰ = {r > 1}`, `ℋ⁺ = {r = 1}`), and exact Killing Gram entries.
* `Witnesses.lean` — Full verification of `mpWitness a ha : SmoothVacuumBlackHoleExterior`
  for `a = 0` and `a = 1`, including global hyperbolicity (`mpExterior_stronglyCausal`,
  `mpExterior_compactDiamonds`), `SimplyConnectedSpace ℰ`, embedded `SpacelikeMarking` on
  `Σ ∩ ℰ`, and intrinsic `KillingHorizon` on `ℝ × S³`.
* `WitnessReductions.lean` — Explicit `WeylReductionData` proofs
  `mpWitness_weylReduction_zero` (against `WeylBlackLens.Tangherlini`) and
  `mpWitness_weylReduction_one` (against `WeylBlackLens.ExtremeMP`), discharging
  `nonvacuousWitnesses_proof`.
* `Solution.lean` — Public entry point re-exporting `weylLensExclusion` and
  `nonvacuousWitnesses`.
* `OrbitSpace/` (`Circularity.lean`, `TimelikeSpan.lean`, `TorusQuotient.lean`) — 5D vacuum
  circularity, `U(1)²` orbit-space quotient, and exceptional-stabilizer exclusion.
* `Bridges/` (`CausalCensorship.lean`, `FrobeniusCircularity.lean`, `HadamardCovering.lean`,
  `HorizonEquivariant.lean`, `PoincareHarmonic.lean`) — Local Frobenius circularity, global
  harmonic conjugate, Hadamard covering diffeomorphism, and `U(1)²`-equivariant horizon
  gluing bridge.
* `WeylMap/` (`HarmonicArea.lean`, `OpenRods.lean`, `GlobalBijection.lean`,
  `ExteriorBridge.lean`) — Doubled-area harmonicity, open-rod `RodFactorization`, Weyl
  orientation dichotomy, and modular `VacuumExterior` bridge.
* `Asymptotics/` (`Decay.lean`, `RotationPlanes.lean`, `MixedDecay.lean`,
  `WeylAsymptotics.lean`, `AsymptoticClosure.lean`, `Witnesses.lean`) — Differentiated 5D
  asymptotic flatness (`O_∞(r^{-α})`, `α > 0`) to `Weyl.Asymptotic`, `TimeSlices.far`, and
  outer standard rod vectors.
* `DegenerateHorizon.lean`, `DegenerateHorizonLimit.lean`, `WeylConjugate.lean`,
  `PolarBounds.lean`, `CollarInversion.lean`, `CornerSlope.lean`,
  `ExtremalMPCalibration.lean` — Near-horizon `κ = 0` Gaussian-null collar analysis
  (including the exact Schur-complement orbit cross-term `orbitEta`), radially blown-up
  conjugate coordinates, `Weyl.PolarBounds` + `puncture` closure, geodesic axis-axis corner
  slope limits, and extremal Myers–Perry calibration.
* `Reduction/` (`Interfaces.lean`, `Assembly.lean`) — Four modular, non-circular seam
  contracts (`OrbitManifoldData`, `GlobalWeylMapData`, `InfinityAndCornersData`,
  `DegenerateHorizonData`) and unconditional assembly theorems (`weylReduction_of_seams`,
  `vacuumBlackLensNonexistence_of_seams`) closing `Target.vacuumBlackLensNonexistence` from
  the four seams.

## Connection to Manifold-to-Weyl Reduction (`B1`/`B2`)

`Reduction/Interfaces.lean` and `Reduction/Assembly.lean` decompose the Stage 2
manifold-to-Weyl reduction into four disjoint seams (`OrbitManifoldData`,
`GlobalWeylMapData`, `InfinityAndCornersData`, `DegenerateHorizonData`) whose unconditional
composition with `WeylMap.exterior_bridge` and `weylLensExclusion_proof` discharges
`Target.vacuumBlackLensNonexistence`.

## References

* S. Hollands and S. Yazadjiev, *Uniqueness theorem for 5-dimensional black holes with two
  axial Killing fields*, Commun. Math. Phys. 283 (2008), 749–768 (`arXiv:0707.2775`).
* P. T. Chruściel, *On higher dimensional black holes with abelian isometry group*,
  J. Math. Phys. 50 (2009), 052501 (`arXiv:0812.3424`).
* J. Lucietti and F. Tomlinson, *Moduli space of stationary vacuum black holes from
  integrability*, Adv. Theor. Math. Phys. 26 (2022) (`arXiv:2008.12761`).
* J. Lucietti and F. Tomlinson, *On the nonexistence of a vacuum black lens*,
  JHEP 02 (2021) 005 (`arXiv:2012.00381`).
* Merged chart-level Weyl exclusion: `TruthMines.Results.WeylBlackLens.Claim.vacuumLens`.
* Merged 5D Myers–Perry Kerr–Schild reference exterior:
  `TruthMines.Results.MyersPerryRigidity.ReferenceWitness`.
