# Maximal Globally Hyperbolic Development (MGHD)

This directory formalizes the classical **Choquet-Bruhat--Geroch Maximal Globally
Hyperbolic Development Theorem** (1969) in Lean 4 on top of
`TruthMines.Core.Geometry.Lorentzian` and `TruthMines.Core.Analysis.HyperbolicPDE`.

> **Unconditional 4D statement:** See `choquet_bruhat_geroch_mghd` (existence and
> uniqueness) and `choquet_bruhat_geroch_mghd_extends` (universal extension property,
> Sbierski Theorem 2.8) in `TruthMines.Results.VacuumTrappedSurfaces.MaximalVacuumDevelopment`,
> which discharge the `HarmonicVacuumWaveSystem` and `CommonSubdev` hypotheses of
> `mghd_unique` directly from the existing 4D vacuum PDE infrastructure (placed
> outside `TruthMines/Core/` because those PDE modules live in
> `TruthMines/Results/BlackHoleUniqueness/` and `TruthMines/Results/VacuumTrappedSurfaces/`).

## Headline Results

### Unconditional 4D instantiation (`TruthMines.Results.VacuumTrappedSurfaces.MaximalVacuumDevelopment`)

Connecting `MGHD` directly to the ten-component harmonic-gauge vacuum reduction
in `TruthMines.Results.BlackHoleUniqueness.TenComponentHarmonicWave`, local uniqueness in
`TruthMines.Results.VacuumTrappedSurfaces.CommonCauchyDevelopment`, and whole-slice vacuum
existence in `TruthMines.Results.VacuumTrappedSurfaces.WholeInitialCauchyDevelopment` gives:

- `choquet_bruhat_geroch_mghd`
- `choquet_bruhat_geroch_mghd_exists`
- `choquet_bruhat_geroch_mghd_unique`
- `choquet_bruhat_geroch_mghd_extends`
- `harmonicVacuumWaveSystem4 : HarmonicVacuumWaveSystem 10`
- `commonSubdev_of_ghDevelopments`
- `exists_ghDevelopment_of_vacuumInitialData`

for any smooth, connected, Hausdorff, second-countable, nonempty 3-manifold `S`
carrying smooth constrained vacuum initial data `a : VacuumInitialData Vec3 S`.

### General MGHD theory (`TruthMines.Core.Geometry.Lorentzian.MGHD.MGHD`)

- `mghd_exists`: Given any globally hyperbolic vacuum Einstein development
  `D₀ : GHDevelopment a E` of smooth vacuum initial data `a : VacuumInitialData X S`
  (with `finrank ℝ E = finrank ℝ X + 1`), there exists a maximal globally hyperbolic
  vacuum development `D_max` admitting a Cauchy-fixing time-oriented isometric
  embedding of `D₀` (via Zorn's lemma over embeddings and `ChainLimit`).
- `mghd_unique`: Given a `HarmonicVacuumWaveSystem m` for the 4D vacuum Einstein
  equations, any two maximal globally hyperbolic developments `D₁`, `D₂` of the
  same initial data that admit a common globally hyperbolic subdevelopment
  `CommonSubdev D₁ D₂` are related by a **unique** Cauchy-fixing time-oriented
  global isometry `ι : D₁.M → D₂.M` (via `MaximalCommon`, `GluedHausdorff`,
  `GluedManifold`, and `IsometryRigidity`).
- `IsCauchyFixingIsometry.symm`: Symmetry of Cauchy-fixing time-oriented global
  isometries.

## Module Structure

All modules under `TruthMines/Core/Geometry/Lorentzian/MGHD/` stay strictly within
`Mathlib.*` and `TruthMines.Core.*` (no upward imports):

- `Development.lean`: `GHDevelopment`, `IsCauchyFixingEmbedding`,
  `IsCauchyFixingIsometry`, `IsMaximalDevelopment`, and small-carrier transport.
- `IsometryRigidity.lean`: Uniqueness of Cauchy-fixing time-oriented local isometries
  on connected Lorentzian manifolds.
- `CausalConvexity.lean`, `CausalCompactness.lean`, `CauchyCover.lean`: Global
  hyperbolicity, time-reversal (`reverseTime`), compactness of `J⁻(p) ∩ J⁺(A)`,
  and Cauchy covers (`CausalCompactness.lean` also houses `localIsometry_maps_futureCausal`).
- `MaximalCommon.lean`: `CommonSubdev` and construction of the maximal common
  globally hyperbolic subdevelopment (`exists_maximal_common_subdev`) as the union
  of all common subdevelopments.
- `ChainLimit.lean`: Direct-limit manifold construction proving Zorn's lemma for
  existence of a maximal globally hyperbolic development.
- `GluedManifold.lean`: Quotient manifold structure on `GluedSpace C`, smooth
  Lorentzian metric, vacuum equation, time orientation, and global hyperbolicity
  conditional on `T2Space (GluedSpace C)`.
- `LinearWaveExistence.lean`, `HyperboloidUniqueness.lean`,
  `HyperboloidCorollaries.lean`: Dummy-shift reduction and jet-convergence
  helpers (for `HarmonicMatching.lean`), and wave uniqueness up to spacelike
  hyperboloid caps.
- `ParallelFrame.lean`, `NormalConeMatch.lean`: Normal exponential charts and
  matching Gaussian normal coordinates along the punctured past null cone of a
  minimal frontier pair.
- `HarmonicMatching.lean`, `HarmonicPullback.lean`, `BoundaryExtension.lean`:
  Perturbed harmonic coordinate wave solvers, pullback of the harmonic vacuum
  Einstein wave equation, `HarmonicVacuumWaveSystem`, and `exact_hyperboloid_spacelike`.
- `GluedExtension.lean`: Extending a common subdevelopment across a spacelike
  hyperboloid cap.
- `GluedHausdorff.lean`: `GluedSpace.t2Space_of_maximal` proving Hausdorffness of
  the maximal gluing.
- `MGHD.lean`: Exports `IsCauchyFixingIsometry.symm`, `mghd_exists`, and `mghd_unique`.

## References

- Y. Choquet-Bruhat and R. Geroch, *Global aspects of the Cauchy problem in
  general relativity*, Comm. Math. Phys. 14 (1969), 329--335.
- H. Ringström, *The Cauchy Problem in General Relativity*, EMS (2009), Ch. 16.
- J. Sbierski, *On the existence of a maximal Cauchy development for the Einstein
  equations: a dezornification*, Ann. Henri Poincaré 17 (2016), 301--329.
