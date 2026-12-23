# Periodic Sobolev Spaces and Leray–Helmholtz Projection

Shared Foundation infrastructure (namespace `TruthMines.Core.Analysis.FluidKinetic`) for Track 10 (`fluid-kinetic-pde`, item 1) of
[FOUNDATIONS.md](../../../FOUNDATIONS.md), built directly on
`TruthMines.Core.TorusSpectralDual` (`UnitAddTorus (Fin d)`, `freqVec`,
`mFourierCoeff`, `torusProj`) and Mathlib's `AddCircleMulti`, `Lp`, `lp`, `CompactOperator`,
and `SmoothSeries`.

## Modules

| Module | Summary |
| --- | --- |
| [Weights.lean](Weights.lean) | Unit-torus frequencies `torusFreq k = freqVec (-1) k = 2π • k`, Bessel weights `sobolevWeight s k = (1 + ‖2π k‖²)^(s/2)`, subadditivity, cutoff tail decay, and lattice summability for `d < 2s` |
| [Space.lean](Space.lean) | Periodic Sobolev Hilbert spaces `PeriodicSobolev d s` for all `s : ℝ`, isometric equivalence with `ℓ²(ℤ^d, ℂ)`, exact `L²(𝕋^d)` bridge (`toL2Equiv`, `toL2CLM`, `mem_range_toL2CLM_iff`), continuous inclusions `inclusionCLM`, trigonometric polynomial density, and `IsRealValued` |
| [CompactEmbedding.lean](CompactEmbedding.lean) | Rellich–Kondrachov compact embedding `H^s(𝕋^d) ↪ H^t(𝕋^d)` for all `t < s` (and `H^s(𝕋^d) ↪ L²(𝕋^d)` for `0 < s`), relative compactness, total boundedness, and sequential compactness |
| [Differential.lean](Differential.lean) | Spectral partial derivatives `partialDerivCLM`, negative Laplacian `negLaplacianCLM`, Bessel isometry `besselPotentialEquiv`, sharp periodic Poincaré inequality, mean-zero isomorphism `negLaplacianMeanZeroEquiv : Ḣ^{s+2} ≃L[ℂ] Ḣ^s`, and classical integration-by-parts identity `mFourierCoeff_partialDeriv_of_hasDerivAt` |
| [EmbeddingAlgebra.lean](EmbeddingAlgebra.lean) | Continuous embedding `H^s(𝕋^d) ↪ C^k(𝕋^d)` for `d + 2k < 2s` with explicit `C^j` derivative bounds and compatibility with `partialDerivCLM`; Fourier-convolution multiplication `mulCLM`, Wiener-algebra tame estimate (`ℓ¹` Fourier norm bound), Sobolev Banach-algebra bound for `d < 2s`, and ring laws |
| [LerayHelmholtz.lean](LerayHelmholtz.lean) | Mean-preserving Leray–Helmholtz orthogonal projection `ℙ` on `H^s(𝕋^d)^d` and `L²(𝕋^d)^d` for all `d : ℕ` and `s : ℝ`: idempotence, self-adjointness, contraction, exact divergence-free property, Helmholtz decomposition `u = ℙ u + ∇ p`, orthogonality, uniqueness, commutation with derivatives and `-Δ`, and reality preservation |

## Relation to Existing Modules

- Reuses `TruthMines.Core.TorusSpectralDual.freqVec` and `TruthMines.Core.EuclideanPeriodization` (`Space`, `torusProj`).
- Does not overlap with `TruthMines/Core/Analysis/HyperbolicPDE/` (Euclidean `ℝ^d` / `SchwartzMap` Sobolev theory).
- Distinct from `NavierStokes3DOrbitAndAPosteriori.fourierLerayProj`, which is specialized to `d = 3` and annihilates the `k = 0` mode; here `leraySymbol` works in arbitrary dimension `d : ℕ` and preserves the `k = 0` mean mode so that the Helmholtz decomposition `u = ℙ u + ∇ p` holds unconditionally on all of `H^s(𝕋^d)^d` and `L²(𝕋^d)^d`.
