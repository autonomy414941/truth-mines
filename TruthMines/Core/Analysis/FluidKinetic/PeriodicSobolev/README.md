# Periodic Sobolev Spaces and Leray–Helmholtz Projection

Shared Foundation infrastructure (namespace `TruthMines.Core.Analysis.FluidKinetic`) for Track 10
(`fluid-kinetic-pde`, item 1) of [Core/README.md](../../../README.md), built directly on
Mathlib's `AddCircleMulti` (`UnitAddTorus`, `mFourierCoeff`), `Lp`, `lp`, `CompactOperator`, and
`SmoothSeries`, together with `TruthMines.Core.Geometry.EuclideanPeriodization` (`Space`, `torusProj`, and
scoped `UnitAddCircle` Haar/probability measure instances), `TruthMines.Core.Geometry.TorusSpectralDual`
(`freqVec`), `TruthMines.Core.AlgebraicGeometry.Hodge.ComplexTori.FourierAnalysis`
(`TorusFourierCharacters.coefficient_derivative_of_translate`,
`TorusFourierCoefficients.fourierCoeff_series`), and
`TruthMines.Core.AlgebraicGeometry.Hodge.ComplexTori.FourierSynthesis`
(`ExponentialSeries.map_fderiv_series`).

## Modules

| Module | Summary |
| --- | --- |
| [Weights.lean](Weights.lean) | Unit-torus frequencies `torusFreq k = freqVec (-1) k = 2π • k`, Bessel weights `sobolevWeight s k = (1 + ‖2π k‖²)^(s/2)`, subadditivity (`sobolevWeight_le_subadd`), cutoff tail decay (`sobolevWeight_tail_le`, `tendsto_freqTailBound_zero`), and lattice summability for `d < 2s` |
| [Space.lean](Space.lean) | Periodic Sobolev Hilbert spaces `PeriodicSobolev d s` for all `s : ℝ`, isometric equivalence with `ℓ²(ℤ^d, ℂ)`, exact `L²(𝕋^d)` bridge (`toL2Equiv`, `toL2CLM`, `mem_range_toL2CLM_iff`), bounded Fourier multipliers (`multiplierCLM`), continuous inclusions `inclusionCLM`, trigonometric polynomial density (`hasSum_mode_series`, `span_mode_closure_eq_top`), and `IsRealValued` |
| [CompactEmbedding.lean](CompactEmbedding.lean) | Rellich–Kondrachov compact embedding `H^s(𝕋^d) ↪ H^t(𝕋^d)` for all `t < s` (and `H^s(𝕋^d) ↪ L²(𝕋^d)` for `0 < s`), relative compactness, total boundedness, and sequential compactness |
| [Differential.lean](Differential.lean) | Spectral partial derivatives `partialDerivCLM`, negative Laplacian `negLaplacianCLM`, Bessel isometry `besselPotentialEquiv`, sharp periodic Poincaré inequality (`poincare_sq_le` and attainment `poincare_sq_attained`), mean-zero isomorphism `negLaplacianMeanZeroEquiv : Ḣ^{s+2} ≃L[ℂ] Ḣ^s`, and classical derivative bridge `mFourierCoeff_partialDeriv_of_hasDerivAt` (derived from `TorusFourierCharacters.coefficient_derivative_of_translate`) |
| [EmbeddingAlgebra.lean](EmbeddingAlgebra.lean) | Continuous embedding `H^s(𝕋^d) ↪ C^k(𝕋^d)` for `d + 2k < 2s` with explicit `C^j` derivative bounds, compatibility with `partialDerivCLM`, and Fourier-coefficient recovery `mFourierCoeff_toContinuousMapCLM` (derived from `TorusFourierCoefficients.fourierCoeff_series`); Fourier-convolution multiplication `mulCLM`, Wiener-algebra tame estimate (`ℓ¹` Fourier norm bound), Sobolev Banach-algebra bound for `d < 2s`, and ring laws |
| [LerayHelmholtz.lean](LerayHelmholtz.lean) | Mean-preserving Leray–Helmholtz orthogonal projection `ℙ` on `H^s(𝕋^d)^d` and `L²(𝕋^d)^d` for all `d : ℕ` and `s : ℝ`: idempotence, self-adjointness, contraction, exact divergence-free property, Helmholtz decomposition `u = ℙ u + ∇ p`, orthogonality, uniqueness, commutation with derivatives and `-Δ`, and reality preservation |

## Literature References

1. **L. Grafakos**, *Classical Fourier Analysis*, 3rd ed., GTM 249, Springer, 2014 — Ch. 3 (*Fourier Series*): Fourier coefficients on `𝕋^d`, Parseval identity, convergence, and summability.
2. **M. E. Taylor**, *Partial Differential Equations I: Basic Theory*, 2nd ed., AMS 115, Springer, 2011 — Ch. 3 (Fourier series on `𝕋^d`) and Ch. 4 (*Sobolev Spaces*): periodic Sobolev spaces `H^s(𝕋^d)`, Sobolev embedding theorem, and Rellich compactness theorem.
3. **M. E. Taylor**, *Partial Differential Equations III: Nonlinear Equations*, 2nd ed., AMS 117, Springer, 2011 — Ch. 13, §§1–3: Sobolev Banach-algebra property and tame product estimates in `H^s` for `s > d/2`.
4. **J. C. Robinson, J. L. Rodrigo, and W. Sadowski**, *The Three-Dimensional Navier–Stokes Equations: Classical Theory*, Cambridge Studies in Advanced Mathematics 157, Cambridge University Press, 2016 — Ch. 1 (*Function spaces*: periodic Sobolev spaces `H^s(𝕋^d)`, Poincaré inequality) and Ch. 2 (*The Helmholtz–Weyl decomposition*: Leray projection `ℙ`).
5. **A. J. Majda and A. L. Bertozzi**, *Vorticity and Incompressible Flow*, Cambridge Texts in Applied Mathematics 27, Cambridge University Press, 2002 — Ch. 1, §1.8 (*Leray's Formulation of Incompressible Flows and Hodge's Decomposition of Vector Fields*).

### Theorem Correspondence

| Classical Result | Reference | Lean Declarations |
| --- | --- | --- |
| Periodic Sobolev spaces `H^s(𝕋^d)`, weighted `ℓ²` isometry, Parseval/`L²` bridge, trigonometric polynomial density | [1] Ch. 3; [2] Ch. 3–4; [4] Ch. 1 | `PeriodicSobolev`, `PeriodicSobolev.toWeightedEquiv`, `PeriodicSobolev.toL2Equiv`, `PeriodicSobolev.mem_range_toL2CLM_iff`, `PeriodicSobolev.hasSum_mode_series`, `PeriodicSobolev.span_mode_closure_eq_top`, `PeriodicSobolev.isRealValued_iff_toL2_ae_real` |
| Rellich–Kondrachov compact embedding `H^s(𝕋^d) ↪ H^t(𝕋^d)` (`t < s`) | [2] Ch. 4; [4] Ch. 1 | `isCompactOperator_inclusionCLM`, `isCompact_closure_image_bounded_inclusion`, `totallyBounded_image_bounded_inclusion`, `exists_convergent_subseq_of_bounded`, `isCompactOperator_toL2CLM` |
| Spectral derivatives, Bessel isometry `(1 - Δ)`, sharp Poincaré inequality, mean-zero `(-Δ)⁻¹` isomorphism, derivative symbol identity | [1] Ch. 3; [2] Ch. 4; [4] Ch. 1 | `partialDerivCLM`, `negLaplacianCLM`, `besselPotentialEquiv`, `poincare_sq_le`, `poincare_sq_attained`, `negLaplacianMeanZeroEquiv`, `mFourierCoeff_partialDeriv_of_hasDerivAt` |
| Sobolev embedding `H^s(𝕋^d) ↪ C^k(𝕋^d)` (`s > d/2 + k`) | [2] Ch. 4 | `toContinuousMapCLM`, `norm_toContinuousMapCLM_le`, `mFourierCoeff_toContinuousMapCLM`, `toLp_toContinuousMapCLM`, `contDiff_liftReal`, `norm_iteratedFDeriv_liftReal_le`, `hasDerivAt_liftReal` |
| Sobolev Banach algebra (`s > d/2`) and Wiener-algebra (`ℓ¹` Fourier) tame product bound | [3] Ch. 13, §§1–3 | `mulCLM`, `toContinuousMapCLM_mul`, `FluidKinetic.norm_mul_le`, `norm_mul_le_wiener_tame` |
| Leray–Helmholtz orthogonal projection `ℙ` and decomposition `u = ℙ u + ∇ p` | [4] Ch. 2; [5] Ch. 1, §1.8 | `lerayProjCLM`, `lerayProjCLM_idem`, `inner_lerayProjCLM_left`, `opNorm_lerayProjCLM_le`, `divCLM_lerayProjCLM`, `lerayProjCLM_eq_self_iff_divCLM_eq_zero`, `helmholtz_decomposition`, `helmholtz_orthogonality`, `norm_sq_helmholtz_decomposition`, `helmholtz_decomposition_unique`, `lerayProjCLM_partialDeriv`, `lerayProjCLM_negLaplacian`, `isRealValued_lerayProjCLM`, `mFourierCoeff_lerayProjL2CLM`, `helmholtz_orthogonality_L2` |

Note: `norm_mul_le_wiener_tame` bounds `‖f g‖_{H^s}` using the Wiener `ℓ¹` Fourier norm `∑' k, ‖f.coeff k‖` (rather than the `L^∞` norm of classical Moser estimates).

## Relation to Existing Modules

- Reuses `TruthMines.Core.Geometry.TorusSpectralDual` (`freqVec` and `mFourier_torusProj_scaled`, extracted as `public` from `re_mFourier_torusProj_scaled`) and `TruthMines.Core.Geometry.EuclideanPeriodization` (`Space`, `torusProj`, and its scoped `UnitAddCircle` Haar/probability measure instances across `Space`, `Differential`, `EmbeddingAlgebra`, and `LerayHelmholtz`).
- Reuses `TruthMines.Core.AlgebraicGeometry.Hodge.ComplexTori.FourierAnalysis`: `TorusFourierCharacters.coefficient_derivative_of_translate` (exported as `public` for `mFourierCoeff_partialDeriv_of_hasDerivAt`) and `TorusFourierCoefficients.fourierCoeff_series` (for `mFourierCoeff_toContinuousMapCLM`).
- Reuses `TruthMines.Core.AlgebraicGeometry.Hodge.ComplexTori.FourierSynthesis`: `ExponentialSeries.map_fderiv_series` (for `hasDerivAt_liftReal`).
- Reuses `TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Activation.Arch.sum_pi_le` (for `summable_prod_one_dim_weight` in `Weights.lean`), Mathlib's `NNReal.rpow_add_le_mul_rpow_add_rpow` and `Finset.prod_le_prod₀` (in `Weights.lean`), `Real.summable_and_inner_le_Lp_mul_Lq_tsum_of_nonneg` / `Summable.mul_of_nonneg` / `Summable.prod` / `Summable.tsum_comm` (in `young_l1_l2` in `EmbeddingAlgebra.lean`), `lp.mapCLM` / `lp.norm_mapCLM_le` (for `multiplierCLM` in `Space.lean`), `lp.tsum_mul_le_mul_norm` (for `weight_mul_norm_coeff_holder` in `EmbeddingAlgebra.lean`, also replacing private `row_norm_products` in `CompactGroupFourierAlgebra.lean`), `norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero` (for `sum_norm_sq_leraySymbol_le` in `LerayHelmholtz.lean`), `ContinuousLinearMap.pi` / `PiLp.continuousLinearEquiv` (for `gradCLM` in `LerayHelmholtz.lean`), and `LinearIsometryEquiv.piLpCongrRight` (for `toL2VecEquiv` in `LerayHelmholtz.lean`).
- Does not overlap with `TruthMines/Core/Analysis/HyperbolicPDE/` (Euclidean `ℝ^d` / `SchwartzMap` Sobolev theory).
- Distinct from `Results.NavierStokes3DOrbitAndAPosteriori.fourierLerayProj` and `Results/NavierStokesLeiLinRadius/Statement.lean` (`lerayProject`), both of which are specialized to `d = 3` pointwise/finite-mode frequency symbols and annihilate the `k = 0` mode. Here `leraySymbol` and `lerayProjCLM` work in arbitrary dimension `d : ℕ` and order `s : ℝ` and preserve the `k = 0` mean mode so that the Helmholtz decomposition `u = ℙ u + ∇ p` holds unconditionally on all of `H^s(𝕋^d)^d` (with `L²(𝕋^d)^d` orthogonality, idempotence, self-adjointness, and contraction proved via `toL2VecEquiv`). A future consolidation PR could factor the nonzero-mode 3D projection symbols onto `leraySymbol`.
