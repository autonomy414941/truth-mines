# Periodic Littlewood–Paley Theory, Besov Spaces, and Bony Paraproducts

Standalone graduate-level periodic Littlewood–Paley and Besov space infrastructure (namespace
`TruthMines.Core.Analysis.FluidKinetic.LittlewoodPaley`), built on
[PeriodicSobolev](../PeriodicSobolev/README.md), `TruthMines.Core.Geometry.EuclideanPeriodization` (`Space`
and scoped `UnitAddCircle` Haar/probability measure instances), and Mathlib's `AddCircleMulti`,
`PoissonSummation`, `LpSeminorm`, `ContinuousMap.toLp`, and `lp` APIs.

## Modules

| Module | Summary |
| --- | --- |
| [DyadicPartition.lean](DyadicPartition.lean) | Dimension-generic (`d : ℕ`) smooth even Littlewood–Paley cutoff `lpCutoff` (`(1, 3/2)`, directly from `ContDiffBump`) and shell `lpShell`, reusing `TruthMines.Core.Geometry.RadoCovering.intVec`; indexed symbols `dyadicSymbol` (`Δ_j`, `j ≥ -1`) and `lowSymbol` (`S_j`), exact telescoping partition of unity, `H^s`-norm convergence, almost-orthogonality (`ψ_j ψ_k = 0` for `|j - k| ≥ 2`), square-sum equivalence `1/2 ≤ ∑ ψ_j² ≤ 1`, Bony spectral localization, Sobolev-weight comparability, and `L²` Bernstein inequalities (with sharp frequency scaling) |
| [KernelBernstein.lean](KernelBernstein.lean) | `d`-dimensional inverse Fourier transform rapid decay via iterated integration by parts (using Mathlib's `𝓕⁻` in 1D), `d`-dimensional Poisson summation (`poisson_sum_d`, `torusKernel_poisson_d`), periodic kernels `torusKernel R σ j` parameterized by the normalized support radius `R : ℝ`, uniform `L^r(𝕋^d)` kernel bounds (`1 ≤ r ≤ ∞`, all `R > 0`), Young's convolution inequality on `𝕋^d` (`1 ≤ p ≤ q ≤ ∞`, continuous convolution kernel, using Mathlib's `MeasureTheory.convolution`), uniform `L^p` boundedness of `Δ_j` and `S_j`, and full `L^p → L^q` and multi-index derivative Bernstein inequalities |
| [Besov.lean](Besov.lean) | Periodic Besov Banach spaces `PeriodicBesov d s p q` (`s : ℝ`, `1 ≤ p, q ≤ ∞`), canonical maps from `L^p` and `C(𝕋^d)`, monotonicity embeddings (`q`, `p`, `s`), Bernstein Besov embedding `B^{s + d(1/p - 1/r)}_{p,q} ↪ B^s_{r,q}`, exact Besov–Sobolev equivalence `B^s_{2,2}(𝕋^d) ≃L[ℂ] H^s(𝕋^d)`, critical embedding `B^{d/p}_{p,1}(𝕋^d) ↪ C(𝕋^d) ↪ L^∞(𝕋^d)`, and logarithmic Besov interpolation (Brezis–Gallouët type; distinct from the gradient-versus-vorticity Beale–Kato–Majda inequality in `NavierStokes/VorticityBKM.lean`) |
| [BonyParaproduct.lean](BonyParaproduct.lean) | Bony paraproduct `T_u v = ∑_{j ≥ 1} S_{j-1} u · Δ_j v` and remainder `R(u, v) = ∑_{j,k ≥ -1, |j-k| ≤ 1} Δ_j u · Δ_k v` with exact spectral localization, exact coefficient decomposition `u v = T_u v + T_v u + R(u, v)` on `L²(𝕋^d)`, Schur/Young continuity bounds for `T` (`L^∞ × B^s_{p,q} → B^s_{p,q}`, `B^t_{∞,∞} × B^s_{p,q} → B^{s+t}_{p,q}` for `t < 0`, with public coefficient/norm lemmas for both) and `R` (`B^{s₁}_{∞,∞} × B^{s₂}_{p,q} → B^{s₁+s₂}_{p,q}` for `s₁ + s₂ > 0`), and Kato–Ponce / Moser tame product estimates in `B^s_{p,q}` (`s > 0`) and `H^s(𝕋^d)` (`s > 0` with `L^∞`, and `s > d/2` directly on `FluidKinetic.mul`) |
| [Witnesses.lean](Witnesses.lean) | Concrete non-vacuous witnesses: dyadic axis-mode isolation, nonzero zero-mode critical embedding `B^{d/2}_{2,1} ↪ C(𝕋^d)`, strict embedding `B^{d/2}_{2,1} ⊊ B^{d/2}_{2,∞}` via a unit-norm lacunary distribution, nonzero Bony decomposition with both `T_u v ≠ 0` and `R(u, v) ≠ 0`, and nonzero `norm_mul_sobolev_tame` witness |

## Literature References

1. **H. Bahouri, J.-Y. Chemin, and R. Danchin**, *Fourier Analysis and Nonlinear Partial Differential Equations*, Grundlehren der mathematischen Wissenschaften 343, Springer, 2011 — [Ch. 2](https://link.springer.com/chapter/10.1007/978-3-642-16830-7_2) (*Littlewood–Paley Theory*): dyadic partition of unity, Bernstein inequalities (§2.1), Besov spaces and embeddings (§2.7, p. 99 after Def. 2.68 for `B^s_{2,2} ≃ H^s`), Bony decomposition and paraproduct/remainder continuity (§2.8, Thms. 2.82 & 2.85, special case with first factor in `L^∞` or `B^t_{∞,∞}`), and logarithmic interpolation (Prop. 2.104).
2. **H. Triebel**, *Theory of Function Spaces*, Monographs in Mathematics 78, Birkhäuser, 1983 — [Ch. 9](https://link.springer.com/chapter/10.1007/978-3-0346-0416-1_9) (*Periodic Function Spaces*).
3. **L. Grafakos**, *Classical Fourier Analysis*, 3rd ed., GTM 249, Springer, 2014 — Ch. 3 (Poisson summation on `𝕋^d`) and Ch. 5 (Littlewood–Paley theory).
4. **M. E. Taylor**, *Partial Differential Equations III: Nonlinear Equations*, 2nd ed., AMS 117, Springer, 2011 — Ch. 13, §§2–3 (Kato–Ponce / Moser tame product estimates in `H^s`).

### Theorem Correspondence

| Classical Result | Reference | Lean Declarations |
| --- | --- | --- |
| Smooth dyadic partition of unity, almost-orthogonality, square-sum equivalence | [1] Prop. 2.10 | `lpCutoff`, `lpShell`, `dyadicSymbol`, `lowSymbol`, `sum_dyadicSymbol_Ico`, `hasSum_dyadicSymbol`, `dyadicSymbol_mul_eq_zero`, `half_le_tsum_dyadicSymbol_sq`, `tsum_dyadicSymbol_sq_le_one`, `hasSum_freqBlockCLM`, `tendsto_lowFreqCLM` |
| `d`-dimensional Poisson summation & uniform `L^r(𝕋^d)` dyadic kernel bounds | [3] Ch. 3 | `exists_invFourierD_prod_decay`, `poisson_sum_d`, `torusKernel_poisson_d`, `exists_torusKernel_Lr_bound` |
| Young's inequality (continuous kernel) & uniform `L^p` boundedness of `Δ_j`, `S_j` | [1] §2.2; [3] Ch. 1 | `mFourierCoeff_torusConv`, `eLpNorm_torusConv_le`, `eLpNorm_blockPoly_mFourierCoeff_le`, `eLpNorm_lowPoly_mFourierCoeff_le` |
| Bernstein inequalities (`L²` and general `L^p → L^q`, multi-index `∂^α`) | [1] Lemma 2.1 | `norm_partialDeriv_freqBlock_le`, `norm_sq_freqBlock_le_sum_partialDeriv`, `norm_blockPoly_le_l2_bernstein`, `eLpNorm_blockPoly_le_bernstein`, `eLpNorm_lowPoly_le_bernstein`, `eLpNorm_iterDerivBlock_le`, `eLpNorm_blockPoly_le_sum_iterDeriv` |
| Periodic Besov Banach spaces `B^s_{p,q}(𝕋^d)` & monotonicity/Bernstein embeddings | [1] §2.7; [2] Ch. 9 | `PeriodicBesov`, `lp_norm_le_of_exponent_ge`, `ofLpCLM`, `ofContinuousMapToBesovCLM`, `embeddingQCLM`, `embeddingPCLM`, `embeddingSLeCLM`, `embeddingSCLM`, `embeddingBernsteinCLM` |
| Besov–Sobolev identification `B^s_{2,2}(𝕋^d) ≃ H^s(𝕋^d)` | [1] Ch. 2, p. 99 (after Def. 2.68); [2] Ch. 9 | `besovSobolevEquiv`, `besovSobolevEquiv_norm_le`, `norm_besovSobolevEquiv_symm_le`, `isRealValued_besovSobolevEquiv_iff` |
| Critical embedding `B^{d/p}_{p,1} ↪ C(𝕋^d) ↪ L^∞` & logarithmic interpolation | [1] Prop. 2.39, Prop. 2.104 | `toContinuousMapOfBesovCLM`, `toLinftyOfBesovCLM`, `toContinuousMapOfBesov21CLM`, `norm_toContinuousMap_log_interp`, `norm_toContinuousMap_log_interp_two`, `norm_toContinuousMapCLM_log_interp` |
| Bony decomposition & paraproduct / remainder continuity | [1] §2.8, Thms. 2.82 & 2.85 (special case: first factor in `L^∞` or `B^t_{∞,∞}`) | `paraproductTerm`, `remainderTerm`, `bonyParaproductCoeff`, `bonyRemainderCoeff`, `blockPoly_paraproductTerm_eq_zero`, `blockPoly_remainderTerm_eq_zero`, `mFourierCoeff_mul_eq_bony`, `bonyParaproductLinfCLM`, `bonyParaproductNegCLM`, `coeff_bonyParaproductNegCLM`, `norm_bonyParaproductNegCLM_le`, `bonyRemainderCLM` |
| Kato–Ponce / Moser tame product estimates (`B^s_{p,q}` and `H^s`) | [1] Cor. 2.86; [4] Ch. 13 | `norm_mul_besov_tame`, `norm_mul_sobolev_tame_of_memLinf`, `norm_mul_sobolev_tame` |
| Non-vacuity and sharpness witnesses | — | `dyadicSymbol_single_two_pow`, `modeZeroBesov_toContinuousMap_eq_one`, `norm_lacunaryBesov_and_not_mem_B_one`, `bony_decomposition_nonzero_witness`, `norm_mul_sobolev_tame_nonzero_witness` |

## Relation to Existing Modules

- Integrates directly with [PeriodicSobolev](../PeriodicSobolev/README.md): reuses `torusFreq`, `sobolevWeight`, `freqCube`, `PeriodicSobolev`, `partialDerivCLM`, `toL2Equiv`, `toContinuousMapCLM`, and `FluidKinetic.mul`, establishing `besovSobolevEquiv : B^s_{2,2}(𝕋^d) ≃L[ℂ] H^s(𝕋^d)`, `norm_toContinuousMapCLM_log_interp`, and `norm_mul_sobolev_tame`.
- Distinct from `NavierStokes/VorticityBKM.lean`, which defines a `d = 3` bump `dyadicCutoff` with radii `(1, 2)` and `dyadicShell ξ = dyadicCutoff ξ - dyadicCutoff (2 • ξ)` tailored to the 3D Biot–Savart BKM proof. This package works in arbitrary dimension `d : ℕ` with radii `(1, 3/2)` and `lpShell ξ = lpCutoff (ξ / 2) - lpCutoff ξ`, ensuring `0 ≤ lpShell ≤ 1` directly from disjoint transition zones and giving strict annulus localization for the Bony paraproduct `S_{j-1} u · Δ_j v` without coupling to `NavierStokes`.
- Reuses `TruthMines.Core.Geometry.RadoCovering.intVec` for integer lattice embeddings into `Space d`, `TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Activation.Arch.sum_pi_le` for `d`-dimensional lattice summability in `KernelBernstein.lean`, and Mathlib's `ContDiffBump`, `𝓕⁻` (`Real.fourierInv_eq'`), `MeasureTheory.convolution`, `Memℓp.mono`, `Memℓp.of_exponent_ge`, `lp.norm_mono`, and `ContinuousMap.toLp`.
