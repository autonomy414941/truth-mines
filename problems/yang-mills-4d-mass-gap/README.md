Status: open

## Current State (Phase 26, commit ce83b4decb, Draft PR #504)
- 32 Lean modules in `TruthMines/YangMills4DMassGap/`, all compiled with `0 sorry`, `0 warnings`, standard axioms `[propext, Classical.choice, Quot.sound]` only, and `check_submission.py --diff upstream/main` PASS (`0` errors, `0` warnings).
- Newly completed in Phase 26 (`CorrelatorBetaDerivativeAndThermalBridge.lean`, 20 public theorems):
  1. Exact β-derivatives of Wilson covariance/variance, axis & temporal connected 2-point correlators, lattice effective mass `m_eff(β, τ)`, 4D plaquette susceptibility (3rd central cumulant), and 4D specific heat.
  2. 4D free-energy density `freeEnergyDensity4D`: `d/dβ f = avgPlaquette - 1`, global convexity on `ℝ`, strict convexity on `(0, ∞)`, and volume-uniform Casimir logarithmic bound `-β ≤ f(N, L, β) ≤ -((N² - 1)/12) ln(1 + 12 β / (N² - 1)) ≤ 0`.
  3. Unconditional 4D-action to spatial-hyperplane susceptibility bridge on symmetric even tori `L_μ = 2M` (`M ≥ 2`): `((N² - 1)/(864 N² β²)) avgPlaquette² ≤ (3/2) χ_plaq^{4D} ≤ (1/(2M)³) ∑_{r < 2M} C_{O₀}(r)` and exponential-decay mass-gap ceiling `1 - q ≤ (2/3) (C_{O₀}(0)/(2M)³) / χ_plaq^{4D}`.
- Draft PR #504 body, branch, and progress comment are synced at `ce83b4decb`.

## Next Concrete Steps
- Continue strengthening weak-coupling (`β → ∞`) 4D `SU(N)` mass-gap obstructions on Draft PR #504:
  - Combine `one_sub_decayRate_le_of_plaquetteSusceptibility4D` with `spatial_4dSusceptibility_div_vol3_ge_inv_beta_sq` and the `C_{O₀}(0)` variance bounds / `hasDerivAt_effectiveMass_of_pos` to derive volume-uniform weak-coupling susceptibility/effective-mass comparison inequalities and finite-volume thermodynamic limit compactness of `freeEnergyDensity4D` (`f(N, L, β)` Lipschitz with constant 1 on `[0, ∞)`).
  - Advance weak-coupling IR rung-`j` (`T_j h`) variance-ratio coercivity via `wilsonCovariance_blockFoldedTransfer_zeroSlice_dsCasimirKernel` and `blockFoldedTransfer_rungFluct_extensive_inv_beta_sq_of_spatialInvariant`.
