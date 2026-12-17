Status: open

# Yang–Mills 4D Existence and Mass Gap (`yang-mills-4d-mass-gap`)

- **Draft PR**: #504 (`yang-mills-4d-mass-gap`, `30` Lean modules, `0 sorry`, `0 warnings`, standard axioms `[propext, Classical.choice, Quot.sound]` only)
- **Latest Commit**: `45b6c5e02d` (Phase 24)

## Phase 24 Completed (`45b6c5e02d`)
- Created `TruthMines/YangMills4DMassGap/HypercubicSymmetryAndRungCoercivity.lean` and extended `GeneralObservableCoercivity.lean`, `Main.lean`, and `README.md`:
  1. **Full 4D Hypercubic `S₄ = Equiv.Perm (Fin 4)` Axis-Permutation Symmetry**: `permuteDim`, `permuteSiteEquiv`, `permuteLinkEquiv`, `permutePlaquetteEquiv`, `pullPermute`, `measurePreserving_pullPermute`, `wilsonAction_pullPermute`, `partitionFunction_permuteDim`, `wilsonExpectation_pullPermute`, `wilsonCovariance_pullPermute`, `wilsonVariance_pullPermute`, `gaugeTransform_pullPermute`.
  2. **Spatial-Direction OS Reflection Positivity & 4D-to-3D Susceptibility Bridge**: `axisShiftSite`, `axisShiftConfig`, `IsAxisZeroSliceObservable`, `axisConnectedCorrelator`, `axisConnectedCorrelator_nonneg_and_unit_logConvex` (transports site-plane and mid-plane link RP along `Equiv.swap 0 μ` to every spatial axis `μ ∈ Fin 4`), `axisHyperplanePlaquetteSum`, `hypercubic_axisConnectedCorrelator_eq_temporal` (exact 4D axis-isotropy on symmetric tori), and `hypercubic_4dSusceptibility_eq_sum_temporal_and_bounds` (`χ_4D = ∑_{r < 2M} C^{(0)}(r)`, `C^{(0)}(0) ≤ χ_4D ≤ (2M) C^{(0)}(0)`, and `χ_4D ≤ C^{(0)}(0) / (1 - q)` under exponential decay).
  3. **Universal `C²`-Free Multi-Link Casimir-Kernel Coercivity & Extensive IR Rung-`j` (`T_j h`) Bounds**: `wilsonExpectation_indep_mul_dsCasimirKernel_eq_zero`, `wilsonExpectation_dsCasimirKernel_eq_zero`, `linkGibbsUpdate_fluct_ge_dsCasimirKernel_cov_sq_div`, `dsCasimirKernel_update_eq_of_sharedIncidentPlaquettes_empty`, `pastLinkGibbsFluctSum_ge_sum_dsCasimirKernel_cov_sq_div`, `blockFoldedTransfer_rungFluct_ge_sum_dsCasimirKernel_cov_sq_div`, `foldedTransfer_configTranslate_spatial`, `blockFoldedTransfer_configTranslate_spatial`, and `blockFoldedTransfer_rungFluct_extensive_inv_beta_sq_of_spatialInvariant` (`((L 1 * L 2 * L 3)/9) * Cov_β(T_j h, dsCasimirKernel β e_j)² / (288 (N² - 1) β²) ≤ Δ_j` for every spatially translation-invariant continuous `h` and rung `j < M`).
- Verified cleanly with full `lake build`, `verify_lean.py --compiled --require-compiled`, and `check_submission.py --diff upstream/main` (`0` errors, `0` warnings).

## Next Concrete Steps (Phase 25)
1. **Explicit Lower Bounds on `Cov_β(T_j h, dsCasimirKernel β e_j)` & Weak-Coupling IR Rung Coercivity**: relate `Cov_β(T_j h, dsCasimirKernel β e_j)` to `C_O(j)` / `C_O(2j)` or to the 4D hypercubic susceptibility `χ_4D` (e.g., via `axisConnectedCorrelator` + Dyson–Schwinger / Ward identities on shifted slices) to convert the extensive `C²`-free rung-`j` lower bound into explicit positive-time / IR variance-ratio contraction bounds across macroscopic rungs `j`.
2. **4D Hypercubic Action-Susceptibility / Specific-Heat Bridge**: connect `wilsonVariance N L β (wilsonAction β)` (`β² ∂⟨S⟩/∂β`) to `χ_4D` and the 4D-isotropic spatial-temporal correlators `axisConnectedCorrelator`, leveraging `hypercubic_4dSusceptibility_eq_sum_temporal_and_bounds` to bound `χ_{A_1^{++}}` or extract weak-coupling `O(1)` specific-heat / susceptibility upper bounds.
