Status: open

## Phase 23 Completed (Commit `f4bb39a768`, Draft PR #504)

Added `TruthMines/YangMills4DMassGap/GeneralObservableCoercivity.lean` (2262 lines, 0 sorry, standard axioms `[propext, Classical.choice, Quot.sound]` only), extending sharp `e^{-12β}`-free, `N`-uniform, 4D-volume-uniform `Ω(β⁻²)` conditional-Gibbs coercivity from linear plaquette sums to arbitrary `C²` observables, nonlinear degree-`n` plaquette monomials, and arbitrary-size planar rectangular Wilson loops `W_{R × T}` with `Ω((R + T - 1) / β²)` perimeter scaling:

1. **Universal `𝔰𝔲(N)` Dyson–Schwinger Casimir Kernel & General `C²` Coercivity**:
   - `wilsonExpectation_sq_dsCasimirKernel_le`: `⟨(dsCasimirKernel β e₀)²⟩_{N, L, β} ≤ 288 (N² - 1) β²` (`N ≥ 2`, `β > 0`, `∀ μ, 2 ≤ L μ`).
   - `dysonSchwinger_general_C2_secondVar` & `linkGibbsUpdate_fluct_general_C2_ge_inv_beta_sq`: exact non-perturbative second-order Dyson–Schwinger identity for any `C²` observable `F` along `e₀`, giving `⟨∑_α F2 α 0⟩_β² / (288 (N² - 1) β²) ≤ ⟨(F - linkGibbsUpdate e₀ β F)²⟩_β`.
2. **Plaquette-Disjoint Casimir-Eigenfunction Preservation & Linear Multi-Link Scaling**:
   - `hasSingleLinkCasimirEigen_linkGibbsUpdate` & `pastLinkGibbsFluctSum_ge_length_mul_of_casimirEigen`: `linkGibbsUpdate e₁ β` preserves `C²` Casimir eigenfunctions along `e₀` when `sharedIncidentPlaquettes e₁ e₀ = ∅`, giving `(es.length : ℝ) * (c² ⟨F⟩_β² / (288 (N² - 1) β²)) ≤ pastLinkGibbsFluctSum N L es β F`.
3. **Nonlinear / Degree-`n` Plaquette Monomials**:
   - `nonlinear_plaquette_mul_indep_inv_beta_sq` & `separatedPlaquetteProduct_inv_beta_sq`: proves `n * ((N² - 1) / (288 N² β²)) * ⟨M⟩_β² ≤ pastLinkGibbsFluctSum N L (List.ofFn links) β M` for separated `n`-plaquette products `M = ∏_i P_{ps i}`.
4. **Arbitrary-Size Planar Rectangular Wilson Loops `W_{R × T}` & Perimeter-Scaled Correlator Drops**:
   - `planarRectWilsonLoopRe_gaugeTransform`, `planarRectWilsonLoopRe_perimeter_pastLinkGibbsFluctSum_ge_inv_beta_sq`, and `spatialPlanarRectWilsonLoopRe_positiveTime_correlator_drop_ge_inv_beta_sq`: exact local `SU(N)` gauge invariance, `R + T - 1` pairwise plaquette-disjoint boundary links (`planarRectPerimeterDisjointLinks`), perimeter-scaled `pastLinkGibbsFluctSum`, and positive-time connected-correlator drop `((R + (T - 1) : ℕ) : ℝ) * (((N² - 1) / (576 N² β²)) * ⟨W_{R × T}⟩_β²) ≤ C_W(0) - C_W(τ)` (`1 ≤ τ ≤ 2M - 1`, `μ ≠ 0, ν ≠ 0, μ ≠ ν`, `1 ≤ R < L μ`, `1 ≤ T < L ν`).

All verification gates passed (`lake build`, `verify_lean.py --compiled --require-compiled`, `check_submission.py --diff upstream/main`, 0 errors, 0 warnings). PR #504 body updated, commit pushed, and progress comment posted.

## Next Concrete Steps (Phase 24)
1. **4D Hypercubic Axis-Permutation Symmetry & Spatial-Direction OS Reflection Positivity**: Establish spatial-direction connected-correlator positivity (`0 ≤ Cov_β(P_oct(0, 0), P_oct(0, y))` along axis lines) and relate 3D spatial susceptibility `χ_{A_1^{++}} = ∑_y Cov_β(P_oct(0, 0), P_oct(0, y))` to temporal correlator sums via 4D hypercubic symmetry.
2. **IR Time-Evolved Coercivity (`T_j h`)**: Apply the general `C²` Casimir-kernel framework (`linkGibbsUpdate_fluct_general_C2_ge_inv_beta_sq`) to time-evolved boundary observables `T_j h` (where `j ≥ 1`) to control the rung-`j` fluctuation loss `Δ_j = ⟨(T_j h - T_{j+1} h)²⟩_β` without `e^{-12β}` decay.
3. **Positive-Time Single-Step Effective-Mass Ceiling (`hsingle_step`)**: Investigate whether `e^{-12β}`-free lower bounds on `C_O(m + 1) / C_O(m)` can be sharpened beyond the unconditional mid-plane RP base.
