# Real Grothendieck Constant (`wip/grothendieck-constant-exact-value`) — State & Handoff

## 1. Verified & Compiled Modules (16 Modules, `15,543` Lines, `0 sorry`, `0 native_decide`)
All 16 Lean modules compile with `-DwarningAsError=true` (`LEAN_PATH="/tmp/groth_build:/opt/lean-cache/truth-mines-core/lib/lean:/opt/lean-cache/mathlib-workspace/.lake/build/lib/lean:<packages>"`), use only standard axioms (`[propext, Classical.choice, Quot.sound]`), and keep `/tmp/groth_build/TruthMines/RealGrothendieckConstant/*.olean` warm:

1. `Definitions.lean` (`184` lines)
2. `MixtureBudgetTransfer.lean` (`282` lines)
3. `TensorFeatureTransfer.lean` (`359` lines)
4. `SheppardHyperplane.lean` (`414` lines)
5. `ArcsinSeriesAndKrivine.lean` (`390` lines)
6. `KrivineUpperBound.lean` (`241` lines)
7. `HermiteMehlerExpansion.lean` (`851` lines)
8. `HermiteMehlerCompleteness.lean` (`455` lines)
9. `MehlerKernelSeries.lean` (`867` lines)
10. `FourierTailBounds.lean` (`651` lines)
11. `ConditionalHermiteTransforms.lean` (`545` lines)
12. `CircleParsevalAndChainRule.lean` (`1,376` lines)
13. `ComplexGaussianDensityBounds.lean` (`2,650` lines)
14. `SmoothedMixedEnergyBounds.lean` (`1,829` lines)
15. `DoublyPeriodicKernel.lean` (`778` lines — `ramp8Pi`, `abs_ramp8PiDeriv_le_one`, `outerPeriodicShift`, `innerPeriodicWave`, `doublyPeriodicShift`, `pengPreprocessorPoly`, `cubicHighCompPoly`, `cubicLowCompPoly`, `polyL1Norm ≤ 1`, `eulerPolyDerivBound` bounds)
16. `PeriodicKernelTailCertificate.lean` (`1,771` lines — `exp_neg_le_expNegHiS`, `cMulBall_sound`, `trigBall12_sound`, `integral_sum_sq_le_sq_sum`, `integral_even_box_markov_gaussianReal_le`, `sinePolyDeriv_list_sound`, `fastSqrtSHi_sound`, pure-`Nat` packed ball evaluator `packCSR`/`unpackCSR`/`validCSR`/`cMulNat`/`trigNat12`, and `all_three_tail_certificates_true : checkInner165 = true ∧ checkOuter512 = true ∧ checkPanels192 = true` proved via `decide +kernel` with `certifiedC4Cap = 18313152`)

## 2. Exact Certified Budget (`realGrothendieckConstant < 1779688 / 1000000`)
- **Single-Channel `pengPreprocessorPoly` (`R = 1`) on `doublyPeriodicShift`**:
  - Target `B = 1779688 / 1000000` requires `Γ ≥ Γ₀ > π / (2 · 1.779688) = 0.8826245537...`.
  - Exact unaliased head denominator through odd degree `N = 2,943` (`1,472 = 23 × 64` odd slots): **`0.8826316768`** (`+7.123 × 10^{-6}` above `Γ₀`).
  - Certified fourth-order circle tail from `certifiedC4Cap = 18313152` (`18313152^2 * 10000000^2 ≤ 14 * 2943^7 * 36^2`):
    - At `N = 2,943`: **`tail ≤ 36 / 10,000,000 = 3.600 × 10^{-6}`**, leaving **`+3.523 × 10^{-6}`** slack for `headErr` (`0.8826316768 - 3.600 × 10^{-6} = 0.8826280768 > Γ₀`).
    - (At `N = 2,687`: `tail ≤ 49 / 10,000,000 = 4.900 × 10^{-6}`, leaving `+2.223 × 10^{-6}` slack.)
- **Rank-96 Profile + `K_D = 20..24` Polynomial Basis Head Contraction**:
  - Across `0 ≤ j ≤ 2943, 0 ≤ m ≤ 520`, `W_even` and `W_odd` have singular value `1.28 × 10^{-16}` at rank `R = 96`.
  - Projecting `D_{r_1, r_2}(w) = ∑_l L_{l, r_1} L_{l, r_2} P̃_l(w)` (`0 ≤ r_1 ≤ r_2 < 96`) onto `K_D = 20..24` basis polynomials `Q_a(w)` achieves total `ℓ¹` head error `< 4 × 10^{-7}` (nearly `10×` below the `+3.523 × 10^{-6}` budget).

## 3. Remaining Steps to Promote to `review/grothendieck-constant-exact-value`
1. **`PeriodicKernelTailBounds.lean`** (~350 lines, imports `PeriodicKernelTailCertificate`):
   - Prove `unpackCSR_cMulNat_eq` (using `validCSR b1`, `validCSR b2`, `validCSR (cMulNat b1 b2)`), `trigNat12_sound`, and `accumSineNat`/`evalUbNat` soundness.
   - Connect `checkInner165 = true` -> 16 `degListProd` `L²(γ)` bounds; `checkOuter512 = true` -> `outerSmoothedJet` `L²(γ)` bounds for `rn ∈ {164, 174}` across all `s ∈ ℝ` (via `|U_j(s)| = |U_j(s₀)|` for `s₀ ∈ [0, 4π] ⊂ [0, 1257/100]`); `auxPartTerms` (`HasPrimaryDerivChain` cancelling `(√r₀)^p` against `r₀⁻¹ ^ p`, `HasAuxDerivChain`) -> `innerFdb4CapS`; `checkPanels192 = true` -> `tail_pengPreprocessorPoly_2943` (`≤ 36 / 10000000`) and `tail_pengPreprocessorPoly_2687` (`≤ 49 / 10000000`) via `odd_tail_le_of_near_one_radial_fourth_deriv_bound` on `r ∈ (9999999 / 10000000, 1)`.
2. **`PolynomialHeadPropagation.lean`**:
   - Row-wise `ℓ¹` head error propagation (`δ_j (2 ‖Ã_j‖_2 + δ_j)`), 4-fold tensor `ℓ²` error `(1 + η)^4 - 1`, `16π`-periodic `F_m` Fourier bound `η_m`, conditional profile bound `ε_j`, rank-96 + `K_D`-basis transfer, and block-`8×8` stride-1 `hadamard8` (`B = 2^64`) + packed `Nat` polynomial convolution soundness.
3. **Content-Named Pure-Kernel Head Certificate Modules (8-Core Parallel, `Nat`-only `decide +kernel`) + `CubicHyperplaneMixtureUpperBound.lean`**:
   - `PeriodicProfileBasisCertificate.lean` + 8 content-named frequency-band pair-contraction modules (`FundamentalHarmonicPairCertificate.lean`, `SublinearHarmonicPairCertificate.lean`, `LowIntermediateHarmonicPairCertificate.lean`, `MidLowHarmonicPairCertificate.lean`, `CentralHarmonicPairCertificate.lean`, `MidHighHarmonicPairCertificate.lean`, `UpperIntermediateHarmonicPairCertificate.lean`, `HighFrequencyHarmonicPairCertificate.lean`) -> `CubicHyperplaneMixtureUpperBound.lean` (`realGrothendieckConstant < 1779688 / 1000000` via `realGrothendieckConstant_lt_of_mixtureBudgets`).
4. **Cleanup, Root Wiring & 4 Verification Gates**:
   - `git rm -f TruthMines/RealGrothendieckConstant/STATE.md`
   - Add `Questions.lean` (`@[open_question, search_keys ...]`) and `TruthMines/RealGrothendieckConstant/README.md`; wire into `TruthMines.lean` and `TruthMines/README.md`.
   - Pass `-DwarningAsError=true`, `tools/verify_lean.py --compiled`, `#frontier`, and `python3 -E -B tools/check_submission.py --diff main --run-verifiers` (`0 error(s), 0 warning(s)`), then promote to `review/grothendieck-constant-exact-value` and clean up worktree and `/tmp/groth_*`.
