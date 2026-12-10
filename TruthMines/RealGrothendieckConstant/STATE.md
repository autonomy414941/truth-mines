# Real Grothendieck Constant (`wip/grothendieck-constant-exact-value`) — State & Handoff

## 1. Verified & Compiled Modules (17 Modules, `17,059` Lines, `0 sorry`, `0 native_decide`)
All 17 Lean modules compile with `-DwarningAsError=true` (`LEAN_PATH="/tmp/groth_build:/opt/lean-cache/truth-mines-core/lib/lean:/opt/lean-cache/mathlib-workspace/.lake/build/lib/lean:<packages>"`), depend only on `[propext, Classical.choice, Quot.sound]`, and have up-to-date `.olean` artifacts in `/tmp/groth_build/TruthMines/RealGrothendieckConstant/`:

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
15. `DoublyPeriodicKernel.lean` (`778` lines)
16. `PeriodicKernelTailCertificate.lean` (`1,787` lines — parameterized `trigNat12K`, `evalAbsErrNat`, `evalPengPolyK`, left-constant `Nat.add` forms, and `all_three_tail_certificates_true : checkInner165 = true ∧ checkOuter512 = true ∧ checkPanels192 = true` via `decide +kernel` with `certifiedC4Cap = 18313152`)
17. `PeriodicKernelTailBounds.lean` (`1,500` lines — Sections 1–2 complete and verified: `cMulNat_sound`, `trigNat12_sound`, `evalUbNat_sound`, `runInner165_spec` via opaque-guard `pop_guards_12` at `3.68 GB` RSS, and `integral_degListProd_sq_le` for all 16 inner wave derivative monomials)

## 2. Exact Certified Budget (`realGrothendieckConstant < 1779688 / 1000000`)
- Single-channel `pengPreprocessorPoly` (`R = 1`) on `doublyPeriodicShift` through odd degree `N = 2,943` (`1,472 = 23 × 64` odd slots):
  - Exact head denominator: `0.8826316768` vs. target threshold `Γ₀ > π / (2 · 1.779688) = 0.8826245537...` (`+7.123 × 10^{-6}` margin).
  - Certified fourth-order circle tail (`certifiedC4Cap = 18313152`): `tail ≤ 36 / 10,000,000 = 3.600 × 10^{-6}` at `N = 2,943`, leaving `+3.523 × 10^{-6}` slack for `headErr`.
  - Rank-96 profile factorization + `K_D = 20..24` polynomial basis projection achieves total `ℓ¹` head error `< 4 × 10^{-7}` (`~9×` inside budget).

## 3. Exact Remaining Steps to Promote to `review/grothendieck-constant-exact-value`
1. **Finish Sections 3–5 of `PeriodicKernelTailBounds.lean`** (using the same opaque-argument `pop_guards` pattern and left-constant `Nat.add`):
   - Section 3: `outerSmoothedJet`, `checkOneRadiusAtBox_sound`, `runOuter512_spec` -> `integral_outerSmoothedJet_sq_le` (`rn ∈ {164, 174}` across all `s ∈ ℝ`).
   - Section 4: `auxPartTerms`, `HasPrimaryDerivChain` / `HasAuxDerivChain`, `computeInnerFdb4Nat` -> `innerFdb4CapS` (`164`, `174`).
   - Section 5: `evalPengPoly41_sound`, `g1dOuterNat_sound`, `fdb4Nat_sound`, `runPanels192_spec` -> `tail_pengPreprocessorPoly_2943` (`≤ 36 / 10000000`) and `tail_pengPreprocessorPoly_2687` (`≤ 49 / 10000000`) via `odd_tail_le_of_near_one_radial_fourth_deriv_bound`.
2. **`PolynomialHeadPropagation.lean`**:
   - Exact truncation (`j + |β| ≤ N = 2,943`), row-wise `ℓ¹` error propagation via `polyL1Norm (P^j) ≤ 1`, Bessel `ε_j` bound on `condHermiteProfile`, 4-fold tensor `(1 + η)^4 - 1` bound, rank-96 + `K_D`-basis transfer, and block-`8×8` `hadamard8` (`B = 2^64`) + packed `Nat` convolution soundness.
3. **Content-Named Pure-Kernel Head Certificate Modules (8-Core Parallel) + `CubicHyperplaneMixtureUpperBound.lean`**:
   - `PeriodicProfileBasisCertificate.lean` + 8 content-named harmonic-band pair-contraction modules (`FundamentalHarmonicPairCertificate.lean` through `HighFrequencyHarmonicPairCertificate.lean`) -> `CubicHyperplaneMixtureUpperBound.lean` (`realGrothendieckConstant < 1779688 / 1000000`).
4. **Cleanup, Root Wiring & 4 Promotion Gates**:
   - `git rm -f TruthMines/RealGrothendieckConstant/STATE.md`
   - Add `Questions.lean` (`@[open_question, search_keys ...]`) and `TruthMines/RealGrothendieckConstant/README.md`; wire into `TruthMines.lean` and `TruthMines/README.md`.
   - Verify `-DwarningAsError=true`, `tools/verify_lean.py --compiled`, `#frontier`, and `python3 -E -B tools/check_submission.py --diff main --run-verifiers` (`0 error(s), 0 warning(s)`), then promote to `review/grothendieck-constant-exact-value` and clean up worktree and `/tmp/groth_*`.
