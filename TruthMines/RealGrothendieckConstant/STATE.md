# STATE: Real Grothendieck Constant Upper Bound (`wip/grothendieck-constant-exact-value`)

## Target & Promotion Policy
- **Primary Target**: Pure-kernel Lean 4.35.0 proof (`0 sorry`, `0 native_decide`, standard 3 axioms `[propext, Classical.choice, Quot.sound]`, `-DwarningAsError=true`) of
  `realGrothendieckConstant < 1779688 / 1000000` (`1.779688`),
  strictly beating Bo Peng (`arXiv:2610.24417`, `< 44496791 / 25000000 = 1.77987164`) and Ali Uyar (`Zenodo 24852153`, `< 1.779706143292` in Python/Arb with no Lean proof).
- **Direct Promotion**: Upon passing all gates and deleting `STATE.md`, promote directly to `ready/grothendieck-constant-exact-value` per `/srv/truth-mines/README.md`.

## Verified & Kernel-Compiled Modules (`16` modules, warm `.olean`s in `/tmp/groth_build/`)
1. `Definitions.lean` through `DoublyPeriodicKernel.lean` (Modules 1–14)
2. `PeriodicKernelTailCertificate.lean` (`1,811` lines): refactored `runPanels192` into `panelBuildBases`, `panelInnerBp`, and `panelOuterBp`; `all_three_tail_certificates_true` proved via `decide +kernel`.
3. `PeriodicWaveSobolevBounds.lean` (`3,962` lines): Sections 1–4 (`ComplexBallS` soundness, 10-harmonic inner wave Taylor/moment bounds, `norm_complexMehlerPartial_doublyPeriodic_le`, Faà di Bruno fourth-derivative majorants `norm_radialCircleDeriv_four_peng_inner_le`) cleanly extracted and kernel-compiled (`RSS = 4.23 GB`, `0 warnings`).

## Next Immediate Steps
1. **`PeriodicKernelTailBounds.lean` (Section 5: `tail_pengPreprocessorPoly_2943 ≤ 40 / 10000000`)**:
   - Patched source staged at `/tmp/groth_work/PeriodicKernelTailBounds_v2.lean` (`2,374` lines) with background build log `/tmp/groth_work/tailbounds_v2.log` and output `/tmp/groth_work/PeriodicKernelTailBounds_v2.olean`.
   - All 6 diagnostics from `v1` resolved:
     * Replaced right-associative `x + m - 1` (`m = 3840000000` or `1073741824`) `omega` rewrites with `real_div_le_nat_ceil_div_left` (`predM + x`, stuck in `O(1)` in kernel WHNF without unrolling unary `Nat.add`).
     *Note*: If `2 * dTh - 1` with `let dTh : ℕ := 1920000000` still triggers unary `Nat.sub` during `hrun_def := rfl`, replace `let dTh` / `let step` in `panel_perturb_bounds` and `runPanels192_spec` with closed literals `1920000000`, `3840000000`, `3839999999`, `1919999999`, `15707960`.
     * Fixed `panelInnerBp_sound`, `panelOuterBp_sound` (`dsimp only [let_fun]`), `hb191` dependent `ite` rewrites, `omega` numerator rewrites (replacing `congr 2`), and `panel_step_accum` `(dTh := dTh)` unification.
   - Verify `/tmp/groth_work/tailbounds_v2.log`, move into `TruthMines/RealGrothendieckConstant/PeriodicKernelTailBounds.lean` + `/tmp/groth_build/...`, and audit `#print axioms tail_pengPreprocessorPoly_2943`.
2. **`PolynomialHeadPropagation.lean` & Frequency-Band Head Certificates**:
   - Exact finite degree support `(P^j * (-X)^s).coeff n = 0` for `n < j + s` when `P.coeff 0 = 0`, reducing `1 ≤ n ≤ 2943` to `j + |β| ≤ 2943` (`Odd (j + |β|)`).
   - Row-wise `ℓ¹` head error propagation via `polyL1Norm ≤ 1` + `ConditionalHermiteTransforms.lean` (`sum_sq_hermiteSignCoeff_sub_le`, `sum_sq_normHermite_complex_sub_le`, `integral_normHermite_mul_cexp`) + packed `Nat` base-`2^64` convolution (`bench_full28.lean`).
   - Certified budget: exact head through `N = 2943` gives `0.8826316768`, minus tail `4.0 × 10⁻⁶` leaves `0.8826276768` (`+3.123 × 10⁻⁶` slack above `Γ₀ > π / (2 · 1.779688) = 0.8826245537...`).
3. **`CubicHyperplaneMixtureUpperBound.lean`, `Questions.lean`, Root Wiring & Direct Promotion**:
   - Close `realGrothendieckConstant < 1779688 / 1000000` via `realGrothendieckConstant_lt_of_mixtureBudgets` (`R = 1`).
   - `git rm -f TruthMines/RealGrothendieckConstant/STATE.md`, add `Questions.lean` + `README.md`, wire `TruthMines.lean` and `TruthMines/README.md`, pass `check-lean-claim --compiled`, `python3 -B -m frontier`, and `check_submission.py --diff main` (`0 errors, 0 warnings`), then promote directly to `ready/grothendieck-constant-exact-value` and remove worktree.
