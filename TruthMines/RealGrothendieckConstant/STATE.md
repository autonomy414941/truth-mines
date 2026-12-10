# Campaign State: Real Grothendieck Constant (`wip/grothendieck-constant-exact-value`)

## Target & Promotion Convention
- **Target Theorem**: `realGrothendieckConstant < 1779688 / 1000000` (`1.779688`), pure-kernel Lean 4.35.0 (`0 sorry`, `0 native_decide`, standard 3 axioms `[propext, Classical.choice, Quot.sound]` only, `-DwarningAsError=true`), strictly beating Peng 2026 (`< 44496791 / 25000000 = 1.77987164`, `arXiv:2610.24417`) and Uyar Dec 2026 (`< 1.779706143292`, Zenodo `24852153`, unformalized Python/Arb).
- **Direct Promotion**: Per `/srv/truth-mines/README.md`, once root wiring, `STATE.md` removal, `check-lean-claim`, `#frontier`, and `python3 -E -B tools/check_submission.py --diff main` all pass, rename directly to `ready/grothendieck-constant-exact-value` and remove the worktree and `/tmp/groth_*`.

## Verified & Warm `.olean` Modules (`/tmp/groth_build/TruthMines/RealGrothendieckConstant/`)
1. Modules 1–15 (`Definitions.lean` through `DoublyPeriodicKernel.lean`): compiled & verified.
2. Module 16 (`PeriodicKernelTailCertificate.lean`, `1,787` lines): compiled & verified with exact 4-stream multinomial counts `aux3 = (4, 36, 24)` (`64 = 4^3`), `aux4 = (4, 48, 36, 144, 24)` (`256 = 4^4`), and `certifiedC4Cap = 20390003` (`all_three_tail_certificates_true` via `decide +kernel`).
3. Module 17 Sections 1–4 (`PeriodicKernelTailBounds.lean`, `3,962` lines): compiled & verified (`0 sorry`, `0 native_decide`, `-DwarningAsError=true`), proving:
   - Section 1–2: fixed-point `ComplexBallS` / `cMulNat_sound` / `trigNat12_sound`, `expNegHiS_sound`, `accumSineNat_sound`, `evalUbNat_sound`, and 165-box + degree-24 Gaussian Markov inner wave moment bounds (`runInner165_spec`, `integral_innerPeriodicWaveDeriv_pow_le`).
   - Section 3: exact conditional Gaussian polynomials for `smoothedSign1DDeriv` (`k = 0..4`), `checkOneRadiusAtBox_sound`, `runOuter512_spec`, and `integral_outerSmoothedJet_sq_le`.
   - Section 4: `HasAuxDerivChain` / `HasPrimaryDerivChain` for `outerSmoothedJet`, `norm_complexMehlerPartial_doublyPeriodic_le`, `fdb4Nat_sound`, `checkInnerFdb4Caps_true`, and `norm_radialCircleDeriv_four_peng_inner_le`.

## Remaining Proof Steps (Ready in `/tmp/groth_work/`)
1. **Tail Bound Closing (`tail_pengPreprocessorPoly_2943` & `tail_pengPreprocessorPoly_2687`)**:
   - Complete draft in `/tmp/groth_work/test_sec5.lean` (`2,264` lines, generator `/tmp/groth_work/build_sec5_clean.py`).
   - `pengAmp_sound`, `evalPengPolyLoop_spec`, `evalPengPoly41_sound` (verified `rc = 0` in `5.59s` in `/tmp/groth_work/t_loop_full.lean`), `g1dOuterNat_sound`, `auxDensityMajorant_four_eq`, `pairDensityMajorant_bounds`, `auxDensityMajorant_four_bounds`, `panel_outer_branch_sound`, `panel_inner_branch_sound`, `panel_perturb_bounds`, `panel_step_accum`, `integral_radialCircleDeriv_four_peng_sq_le`, and `tail_pengPreprocessorPoly_2943` (`≤ 40 / 10000000`) are all written.
   - Only remaining fix in `test_sec5.lean`: in `panel_perturb_bounds` line 1294 replace `dsimp only [Bool.false_eq_true, ↓reduceIte]` with `ite_eq_right Bool.noConfusion`, in `runPanels192_spec` line 1848 replace `rw [hcond]; rfl` with `rw [hcond, ite_eq_left rfl]`, and rewrite `runPanels192 (rem + 1) ...` directly via `rw [runPanels192.eq_2] at hrun ⊢` (instead of `have hrun_def := rfl`, which hits `maxRecDepth` comparing `have` vs `let` across `tailScale + csrOff - c1Off`). Keep Sections 1–4 in `PeriodicWaveSobolevBounds.lean` and put Section 5 in `PeriodicKernelTailBounds.lean` importing it so each file compiles in `< 55s`.
2. **Head Propagation & Harmonic-Band Certificates**:
   - `PolynomialHeadPropagation.lean`: finite unaliased degree support `j + |β| ≤ N = 2943` for odd `n ≤ 2943` (`c_{2944} = 0`), row-wise `ℓ¹` propagation (`polyL1Norm (P^j) ≤ 1`), Bessel `ε_j` bound on `condHermiteProfile`, 4-fold `(1 + η)^4 - 1` tensor bound, rank-96 `W_even`/`W_odd` + degree-`K_D` polynomial basis projection, and block-`8×8` `hadamard8` (`B = 2^64`) contraction soundness (prototyped in `/tmp/groth_work/bench_full28.lean`).
   - Content-named harmonic-band head certificate modules + `CubicHyperplaneMixtureUpperBound.lean` (`realGrothendieckConstant < 1779688 / 1000000`).
3. **Final Wiring & Promotion**:
   - Remove `STATE.md`, add `Questions.lean` (`@[open_question, search_keys ...]`) and `README.md`, wire into `TruthMines.lean` and `TruthMines/README.md`, pass `check-lean-claim`, `python3 -B -m frontier`, and `python3 -E -B tools/check_submission.py --diff main`, then promote to `ready/grothendieck-constant-exact-value` and clean up worktree + `/tmp/groth_*`.
