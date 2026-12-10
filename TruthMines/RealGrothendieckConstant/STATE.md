# STATE: Real Grothendieck Constant Upper Bound (`wip/grothendieck-constant-exact-value`)

## Target & Promotion Policy
- **Primary Target**: Pure-kernel Lean 4.35.0 proof (`0 sorry`, `0 native_decide`, standard 3 axioms `[propext, Classical.choice, Quot.sound]`, `-DwarningAsError=true`) of
  `realGrothendieckConstant < 1779688 / 1000000` (`1.779688`),
  strictly beating Bo Peng (`arXiv:2610.24417`, `< 44496791 / 25000000 = 1.77987164`) and Ali Uyar (`Zenodo 24852153`, `< 1.779706143292` in Python/Arb with no Lean proof).
- **Direct Promotion**: Upon passing all gates and deleting `STATE.md`, promote directly to `ready/grothendieck-constant-exact-value` per `/srv/truth-mines/README.md`.

## Verified & Kernel-Compiled Modules (`16` modules, warm `.olean`s in `/tmp/groth_build/`)
1. `Definitions.lean` through `DoublyPeriodicKernel.lean` (Modules 1–14)
2. `PeriodicKernelTailCertificate.lean` (`1,794` lines): refactored `runPanels192` into `panelBuildBases`, `panelInnerBp`, and `panelOuterBp`; `all_three_tail_certificates_true` proved via `decide +kernel`.
3. `PeriodicWaveSobolevBounds.lean` (`3,962` lines): Sections 1–4 (`ComplexBallS` soundness, 10-harmonic inner wave Taylor/moment bounds, `norm_complexMehlerPartial_doublyPeriodic_le`, Faà di Bruno fourth-derivative majorants `norm_radialCircleDeriv_four_peng_inner_le`) cleanly extracted and kernel-compiled (`RSS = 4.23 GB`, `0 warnings`).

## Next Immediate Steps
1. **`PeriodicKernelTailBounds.lean` (Section 5: `tail_pengPreprocessorPoly_2943 ≤ 40 / 10000000`)**:
   - Identified and eliminated the two remaining elaborator/kernel WHNF bottlenecks from `v5`:
     * Replaced `checkPanelsAux_eq_checkPanels192` (`generalize trigNat12 ... = zStep` triggered `kabstract` `isDefEq` against `Proj` `(runPanels192 192 ...).2 : ℕ`, forcing full 192-panel WHNF evaluation and `+4.5 GB` elaborator cache) with zero-WHNF `checkPanels192_unpack` using `peel_have` + `peel_bool_guard` on `checkPanels192.eq_1`.
     * Peeled the top 8 `let_fun` bindings (`idx .. z1`) in `runPanels192_spec` via `peel_have` so `z1` remains a 1-node `cdecl` FVar (`hz1_def`) rather than beta-inlining nested `trigNat12` branches across `hout`.
   - Patched source staged at `/tmp/groth_work/PeriodicKernelTailBounds_v6.lean` (`2,267` lines, `0 sorry`) and running in background (`PID 2169539`, log `/tmp/groth_work/v6_build.log`).
   - Check `/tmp/groth_work/v6_build.log`, copy into `TruthMines/RealGrothendieckConstant/PeriodicKernelTailBounds.lean`, compile `.olean` into `/tmp/groth_build/TruthMines/RealGrothendieckConstant/PeriodicKernelTailBounds.olean`, audit `#print axioms tail_pengPreprocessorPoly_2943`, and commit cleanly.
2. **`PolynomialHeadPropagation.lean` & Doubly-Periodic Bessel Head Certificates**:
   - Exact finite degree support `(P^j * (-X)^s).coeff n = 0` for `n < j + s` when `P.coeff 0 = 0`, reducing `1 ≤ n ≤ 2943` to `j + |β| ≤ 2943` (`Odd (j + |β|)`).
   - Because `outerPeriodicShift` (`8π`-periodic) and `innerPeriodicWave` (`16π`-periodic) are already strictly periodic with zero linear drift, uniform trigonometric approximations on `[0, 4π]` and `[0, 8π]` extend immediately to all of `ℝ` and propagate with factor `1` into `ℓ²` Hermite bounds via `sum_sq_hermiteSignCoeff_sub_le`, `integral_auxHermiteProd_mul_cexp_sum`, `sum_sq_normHermite_complex_sub_le`, and `integral_normHermite_mul_cexp` (zero Poisson summation or complex contour shifting needed), contracted via the base-`2^64` packed `Nat` `hadamard8` architecture (`bench_full28.lean`).
3. **`CubicHyperplaneMixtureUpperBound.lean`, `Questions.lean`, Root Wiring & Direct Promotion**:
   - Close `realGrothendieckConstant < 1779688 / 1000000` via `realGrothendieckConstant_lt_of_mixtureBudgets` (`R = 1`).
   - `git rm -f TruthMines/RealGrothendieckConstant/STATE.md`, add `Questions.lean` + `README.md`, wire `TruthMines.lean` and `TruthMines/README.md`, pass `check-lean-claim --compiled`, `python3 -B -m frontier`, and `check_submission.py --diff main` (`0 errors, 0 warnings`), then promote directly to `ready/grothendieck-constant-exact-value` and remove worktree.
