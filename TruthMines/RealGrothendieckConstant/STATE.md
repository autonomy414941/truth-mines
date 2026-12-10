# STATE: Real Grothendieck Constant Upper Bound (`wip/grothendieck-constant-exact-value`)

## Target & Promotion Policy
- **Primary Target**: Pure-kernel Lean 4.35.0 proof (`0 sorry`, `0 native_decide`, standard 3 axioms `[propext, Classical.choice, Quot.sound]` only, `-DwarningAsError=true`) of
  `realGrothendieckConstant < 1779688 / 1000000` (`1.779688`),
  strictly beating Bo Peng (`arXiv:2610.24417`, `< 44496791 / 25000000 = 1.77987164`) and Ali Uyar (`Zenodo 24852153`, `< 1.779706143292` in Python/Arb with no Lean proof).
- **Direct Promotion**: Upon passing all gates, integrating latest `main`, and deleting `STATE.md`, promote directly to `ready/grothendieck-constant-exact-value` per `/srv/truth-mines/README.md` and remove the worktree and `/tmp/groth_*` build cache.

## Verified & Kernel-Compiled Modules (`17` modules, warm `.olean`s in `/tmp/groth_build/`)
1. `Definitions.lean` through `DoublyPeriodicKernel.lean` (Modules 1–14)
2. `PeriodicKernelTailCertificate.lean` (`1,794` lines): 192-panel outward Q30 fixed-point certificate; `all_three_tail_certificates_true` proved via `decide +kernel`.
3. `PeriodicWaveSobolevBounds.lean` (`3,962` lines): Sections 1–4 (`ComplexBallS` soundness, 10-harmonic inner wave Taylor/moment bounds, `norm_complexMehlerPartial_doublyPeriodic_le`, Faà di Bruno fourth-derivative majorants `norm_radialCircleDeriv_four_peng_inner_le`) compiled cleanly (`RSS = 4.23 GB`, `0 warnings`).
4. `PeriodicKernelTailBounds.lean` (`2,398` lines): Section 5 (`panelInnerBp_sound`, `panelOuterBp_gen_unpack`, `panelOuterBp_sound`, `runPanels192_spec`, `checkPanels192_unpack`, `integral_radialCircleDeriv_four_peng_sq_le`, `tail_pengPreprocessorPoly_2943 ≤ 40 / 10000000`, `tail_pengPreprocessorPoly_2687 ≤ 55 / 10000000`) compiled cleanly (`34.34s`, `RSS = 3.71 GB`, `-DwarningAsError=true`, standard 3 axioms `[propext, Classical.choice, Quot.sound]`, `check_submission.py` `0 error(s), 0 warning(s)`).

## Next Immediate Steps
1. **`PolynomialHeadPropagation.lean` & Content-Named Doubly-Periodic Head Certificates**:
   - **Budget**: Single-channel `(doublyPeriodicShift, pengPreprocessorPoly)` (`R = 1`, `w 0 = 1`, `N = 2943`) has exact head denominator `0.8826316768` and certified tail `4.000 × 10⁻⁶`, leaving `+3.123 × 10⁻⁶` slack above `Γ₀ > π / (2 · 1.779688) = 0.8826245537...`.
   - **Degree Support & `ℓ²`-to-`ℓ¹` Propagation**:
     * Prove `(P^j * (-X)^s).coeff n = 0` for `n < j + s` when `P.coeff 0 = 0`, reducing `multiGaussianPolyCoeff doublyPeriodicShift pengPreprocessorPoly n` (`1 ≤ n ≤ 2944`) strictly to `j + ∑ r, β r ≤ 2943` (`Odd (j + ∑ r, β r)`).
     * Prove `∑_{k < 2944} |c(k+1) - cApprox(k+1)| ≤ (π/2) * δ * (2 + δ) + err_arith` via `polyL1Norm_pengPreprocessorPoly_le_one` (`‖P‖₁ ≤ 1`) and Parseval (`∑' jb, A(jb)^2 = 1`).
   - **Doubly-Periodic Fourier-Hermite Certificate (`/tmp/groth_work/eval_exact_head.py` & `bench_full28.lean`)**:
     * Outer `8π`-periodic expansion `Q_j(s)` of `q_j(outerPeriodicShift s)` (`0 ≤ j ≤ 2943`, cutoff `F = 640`, `ω_n = n/4 ≤ 160`) achieves `δ_outer = 5.917 × 10⁻⁸` (`π δ_outer = 1.859 × 10⁻⁷`, 16x inside budget) via `sum_sq_hermiteSignCoeff_sub_le` on `[0, 4π]`.
     * Inner `16π`-periodic wave `F_n(y) = exp(i (n/4) innerPeriodicWave y)` has purely real Fourier coefficients `F̂_n(m)` (`|m| ≤ 512`), giving `h_k(n/4)` directly via `integral_auxHermiteProd_mul_cexp_sum` and `integral_normHermite_mul_cexp`, with `|m| > 512` tail `< 10⁻³⁰` for all `k ≤ 2943`.
     * Name all certificate modules strictly after mathematical content (zero serial numbers), using `/tmp/groth_work/lean_any_slot.py` for builds.
2. **`CubicHyperplaneMixtureUpperBound.lean`, `Questions.lean`, Root Wiring & Direct Promotion**:
   - Close `realGrothendieckConstant < 1779688 / 1000000` via `realGrothendieckConstant_lt_of_mixtureBudgets`.
   - Integrate latest `main`, `git rm -f TruthMines/RealGrothendieckConstant/STATE.md`, add `Questions.lean` (`@[open_question, search_keys ...]`) and `TruthMines/RealGrothendieckConstant/README.md`, wire `TruthMines.lean` and `TruthMines/README.md`.
   - Pass `-DwarningAsError=true`, `check-lean-claim --compiled` (with temporary `.lake` build or standalone audit as required by repository tooling, keeping `lake-manifest.json` unchanged), `python3 -B -m frontier`, and `python3 -E -B tools/check_submission.py --diff main` (`0 errors, 0 warnings`), then promote directly via `git branch -m wip/grothendieck-constant-exact-value ready/grothendieck-constant-exact-value`, remove worktree, and clean `/tmp/groth_*`.
