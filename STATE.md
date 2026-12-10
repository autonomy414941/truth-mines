# STATE: `wip/krzyz-eighth-exact`

## Objective
Settle Krzyż's Conjecture for the smallest open index `n = 8` (`TruthMines.KrzyzUniformBound.KrzyzEighthCoefficientConjecture`) in Lean 4 (v4.35.0): for every holomorphic nonvanishing `f : 𝔻 → 𝔻`,
`‖iteratedDeriv 8 f 0 / (Nat.factorial 8 : ℂ)‖ ≤ 2 / Real.exp 1`.

## Verified & Committed Lean 4 Modules (5 Modules, 7,448 Lines, 0 Warnings, Standard 3 Axioms)
All precompiled `.olean` artifacts reside in `/tmp/krzyz_oleans/`. Compile with `LEAN_PATH=/tmp/krzyz_oleans lean-mathlib` and audit with `LEAN_PATH=/tmp/krzyz_oleans check-lean-claim --compiled`.

1. `TruthMines/KrzyzEighthExact/CayleyLaguerre.lean` (1,122 lines, 22 theorems):
   Cauchy circle Taylor coefficients, Horner-induction Littlewood `H^2` subordination, `poly_completion_mul_bound`, `poly_completion_one_bound`.
2. `TruthMines/KrzyzEighthExact/LaguerreTransfer.lean` (941 lines, 22 theorems):
   Exact Laguerre recurrences `pPoly`/`dPoly`, `hasDerivAt_exp_neg_mul_dPoly`, `bL2Sq_antitone`, `herglotz_exp_eighth_poly_comp_le`, `herglotz_exp_eighth_le_bL2`, `herglotz_deriv_mul_eighth_poly_comp_le`.
3. `TruthMines/KrzyzEighthExact/SimpleRootEntropy.lean` (2,830 lines, 42 theorems):
   Self-inversive degree-8 unit-root polynomials, `qFun_ne_zero_closedBall`, Schwarz contraction, Jensen + `H^2` truncation contraction, radial limit bridge, and `simple_root_entropy_eight_le_two_div_e` (proving `|a_8| ≤ 2 / e` whenever the stationary polynomial reduces to `R = e^{-t} B^2`, covering `N = 8`).
4. `TruthMines/KrzyzEighthExact/ExtremizerExistence.lean` (1,505 lines, 20 theorems):
   Elementary bounds `7357 / 10000 < 2 / Real.exp 1` (`beta_lt_two_div_e`, `beta735_lt_two_div_e`), `t ≥ 8` exclusion (`sqrt_bL2Sq_eight_lt_two_div_e`), extremal `extremalEight` attaining `2 / e`, `[0, 8]^8 × 𝕋^8` compactness, coalescence into `AtomicConfig` (`1 ≤ cfg.N ≤ 8`), and first-variation KKT optimality `exists_extremal_atomicConfig_or_proved`.
5. `TruthMines/KrzyzEighthExact/OneDimTables.lean` (1,064 lines, 21 theorems):
   Pure-kernel (`decide`, zero `native_decide`) fixed-point `2^{-30}` exponential bounds (`powLo30_le_exp`, `exp_le_powHi30`), division-free `ℤ` Laguerre recurrences (`pInt8`, `dInt8`), 1D Lipschitz interval transfer (`herglotz_exp_eighth_interval_le`), and unconditional large-mass theorem `herglotz_exp_eighth_lt_of_ge_seven_halves` / `herglotz_exp_eighth_lt_two_div_e_of_ge_seven_halves` (`t ≥ 7 / 2 ⟹ |a_8| < 735 / 1000 < 2 / e`), which also eliminates `N = 1` and `N = 2` (`t ≥ 8 / N ≥ 4 > 7 / 2`).

## Certified Exact `2^{-24}` Integer Laurent SOS Certificates (`/tmp/krzyz_n8/`)
- `N = 3`: COMPLETE (`tree_N3.txt`, `sos_N3.bin` 314 KB; 219 splits, 341 SOS certs, max `0.619290 < 0.735`).
- `N = 4`: COMPLETE (`tree_N4.txt`, `sos_N4.bin` 12 MB; 1,066 splits, 2,457 SOS certs, max `0.718748 < 0.735`).
- `N = 5`: COMPLETE (`tree_N5.txt`, `sos_N5.bin` 266 MB; 4,105 splits, 14,148 SOS certs, max `0.734897 < 0.735`).
- `N = 6`: COMPLETE (`tree_N6.txt`, `sos_N6.bin` 4.2 GB; 39,572 splits, 147,496 SOS certs, max `0.73499999 < 0.735`).
- `N = 7`: RUNNING (`PID 1565475`: `OMP_NUM_THREADS=8 /tmp/krzyz_n8/subdiv_n7 7 7`, auto-resumed cleanly with 92,151+ certified SOS vertices in `/tmp/krzyz_n8/sos_N7.bin`, `4.7+ GB`, `BETA = 0.7357 < 2 / e`). Check `PID 1565475` and `/tmp/krzyz_n8/tree_N7.txt` immediately on resumption; if reaped at 2h before writing `tree_N7.txt`, verify record alignment of `sos_N7.bin` and re-run `OMP_NUM_THREADS=8 /tmp/krzyz_n8/subdiv_n7 7 7`.

## Next Steps
1. Check `PID 1565475` (`subdiv_n7 7 7`) and `/tmp/krzyz_n8/tree_N7.txt`.
2. Implement and verify `TruthMines/KrzyzEighthExact/ExtremizerAndMassBounds.lean`:
   - `fejer_riesz_poly` (`IsAlgClosed ℂ` induction on degree `d`),
   - stationary identity `S(z) = z g'(z) R(z)`, individual atom lower bound `1 / 8 ≤ cfg.mass j`, total mass lower bound `8 / (cfg.N : ℝ) ≤ ∑ j, cfg.mass j` (via `atomicSlope` / `SlopeDistribution.lean`),
   - `N = 8` closure (`R = e^{-t} B^2` + `simple_root_entropy_eight_le_two_div_e`), and reduction of `KrzyzEighthCoefficientConjecture` strictly to deficient support `N ∈ {3, 4, 5, 6, 7}` on `1 / 8 ≤ λ_j` and `8 / N ≤ ∑ λ_j < 7 / 2`.
3. Add pure-kernel `b2Upper` table verification on `[1 / 8, ∞)` (using `dInt8 2` / `dInt8 3` from `OneDimTables.lean`), then implement and verify `TruthMines/KrzyzEighthExact/LaurentSosAndInterpolation.lean` (Lemma 4.1 Laurent SOS soundness, Lemma 6.1 `T_op` + slab `ρ` interpolation, pure-kernel `N = 3` verification, and final `Questions.lean` + `experiments/krzyz-eighth-exact/verify.py`), run all submission gates, and promote to `review/krzyz-eighth-exact`.
