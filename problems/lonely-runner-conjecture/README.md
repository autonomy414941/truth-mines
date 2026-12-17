# Lonely Runner Conjecture (`lonely-runner-conjecture`)

Status: open

## Target Open Problem
Classical unshifted Wills–Goddyn Lonely Runner Conjecture on `ℝ/ℤ` (`0 < v₁ < ⋯ < vₖ`, `distInt (t * vᵢ) ≥ 1 / (k + 1)`), and **Giri & Kravitz's Subtorus / Codimension Conjecture** (*Math. Proc. Cambridge Philos. Soc.* 180(2), 2026, 343–361, Theorems 1.3–1.4, Conjecture 1.5 & Problem 1.6; restated as Conjecture 1.1 in Trakulthongchai, `arXiv:2611.38398v1`, Nov 2026): whether the higher-dimensional Lonely Runner spectra `S_k(𝕋^n)` depend only on codimension `d = n - k` (`S_k(𝕋^n) = S_{k+1}(𝕋^{n+1})`).

## Verified Progress
- **[Lean] Merged PR #731 (`518c6dadfe` on `main`): Codimension-Three Free-Coordinate Collapse (`n ≥ 6`) and `n ≥ 5` Spectrum Stabilization on `(1/4, 1/2]` (`TruthMines/LonelyRunnerCodimensionThree/`, `0 sorry`, `0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]`)**.
- **[Lean] Merged PR #773 (`434c1a7608` on `main`, unanimous 2/2 review approval): Full `n ≥ 4` Codimension-Three Top-Band Stabilization and Complete `n = 5` Classification Below `1/4` (`TruthMines/LonelyRunnerCodimensionThree/`, `0 sorry`, `0 native_decide`, standard axioms)**:
  - Settled the subtorus formulation of Bonfioli's Conjecture 6 at `n = 5` (`five_no_free_coord_below_quarter_eq_b2Ext`) and proved `codim_three_spectrum_stabilizes_above_quarter_from_four` (`∀ n ≥ 4, S_{n - 3}(𝕋^n) ∩ (1/4, 1/2] = S_1(𝕋^4) ∩ (1/4, 1/2]`).
- **[Lean] Active Codimension-Four Frontier (`lonely-runner-codim4-top-band` on `fork`): Four Compiled & `[PASS]`-Verified Foundation Modules (`TruthMines/LonelyRunnerCodimensionFour/`, `0 sorry`, `0 native_decide`, standard axioms)**:
  1. `F5KernelAndG2.lean`: `subtorusMaxLoneliness_fiveRunnerOneToFive`, `subtorusMaxLoneliness_g2Subtorus`, `no_free_coord_six_subtorus_eq_one_sixth` (`ML(U_C) = 1/6 < 1/5`, `D(U_C) = 1/3 ∈ S_1(𝕋^5)` for the `G_2` root torus at `n = 6`), `exists_f5_nonzero_vec_of_no_zero_row_col`, and `loneliness_ge_fifth_of_no_f5_coloop` (`s = 0` `𝔽_5`-coloop regime for all `n ≥ 7`).
  2. `FourRunners.lean`: `exists_two_cosets_mod5`, `exists_mod5_shift_scale_three_reals`, `lonely_runner_four_nat`, `lonely_runner_le_four_distinct_abs`, `codim_le_d_coalescing`, and `codim_le_three_loneliness_ge_fifth` (`ML(U) ≥ 1/5`, `D(U) ≤ 3/10` for codimension `≤ 3`).
  3. `F5Masks.lean` & `F5ShiftScale.lean`: precompiled `25`-bit and `125`-bit `𝔽_5` covering mask certificates (`f5_2x2_box_ok`, `f5_s2_2x3_ok`, `f5_s1_caseA_ok_{0,1,2}`, `f5_s1_caseB_ok_{0,1,2}`) and complete shift-scale solvers for `1 ≤ s ≤ 3` `5`-divisible saturated-kernel columns across all `k ≥ 3` (`exists_f5_shift_s3`, `exists_f5_shift_s2`, `exists_f5_shift_scale_s1`).
- **[計算 / 議論] Verified Complete Reduction for `CodimensionFourCollapse.lean`**:
  - Verified by mathematical argument that no `ℚ`-proportional column reduction is needed: `exists_fifth_point_of_mod5_zero_col` reduces directly to `hnz_mod5`; on the saturated integer kernel basis `u'` (`k = n - 4 ≥ 3`), `hnz_mod5` forces `s = |S_div5| ≤ 3` and guarantees that the mod-`5` representation matrix `R : Fin (4 - s) → Fin k → ZMod 5` of `S_rest \ B` has no zero row and no zero column, feeding directly into `loneliness_ge_fifth_of_no_f5_coloop` (`s = 0`) and `exists_f5_shift_scale_s1` / `exists_f5_shift_s2` / `exists_f5_shift_s3` (`1 ≤ s ≤ 3`).

## Concrete Next Steps
1. Assemble and compile `CodimensionFourCollapse.lean` (`no_free_coord_codim_four_loneliness_ge_fifth` for all `n ≥ 7`, `exists_no_free_coord_codim_four_eq_fifth`, and `codim_four_spectrum_stabilizes_above_three_tenths` for all `n ≥ 6`), `Questions.lean`, and `README.md` on `lonely-runner-codim4-top-band`.
2. Run all repository verification, prior-art, and submission checks against `upstream/main` and open a Ready PR.
