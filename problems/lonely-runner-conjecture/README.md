# Lonely Runner Conjecture — Subtorus Spectra & Codimension Stabilization

Status: open

## Current Milestone (`lonely-runner-codim3-full-spectrum`, Draft PR #857)
Unconditional pure Lean 4 (`0 sorry`, `0 native_decide`, standard 3 axioms only, `0` external `certificates/`) resolution across `[0, 1/2]` of:
1. **`CodimensionThreeSubtorusSpectrumConjecture`** (Giri & Kravitz, *Math. Proc. Cambridge Philos. Soc.* 180(2), 2026, 343–361, Problem 1.6 at `k = n - 3`; Trakulthongchai, `arXiv:2611.38398v1`, Conjecture 1.1 at codimension `3`; Yi, Gill, Kim & Bu, `arXiv:2610.40694v3`, Remark 12.5):
   `forall n >= 4, lonelyRunnerSpectrum (n - 3) n = lonelyRunnerSpectrum 1 4`.
2. **`FiveRunnerAccumulationPointConjecture`** (Giri & Kravitz, 2026, Conjecture 1.5 at `n = 5`):
   `{d : R | AccPt d (Filter.principal (lonelyRunnerSpectrum 1 5))} = lonelyRunnerSpectrum 1 4`.

- **Early-Review Draft PR**: https://github.com/tomato414941/truth-mines/pull/857

## Previously Merged Milestones
- **PR #731 & PR #773 (`TruthMines/LonelyRunnerCodimensionThree`)**: Sharp `n >= 6` codimension-`3` no-free-coordinate `1/4` threshold, `T^5` sub-quarter `B_2`-extension classification, and full `n >= 4` top-band stabilization on `(1/4, 1/2]`.
- **PR #780 & PR #826 (`TruthMines/LonelyRunnerCodimensionFour`)**: Complete `T^6` `2`-subtorus classification below `1/5` (`G_2` root torus) and full `n >= 5` codimension-`4` top-band stabilization on `(3/10, 1/2]`.
- **PR #794 (`TruthMines/LonelyRunnerCodimensionFive`)**: Sharp `n >= 8` codimension-`5` no-free-coordinate `1/6` threshold and `n >= 7` top-band stabilization on `(1/3, 1/2]`.

## Verified Facts on `lonely-runner-codim3-full-spectrum` (`7/7 PASS`, `0 sorry`, `0 native_decide`, standard 3 axioms)
- **[Lean]** `FourRunnerRealization.lean` (`676` lines): `0 in S_1(T^4)`, `lonelyRunnerSpectrum_one_mono_succ`, `charSubtorus_zonotope_duality`, `three_column_zonotope_realization`, `four_column_zonotope_realization`.
- **[Lean]** `AccumulationPoints.lean` (`2,359` lines): Giri & Kravitz Theorems 1.3 & 1.4 (`lonelyRunnerSpectrum_one_pred_subset_accPt` and `accPt_lonelyRunnerSpectrum_one_subset_two` / `accPt_lonelyRunnerSpectrum_one_five_subset_two`), yielding `fiveRunnerAccumulationPointConjecture_of_codimensionThree` in `Questions.lean`.
- **[Lean]** `ZonotopeContact3D.lean` (`2,188` lines): `exists_active_facet_normal_form_3d`, `caratheodory_box_2d`, `exists_two_tangential_tile_3d`.
- **[Lean]** `FourColumnCompression.lean` (`450` lines): `gamma_unit_parametrization`, `lonelyRunnerSpectrum_one_four_of_mem_Z1_gamma`, `two_factor_subset_sum_obstruction`.
- **[Lean]** `TwoDivisorRealization.lean` (`585` lines): `two_factor_codim3_realization_of_abs_det_eq_one` and `four_runner_two_divisor_spectrum_mem` / `four_runner_two_divisor_spectrum_mem_of_contact`.
- **[Lean]** `ContactReduction.lean` (`1,627` lines): `one_div_two_mul_odd_mem_lonelyRunnerSpectrum_one_four` (`k = 1`), `exists_primitive_hnf_two_tangential_tile_3d`, `tileMatrix3D_std_contact_bounds`, `contact_vector_primitive_3d`, and `dvd_transverse_of_pinch_slice`.
- **[Argument + Computation]** Exact interior slice interval `(-theta_-(i, A), +theta_+(i, A))` bounded uniformly by `2k / N < 1` establishes simultaneous Dirichlet avoidance (`k |A Q_r - N q_r| <= N`); all `37 / 37` multi-compression `gA = 1` tiles (`q <= 214`) and all `14 / 14` super-obstructed `5`-column slicing cases (`N = 204..660`, `k * L_1 / N < 2.43 < 3`) admit switched-parameter `4`-column realizations in `S_1(T^4)`.

## Next Concrete Steps
1. Check automated Draft review feedback on Draft PR `#857`.
2. Complete the closed-form multi-compression / switched-contact bridge in `FullSpectrumStabilization.lean` in pure Lean 4 (`0 sorry`, `0 native_decide`, standard 3 axioms only).
3. Wire `codimensionThreeSubtorusSpectrumConjecture_proved` and `fiveRunnerAccumulationPointConjecture_proved` in `Questions.lean`, prune any unused intermediate lemmas (`REVIEW.md` Item 2), re-run `lean_targets.py`, `lake build`, `verify_lean.py --compiled --require-compiled`, `check_submission.py --diff upstream/main`, and `check_prior_art.py --markdown`, and promote `#857` to Ready.
