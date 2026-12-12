# Planar Happy Ending Problem (`TruthMines.PlanarHappyEndingProblem`)

Pure-kernel Lean 4 formalization of the **Planar Happy Ending Problem** (Erdős–Szekeres convex polygon conjecture, $g(k) = 2^{k-2} + 1$, the $g(7) = 33$ heptagon boundary, and structural/decomposability barriers), with **0 `sorry`**, **0 extra `axiom`**, **0 `native_decide`**, and **0 digits** in Lean declaration names and filenames.

## Module Architecture

1. **`PlanarOrientationAndCupCapChains.lean`**
   - Foundational planar geometry in `ℝ²`: `Point`, `orient`, `GeneralPosition`, `InConvexPosition`, `HasConvexNGon`, `ErdosSzekeresForcing`.
   - `OrderedPlanarConfig N`, `CupTriple`, `CapTriple`, `IsCupChain`, `IsCapChain`, signotope / syzygy identities, and `four_point_inConvexPosition_iff_x_ordered`.
2. **`ProjectiveRootAndResidualTransfer.lean`**
   - Projective root map `projRootMap`, `projective_root_reduction`, `three_chain_bridge`, `residual_transfer_projective`, and `erdos_szekeres_le_balanced_add_residual_add_two` ($\mathrm{ES}(n) \le C_n + D_n + 2$).
   - `heptagon_residual_five_point_transversal` ($D_7 \le M_7(5, 6) + 5$).
3. **`SplitDecomposableAndFourCapExactThresholds.lean`**
   - Constructive slope-separated block concatenations `esCapCupBlock`, `esRangeConfig`, proving `erdos_szekeres_lower_bound_all_k` ($\mathrm{ES}(k) \ge 2^{k-2} + 1$, including $\neg \mathrm{ErdosSzekeresForcing}\; 7\; 32$), `erdos_tuza_valtr_constructive_lower_bound`, `esCapCupBlock_isDecomposable`, and `esRangeConfig_isDecomposable`.
   - Moshkovitz–Shapira down-set upper bound (`card_boundedDownSets_le`, `planar_split_upper_bound`) and exact diagonal split-polygon thresholds: `es_split_exact_all_k` ($\mathrm{ES}_{\mathrm{split}}(k) = 2^{k-2} + 1$, $\mathrm{ES}_{\mathrm{split}}(7) = 33$), with an explicit $2^{k-2}$-point witness satisfying `¬ HasPlanarSplitKGon cfg k` and `¬ HasConvexNGon k cfg.pointFinset`.
   - Complete pure-kernel proof of the **Decomposable Happy Ending Theorem** (`decomposable_happy_ending_etv`, `decomposable_happy_ending_exact_all_k`, `decomposable_happy_ending_heptagon_thirty_three`: $g_{\mathrm{decomp}}(k) = 2^{k-2} + 1$, with an explicit `IsDecomposable` witness of size $2^{k-2}$).
   - Exact small thresholds `es_three_exact` ($\mathrm{ES}(3) = 3$) and `es_four_exact` ($\mathrm{ES}(4) = 5$), plus `erdos_tuza_valtr_four_cap_lower_bound` and `decomposable_four_cap_exact` ($M_{n,\mathrm{decomp}}(4, n) = \binom{n-1}{2} + 1$ for all $n \ge 4$, with an explicit `IsDecomposable` witness).
4. **`FerrersHookCyclesAndHeptagonUpperBound.lean`**
   - Unconditional general exponential upper bound `erdos_szekeres_all_n_le_choose` ($\mathrm{ES}(n) \le \binom{2n-5}{n-3} + 2$ for all $n \ge 6$).
   - Common-endpoint cup-cap capacity `common_endpoint_cup_cap_sum_le`, `endpoint_cup_cap_extension`, and `FerrersShape` hook-length and box-count bounds (`FerrersShape.hookLen_bounds`, `FerrersShape.boxCount_le_mul`).
   - Pure-kernel heptagon and octagon bounds: `heptagon_cap_cup_five_six_le_thirty_five` ($M_7(5,6) \le 35$), `heptagon_balanced_le_seventy` ($C_7 \le 70$), `heptagon_residual_le_forty` ($D_7 \le 40$), **`erdos_szekeres_heptagon_le_one_hundred_twelve`** ($\mathrm{ES}(7) \le 112$, strictly beating Erdős–Szekeres `253` and Tóth–Valtr `127` without `native_decide`), and `erdos_szekeres_octagon_le_four_hundred_sixty_four` ($\mathrm{ES}(8) \le 464$), plus conditional sharpness bridges to $\mathrm{ES}(7) \le 81$ (from $M_7(5, 6) \le 25$ and $C_7 \le 49$) and $\mathrm{ES}(8) \le 319$ (from $C_8 \le 193$ and $D_8 \le 124$).
5. **`ResidualLowerBoundsAndDecomposabilityBarriers.lean`**
   - Exact junction capacity `esRangeConfig_junction_sum_le` ($|U| + |A| \le m + 2$) and unconditional residual lower bounds `residual_lower_bound_all_n` ($D_n \ge 2^{n-2} - n + 1$ for all $n \ge 6$), yielding `heptagon_residual_ge_twenty_six` ($D_7 \ge 26$), `octagon_residual_ge_fifty_seven` ($D_8 \ge 57$, strictly improving Schroeder 2026 Section 9's $D_8 \ge 50$), and `octagon_combined_ge_one_hundred_twenty_one` ($C_8 + D_8 + 2 \ge 121$, improving $114$).
   - Decomposability method barriers and abscissa-ordered reduction: `decomposable_method_barrier` (any counterexample to $\mathrm{ES}(k) = 2^{k-2} + 1$ for $k \ge 3$ must satisfy `¬ IsDecomposable cfg`), `decomposable_four_cap_method_barrier` (any counterexample to $M_n(4, n) = \binom{n-1}{2} + 1$ for $n \ge 4$ must satisfy `¬ IsDecomposable cfg`), and `orderedConfig_avoiding_bound_iff_erdosSzekeresForcing`.
6. **`Questions.lean`**
   - Registers `@[open_question]` entries for `PlanarHappyEndingHeptagonConjecture` ($g(7) = 33$), `ErdosSzekeresConvexPolygonConjecture` ($g(k) = 2^{k-2} + 1$), and settled milestones.

## Verification

From the repository root (with `lake` and `python3` in `PATH`):

```bash
lake build TruthMines.PlanarHappyEndingProblem.Questions
python3 -E -B tools/verify_lean.py --compiled TruthMines/PlanarHappyEndingProblem/*.lean
python3 -E -B tools/check_submission.py --diff upstream/main
```
