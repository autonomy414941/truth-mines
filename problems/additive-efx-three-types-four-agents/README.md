# additive-efx-three-types-four-agents (Draft PR #487)

Status: open

## Target
Unconditional complete strong `EFX0` (`IsEFX0` / `IsTypeCountEFX0`) existence for 4 agents (`Fin 4`) and 3 types of goods (`Fin 3`) across all multiplicity vectors `(m_0, m_1, m_2) in N^3` over `Z` and `R` (resolving Open Question 1(b) of Davidiuk et al., AAAI 2026 for `n = 4`).

## Machine-Verified Progress on Branch (`f01d768aa8`)
- [Lean] `ThreeTypesReduction.lean` + `AlmostCommonWorst.lean`: reduces all 4-agent 3-type `Z` profiles to `IsPosTypeProfile w`, `IsStrictTypeOrder w`, `max_worst <= 2`, and `m_0 in {1, 2, 3}` with `m_0 < |N_0|` (`RealTypedEFX.lean` transfers `Z` to `R`).
- [Lean] `ThreeZerosComplete.lean`: `exists_typeCount_efx0_three_zeros` solves `m_0 = 3`.
- [Lean] `SellerOptimalWaterfill.lean` + `SubfavSymmetryWaterfill.lean` (`721b60d125`): compiled `exists_seller_optimal_waterfill_alpha_prio`, `exists_froz3_b2_waterfill`, `one_zero_reduces_to_sorted_m1_le_m2`, and `two_zeros_reduces_to_sorted_m1_le_m2`.
- [Lean] `OneZeroComplete.lean` (`56be4e5110`, 0 sorry, 0 warnings): compiled `beta_sorted_ab_structure`, `exists_b2_alpha_prio_base`, `le_sellerOptWalkCost_of_walrasian`, `isTypeCountEFX0_of_b2_0ov`, `isTypeCountEFX0_of_b2_0ov_price_floor`, `exists_one_zero_of_swap12`, `isTypeCountEFX0_of_froz3_eq3`, and `isTypeCountEFX0_of_froz3_two_slot`.
- [Lean] `OneZeroSkewed.lean` (`f01d768aa8`, 1,091 lines, 0 sorry, 0 warnings): proved `exists_one_zero_of_cardA_eq_three` (`|A| = 3`) and `exists_one_zero_of_cardA_eq_one` (`|A| = 1`) unconditionally across all `(M_1, M_2) in N^2` via `+ e_2` Pareto welfare-maximizing induction (`InvA3` + `Reach3P`). Together with `OneZeroAllSameSubfav.lean` (`|A| in {0, 4}`), only `|A| = 2` remains for `m_0 = 1`.

## Verified Mechanisms & Obstructions for Remaining Two Cases
- [computation] For `m_0 = 1, |A| = 2` (`A = {0, 1}, B = {2, 3}`):
  1. Single connected 1-unit-step 0-overlap path `p_wf(M)` from `eq3(M)` (`((M - d_3 + 1)//2, (M - d_3)//2, d_3)` for `d_3 = M//3 .. 0`) to `pair(M)` to `sing(M) = (M, 0, 0)` (`(M - d_2, d_2, 0)` for `d_2 = M//2 .. 0`):
     - Over `b in {2, 1}`, achieves `0 / 25,000` misses on extreme `10^6` weights (`M <= 300`) and `0.000000` worst signed slack under adversarial hill-climbing. Note: `f_conc` alone (`d_3 = 0` without Stage 1 `eq3 -> pair`) fails on 2/25,000 extreme `10^6` cases (`M = (9, 4)` and `M = (8, 6)`), and `chain_1zero` on `b = 2` alone has `M_1 <= M_2` misses (`M = (5, 10)`).
  2.Even simpler `b = 2`-only combination when `3 <= M_1 <= M_2` (given by `one_zero_reduces_to_sorted_m1_le_m2`, without even needing `unfreezable` or `low_surplus`):
     - `p_wf(M_1)` on `b = 2` alone PLUS 2-coalition pure splits (`A = {0, 1}` gets `(1, d, 0), (0, M_1 - d, 0)` with `d in {0, d_cap}` and `B = {2, 3}` gets `(0, 0, ceil(M_2/2)), (0, 0, floor(M_2/2))`; or `B` gets `(1, 0, d), (0, 0, M_2 - d)` and `A` gets `(0, ceil(M_1/2), 0), (0, floor(M_1/2), 0)` where `d_cap` caps `(1, d)` so no agent envies `(1, d) - e_k`) achieved **`0 / 50,000` misses** on extreme `10^6` `M_1 <= M_2` trials AND **`0.000000` worst signed slack** across 10,000 adversarial hill-climbing steps!
     - [computation] Across `22 / 22` `M_1 <= M_2` failures of `p_wf(M_1)` on `b = 2`, at `sing(M_1) = (M_1, 0, 0)`, `c(u_1) = 0` (`u_1 in A`) and the unique violation is the other `A`-agent envying `(0, M_1, 0)` (`viols = [(1, 0, 1)]` or `[(0, 1, 1)]`), which directly explains why the 2-coalition split succeeds (save 4 cases where `1 in A` envies `B`'s `ceil(M_2/2)` under `2coal_A`, handled by `2coal_B` or `b = 1` `p_wf(M_2)`).
- [computation] For `m_0 = 2` (`3 <= |N_0|, max_worst <= 2`):
  - Connected 1-unit-step chain `get_2zeros_cands(M)` over `b in {2, 1}` (Phase 1 `0`-overlap `[(1,0,0),(1,0,0),(0,d,0),(0,M-d,0)]` for `ceil(M/2) <= d <= M`, followed by Phase 2 `1`-overlap `[(1,d,0),(1,0,0),(0,M-d,0),(0,0,0)]` for `1 <= d <= M`) achieved `0 / 15,169` random/extreme misses and `0.000000` worst signed slack across `12,250` adversarial hill-climbing steps with `x_i 0 <= 1` automatic.

## Immediate Next Steps
1. Formalize `|A| = 2` (`exists_one_zero_of_cardA_eq_two`) using `p_wf(M_1)` (`b = 2`) + `2coal_AB` (on `M_1 <= M_2`) or dual `p_wf` (`b in {2, 1}`), wire with `OneZeroSkewed.lean` (`|A| in {1, 3}`) in `OneZeroComplete.lean` to complete `exists_typeCount_efx0_one_zero`.
2. Formalize `exists_typeCount_efx0_two_zeros` in `TwoZerosComplete.lean`.
3. Assemble `FourAgentsThreeTypes.lean` (`Z` and `R`), prune unused early PR modules not transitively imported by `FourAgentsThreeTypes.lean`, update `README.md`, and run all Ready verification gates (`lean_targets.py`, `verify_lean.py --compiled --require-compiled`, `check_submission.py`, `check_prior_art.py`).
