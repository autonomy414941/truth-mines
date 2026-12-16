# additive-efx-three-types-four-agents (Draft PR #487)

Status: open

## Target
Unconditional complete strong `EFX0` (`IsEFX0` / `IsTypeCountEFX0`) existence for 4 agents (`Fin 4`) and 3 types of goods (`Fin 3`) across all multiplicity vectors `(m_0, m_1, m_2) in N^3` over `Z` and `R` (resolving Open Question 1(b) of Davidiuk et al., AAAI 2026 for `n = 4`).

## Machine-Verified Progress on Branch (`2143c8e229`)
- [Lean] `ThreeTypesReduction.lean` + `AlmostCommonWorst.lean`: reduces all 4-agent 3-type `Z` profiles to `IsPosTypeProfile w`, `IsStrictTypeOrder w`, `max_worst <= 2`, and `m_0 in {1, 2, 3}` with `m_0 < |N_0|` (`RealTypedEFX.lean` transfers `Z` to `R`).
- [Lean] `ThreeZerosComplete.lean`: `exists_typeCount_efx0_three_zeros` solves `m_0 = 3`.
- [Lean] `SellerOptimalWaterfill.lean` + `SubfavSymmetryWaterfill.lean` (`721b60d125`): compiled `exists_seller_optimal_waterfill_alpha_prio`, `exists_froz3_b2_waterfill`, `one_zero_reduces_to_sorted_m1_le_m2`, and `two_zeros_reduces_to_sorted_m1_le_m2`.
- [Lean] `OneZeroSkewed.lean` (`f01d768aa8`, 1,091 lines, 0 sorry, 0 warnings): proved `exists_one_zero_of_cardA_eq_three` (`|A| = 3`) and `exists_one_zero_of_cardA_eq_one` (`|A| = 1`) unconditionally across all `(M_1, M_2) in N^2`. Together with `OneZeroAllSameSubfav.lean` (`|A| in {0, 4}`), only `|A| = 2` remains for `m_0 = 1`.
- [Lean] `OneZeroComplete.lean` (`2143c8e229`, 1,864 lines, 0 sorry, 0 warnings): compiled `beta_sorted_ab_structure`, `exists_b2_alpha_prio_base`, `le_sellerOptWalkCost_of_walrasian`, `isTypeCountEFX0_of_b2_0ov`, `isTypeCountEFX0_of_b2_0ov_price_floor`, `exists_one_zero_of_swap12`, `isTypeCountEFX0_of_froz3_eq3`, `isTypeCountEFX0_of_froz3_two_slot`, plus the `|A| = 2` Walrasian closed-form dichotomy pillars:
  1. `b2_sing_efx0_or_cj0_obs`: on `(M_1, 0, 0)` with `1 < |N_0|` and `1 <= M_1`, proves `u_1 in {0, 1}`, `D < P s_0`, `M_1 * D < P u_1`, `P u_2 = P u_3 = 0`, and dichotomy into `IsTypeCountEFX0 w` vs `c u_1 = 0` with strict envy against `(0, M_1 - 1, 0)`.
  2. `walrasian_price_eq_and_waterfill_balanced_of_bundle_eq`: `y i = y j` implies `P i = P j` and `|c i - c j| <= 1`.
  3. `b2_two_slot_s0B_dichotomy`: unified `1 <= d_2 <= d_1` (`d_1 + d_2 = M_1`) closed-form `Pstar <= P` lower bound on `(d_1, d_2, 0)`, proving that either `s_0 in {0, 1}`, or `s_0 in {2, 3}` with `{u_1, u_2} = {0, 1}`, `u_3 in {2, 3}`, `P s_0 = alpha s_0`, `P u_3 = 0` (automatically discharging `k = 0` `EFX0` via `1 < |N_0|` without assuming `D <= alpha s_0`), and dichotomy into `IsTypeCountEFX0 w`, explicit `u_2` linear price-floor failure, `c u_1 = 0` downward-step envy, or `c u_2 = 0` upward-step envy.

## Verified Mechanisms & Exact Z3 Findings for Remaining Cases
- [computation] Z3 `QF_LIRA` exact verification on `m_0 = 1, |A| = 2` (`A = {0, 1}, B = {2, 3}`, `2 <= |N_0|`, `3 <= M_1 <= M_2`):
  - Dual 1-step path `p_wf(M)` (`F_bal(M) u F_conc(M)`) over `b in {2, 1}` (or `p_wf(M_1)` on `b = 2` + `2coal_AB` pure coalition splits) has `0` counterexamples.
  - Note (`b = 2` Walrasian `p_wf(M_1)` alone is NOT sufficient even when `M_1 = M_2` or `2 | M_2`): Z3 `QF_LIRA` found `M = (3, 4)` (`w = [[63,32,28],[55,29,28],[54,23,28],[55,22,28]]`, `u_2` price floor fails at `(2, 1, 0)`) and `M = (4, 4)` (`w = [[343,172,72],[74,140,72],[73,71,72],[141,1,72]]`, `s_0 = 0 in A` at `(2, 2, 0)`), both solved immediately on `b = 1` (`swap12`) at `pair(4) = (2, 2, 0)` with `s'_0 = 0 in B_sw`.
  - On equal-tail `(d_1, t, t)` (`1 <= t < d_1`) when `s_0 in {0, 1}`, Z3 `QF_LIRA` proves `P 2 = P 3` identically, `(2, 1, 1)` / `(3, 1, 1)` `c >= 1` envies are `UNSAT`, `(2, 3, 1)` / `(3, 2, 1)` odd-parity split is the only `c >= 1` envy when `t = 1`, and `(2, 0, 0)` / `(3, 0, 0)` can occur when `t >= 2` and `w_b 0 < w_b 2` (resolved by shifting `d_1` by `1` along `F_bal` or transitioning to `b = 1`).
- [computation] For `m_0 = 2` (`two_zeros_reduces_to_sorted_m1_le_m2`: `2 <= M_1 <= M_2`, `3 <= |N_0|`, `max_worst <= 2`):
  - `full_2z(M)` (Phase 1 `0`-overlap `[(1,0,0),(1,0,0),(0,d,0),(0,M-d,0)]` for `ceil(M/2) <= d <= M` + Phase 2 `1`-overlap `[(1,d,0),(1,0,0),(0,M-d,0),(0,0,0)]` for `1 <= d <= M`) over `b in {2, 1}` achieves `0` misses across all `|A| in {1, 2, 3}` (and `0 / 8,755` misses on `b = 2` alone when `|A| = 2` and `M_1 <= M_2`), with `x_i 0 <= 1` automatic.

## Immediate Next Steps
1. Add `b2_bal_s0A_dichotomy` + discrete threshold walk connecting `b2_sing_efx0_or_cj0_obs` and `b2_two_slot_s0B_dichotomy` across `b in {2, 1}` (or `2coal_AB`) in `OneZeroComplete.lean` to close `exists_one_zero_of_cardA_eq_two` and `exists_typeCount_efx0_one_zero`.
2. Formalize `exists_typeCount_efx0_two_zeros` in `TwoZerosComplete.lean` via `two_zeros_reduces_to_sorted_m1_le_m2` + `full_2z`.
3. Assemble `FourAgentsThreeTypes.lean` (`Z` and `R`), prune any modules not transitively imported by `FourAgentsThreeTypes.lean`, and pass all Ready gates.
