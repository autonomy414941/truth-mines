Status: open

# Additive EFX0 for Four Agents and Three Types of Goods (PR #487)

## Target
Unconditional Lean 4 proof of complete strong `EFX0` existence for four agents (`n = 4`) and three types of goods (`t = 3`) across arbitrary multiplicity vectors `(m_0, m_1, m_2)` over `Z` and `R` (resolving Open Question 1(b) of Davidiuk et al., AAAI 2026 for `n = 4`, and extending Atashbar 2026 from `m <= 15` to all `m`).

## Verified Progress
- **[Lean]** Compiled and pushed commit `56be4e5110` in `TruthMines/AdditiveEFX/OneZeroComplete.lean` (`1115/1115` jobs, `0 sorry`, `0 warnings`, `0 native_decide`), establishing:
  1. `beta_sorted_ab_structure` and upgraded `exists_b2_alpha_prio_base` (exposing `sum c = M_2`, `hv_max`, duplicate-free nonzero-bundle walk lower bound `hwalk_nz`, and `k = 2` `EFX0`).
  2. `le_sellerOptWalkCost_of_walrasian` and `isTypeCountEFX0_of_b2_0ov_price_floor` (reducing full `IsTypeCountEFX0` of any `0`-overlap `b = 2` water-filling allocation with `D <= P s_0` and `y_j 1 * D <= P_j` to `c_j = 0` obligations alone).
  3. `exists_one_zero_of_swap12` (`1 <-> 2` good-type swap transfer for `(1, M_1, M_2)`) and 3-agent frozen `b = 2` closures `isTypeCountEFX0_of_froz3_eq3` and `isTypeCountEFX0_of_froz3_two_slot`.
- **[computation]** Verified across `82,213` valid `m_0 = 1` instances (`52,213` random/extreme up to `10^6` plus `30,000` targeted adversarial hill-climbing mutations; `max_worst <= 2`, `1 < |N_0|`, `1 <= |A| <= 3`, `3 <= M_1, M_2`, unfreezable, low-surplus) that the dual `0`-overlap seller-optimal alpha-priority water-filling family `F_bal_conc` over `b in {2, 1}` (`F_bal(M) = {(0, d_1, ceil((M - d_1)/2), floor((M - d_1)/2)) : ceil(M/3) <= d_1 <= M}` union `F_conc(M) = {(0, d_1, M - d_1, 0) : ceil(M/2) <= d_1 <= M}`) achieves `0` misses (`max violation = 0`). Also verified `0 / 141` misses on reduced `m_0 = 2` instances via `twoCoalitionOneZeroEachAlloc` union dual `0`-overlap 2-zeros water-filling (`forall i, y_i 0 <= 1`), and `9,840 / 9,840` step successes for `|A| = 3` `+ e_2` induction from `q = 0`.
- **[computation]** Ruled out pruned sub-families via explicit counterexamples: omitting interior `F_bal`, omitting `F_conc`, single-`d_cap` 6-candidate pruning, pure `b = 2` without the `b = 1` dual, naive 4-line closed-form `P` without seller-optimal Walrasian lowering, and arbitrary-state Pareto `+ e_2` without a reachability invariant.
- **[argument]** Established two key structural simplifications for the `F_bal_conc` Lean proof: (1) on any `beta`-sorted profile with `d_1 >= d_2 >= d_3`, explicit `s_0 = argmax_s (alpha_s + d_1 beta_{u_0(s)} + d_2 beta_{u_1(s)} + d_3 beta_{u_2(s)})` maximizes welfare globally across all 24 permutations (eliminating existential `pi`), and (2) stepping `d_1 -> d_1 + 1` in `F_bal` or `F_conc` satisfies a discrete crossing identity (`(d_1 + 1) - 1 = d_1`), preventing overshoot when `c_{d_1}(u_0) >= 1` transitions to `c_{d_1 + 1}(u_0) = 0`.

## Next Turn Plan
1. Complete `exists_typeCount_efx0_one_zero` in `TruthMines/AdditiveEFX/OneZeroComplete.lean` by formalizing explicit-`s_0` welfare maximization + discrete upward crossing on `F_bal` and `F_conc` combined with `exists_one_zero_of_swap12` (verifying the asymmetric obstruction predicate via Z3 `QF_LIA` first).
2. Formalize and compile `TruthMines/AdditiveEFX/TwoZerosComplete.lean` (`exists_typeCount_efx0_two_zeros`) combining `two_zeros_reduces_to_sorted_m1_le_m2`, `isTypeCountEFX0_twoCoalitionOneZeroEachAlloc`, and dual `0`-overlap 2-zeros water-filling (`forall i, y_i 0 <= 1`).
3. Formalize `TruthMines/AdditiveEFX/FourAgentsThreeTypes.lean` (`Z` and `R` main theorems), update `TruthMines/AdditiveEFX/README.md`, run `check_prior_art.py` and all Ready verification gates (`lean_targets.py`, `verify_lean.py`, `check_submission.py`).
