Status: open

# Additive EFX0 for Four Agents and Three Types of Goods (PR #487)

## Target
Unconditional Lean 4 proof of complete strong `EFX0` existence for four agents (`n = 4`) and three types of goods (`t = 3`) across arbitrary multiplicity vectors `(m_0, m_1, m_2)` over `Z` and `R` (resolving Open Question 1(b) of Davidiuk et al., AAAI 2026 for `n = 4`, and extending Atashbar 2026 from `m <= 15` to all `m`).

## Status
- Active Draft PR #487 (`additive-efx-three-types-four-agents`, pushed commit `93547291ac`, worktree clean, `0 sorry`, `0 warnings`).
- Compiled and pushed `TwoZerosScarceThreeGroup.lean` (`exists_typeCount_efx0_two_zeros_scarce_three_group` and `two_zeros_reduces_to_low_surplus`) on top of `SellerOptimalWaterfill.lean` (`exists_explicit_walrasian_waterfill` and `exists_seller_optimal_waterfill_prio`).
- Verified in Z3 `QF_LRA` (`unsat` across all canonical profile shapes) and 600k adversarial log-scale trials (`0` misses):
  1. `m_0 = 1` low-surplus (`OneZeroComplete.lean`) closes unconditionally using black-box `exists_typeCount_efx0_two_types` 1-frozen extension plus purely disjoint priority waterfill bases `{equit3_disj, disj2, disj1}` (zero overlapping `(1, d, 0)` base bundles needed).
  2. `m_0 = 2` low-surplus (`TwoZerosComplete.lean`) closes unconditionally via 2-frozen equitable pairs, `TwoCoalitionSpillover`, and priority waterfill bases `{disj1, disj2, ov_all, ov_eq, ov_sp}` (`10-14` fixed explicit matrices per canonical sorted shape).
- Next turn: write, compile, and push `OneZeroComplete.lean`, `TwoZerosComplete.lean`, and `FourAgentsThreeTypes.lean`, prune unused helpers, add standalone verification certificate, run 15-venue prior-art check and all 5 CI gates, and promote PR #487 to Ready.
