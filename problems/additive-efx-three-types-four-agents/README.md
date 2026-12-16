Status: open

# Additive EFX0 for Four Agents and Three Types of Goods (PR #487)

## Target
Unconditional Lean 4 proof of complete strong `EFX0` existence for four agents (`n = 4`) and three types of goods (`t = 3`) across arbitrary multiplicity vectors `(m_0, m_1, m_2)` over `Z` and `R` (resolving Open Question 1(b) of Davidiuk et al., AAAI 2026 for `n = 4`, and extending Atashbar 2026 from `m <= 15` to all `m`).

## Verified Progress
- **[Lean]** Compiled and pushed commit `721b60d125` (`1114/1114` jobs, `0 sorry`, `0 warnings`, `0 native_decide`), adding:
  1. `SellerOptimalWaterfill.lean`: `le_sellerOptWalkCost_fin4_of_subset`, discrete step bounds `waterfill_count_le_of_lt` and `waterfill_count_le_of_strict`, and 3-level `(P, bFlag, -alpha)` priority Walrasian water-filling (`exists_alpha_prio_walrasian_waterfill` and `exists_seller_optimal_waterfill_alpha_prio`).
  2. `SubfavSymmetryWaterfill.lean`: sub-favorite `1 <-> 2` swap + nonincreasing `beta`-sorting reductions `one_zero_reduces_to_sorted_m1_le_m2` (`3 <= M_1 <= M_2`) and `two_zeros_reduces_to_sorted_m1_le_m2` (`2 <= M_1 <= M_2`, returning `forall i, y i 0 <= 1`), empty-base zero-price non-envy `coalitionA_b2_waterfill_no_envy_zero`, and closed-form 3-agent frozen `b = 2` Myerson-Walrasian water-filling `exists_froz3_b2_waterfill`.
  3. Audited all PR #487 files against `upstream/main`: `MultiplicityProfile.lean` and `MultiplicitySharpness.lean` belong to `upstream/main` (must remain untouched), and all 25 PR-added modules in `TruthMines/AdditiveEFX/` are transitively load-bearing.
- **[argument]** Identified why raw `FrozPure` left spurious `QF_LRA` models on `(2, 2)` and `(1, 3)` at `M_1 = 3`: `1-frozen` on `({s_fr})^c` corresponds to 3-agent frozen `b = 2` water-filling (`c[s_fr] = 0`, closed-form linear prices `P_2 = d_2 * beta_2`, `P_1 = P_2 + (d_1 - d_2) * beta_1`, `P_0 = P_1 + (d_0 - d_1) * beta_0` formalized in `exists_froz3_b2_waterfill`), where singleton `(1, 0, 0)` on `s_fr` eliminates all `k = 0` envy identically.
- **[computation]** Verified `0` misses across both the pure `b = 2` mechanism under `M_1 <= M_2` (`0 / 11,159` on `m_0 = 1`; `0 / 35,016` on `m_0 = 2`) and the 6-base symmetric zero-overlap dual family (`0 / 9,471` on `m_0 = 1`, solving CE1, CE2, all 18 Z3 zero-overlap counterexamples, and the `M = (1, 10, 33)` boundary profile), and verified that the remaining `QF_LRA` continuous gaps at `M_1 = 6` arise solely from fractional `c_i` relaxations rather than integer water-filling failures.

## Next Turn Plan
1. Author, compile, and push `OneZeroComplete.lean` (`exists_typeCount_efx0_one_zero`) on top of `one_zero_reduces_to_sorted_m1_le_m2`, `exists_froz3_b2_waterfill`, and `exists_seller_optimal_waterfill_alpha_prio`.
2. Author, compile, and push `TwoZerosComplete.lean` (`exists_typeCount_efx0_two_zeros`) on top of `two_zeros_reduces_to_sorted_m1_le_m2` and `TwoCoalitionSpillover`, followed by `FourAgentsThreeTypes.lean` (`exists_complete_efx0_four_agents_three_types` over `Z` and `exists_complete_efx0_four_agents_three_types_real` over `R`).
3. Add `certificates/additive-efx-three-types/`, update `TruthMines/AdditiveEFX/README.md`, run 15-venue `check_prior_art.py` (`complete=true`) and all 5 Ready gates, reply in English on PR #487, run `gh pr ready 487`, and release `tm-notes` as `solved`.
