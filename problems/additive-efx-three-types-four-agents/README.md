Status: open

# Additive EFX0 for Four Agents and Three Types of Goods (PR #487)

## Target
Unconditional Lean 4 proof of complete strong `EFX0` existence for four agents (`n = 4`) and three types of goods (`t = 3`) across arbitrary multiplicity vectors `(m_0, m_1, m_2)` over `Z` and `R` (resolving Open Question 1(b) of Davidiuk et al., AAAI 2026 for `n = 4`, and extending Atashbar 2026 from `m <= 15` to all `m`).

## Verified Progress
- **[Lean]** Compiled and pushed 24 Lean 4 modules up to `OneZeroMinSubfavTwo.lean` (`exists_typeCount_efx0_one_zero_min_subfav_le_two`, commit `ce9b7c3cb7`, `0 sorry`, `0 warnings`), leaving only low-surplus `3 <= M_1` and `3 <= M_2` on `(3, 1)` and `(2, 2)` for `OneZeroComplete.lean`, plus `hlow_solver` for `TwoZerosComplete.lean` and top-level assembly `FourAgentsThreeTypes.lean`.
- **[argument]** Proved the universal `k = 0` water-filling non-envy identity for any numeraire-`2` base bundle `y(s_0) = (1, d, 0)` (`d >= 0`): summing Walrasian optimality `(alpha_i + d * beta_i) - P(s_0) <= v_{i,i} - P_i` with discrete water-filling `P(s_0) + (c(s_0) - 1) * D <= P_i + c_i * D` yields `d * beta_i + c(s_0) * D <= v_{i,i} + c_i * D + (D - alpha_i)`, so no agent with `D <= alpha_i` (in particular no `i in N_0`) can ever `EFX0`-envy `s_0` upon removing `k = 0`.
- **[computation]** Verified in Z3 `QF_LRA` (with `beta`-sorted 4-assignment reduction `b_3 < D < b_0 <= b_1 <= b_2`, confirming `F3` is `unsat` whenever `s_0 in A`) and across `400,000` adversarial near-tie and log-scale trials:
  1. The symmetric disjoint three-way family (`1-frozen` `exists_efx0_or_frozen_envies_two_types` + numeraire-`2` `{eq3, pair, sing}` + numeraire-`1` `{eq3, pair, sing}`) has `0` misses across both `(3, 1)` and `(2, 2)`.
  2. Pure single-numeraire (`b = 2` only, `100%` linear in `(alpha_i, beta_i, D)`) `1-frozen` + `{eq3, pair, sing, ov2}` has `0 / 23,559` misses on `(3, 1)`, and under the pure multiplicity orientation `M_1 <= M_2` (`1 <-> 2` swap on `(2, 2)`), pure `b = 2` `1-frozen` + `{eq3, pair, sing, ov1_sell, ov1_buy, ov2_sell, ov2_ceil, ov3_sell}` covers `(2, 2)` without cross-numeraire nonlinearity.

## Next Turn Plan
1. Author, compile, and push `OneZeroComplete.lean` (`exists_typeCount_efx0_one_zero`) using the single-numeraire `b = 2` linear structure (`M_1 <= M_2` orientation on `(2, 2)`).
2. Author, compile, and push `TwoZerosComplete.lean` (`exists_typeCount_efx0_two_zeros`) and `FourAgentsThreeTypes.lean` (`exists_complete_efx0_four_agents_three_types` and `exists_complete_efx0_four_agents_three_types_real`).
3. Prune any non-load-bearing helper modules/declarations, add `certificates/additive-efx-three-types/`, run the 15-venue prior-art check and all 5 Ready CI gates, and promote PR #487 to Ready.
