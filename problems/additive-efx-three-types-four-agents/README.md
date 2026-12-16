Status: open

# Additive EFX0 for Four Agents and Three Types of Goods (PR #487)

## Target
Unconditional Lean 4 proof of complete strong `EFX0` existence for four agents (`n = 4`) and three types of goods (`t = 3`) across arbitrary multiplicity vectors `(m_0, m_1, m_2)` over `Z` and `R` (resolving Open Question 1(b) of Davidiuk et al., AAAI 2026 for `n = 4`, and extending Atashbar 2026 from `m <= 15` to all `m`).

## Verified Progress
- **[Lean]** Compiled and pushed 28 Lean 4 modules in `TruthMines/AdditiveEFX/` up to `OneZeroMinSubfavTwo.lean` (`exists_typeCount_efx0_one_zero_min_subfav_le_two`, commit `ce9b7c3cb7`, `0 sorry`, `0 warnings`), with `ThreeZerosComplete.lean` (`m_0 = 3`) complete and `OneZeroAllSameSubfav.lean` / `TwoZerosScarceThreeGroup.lean` reducing `m_0 = 1` (`3 <= M_1, 3 <= M_2`) and `m_0 = 2` (`2 <= M_1, 2 <= M_2`) to mixed low-surplus base solvers.
- **[argument]** Proved two key single-numeraire reductions under pure multiplicity orientation `M_1 <= M_2` (`1 <-> 2` type swap whenever `M_2 < M_1`, eliminating all cross-numeraire nonlinearity):
  1. **3-level integer `alpha`-priority tie-breaking** (`P_key(i) = (2 * P_i + bFlag_i) * L + (L - alpha_i)`, `D_key = 2 * D * L`, `L = 1 + sum_l alpha_l`) inside `exists_discrete_waterfill` gives both standard water-filling and strict priority toward `B` (`bFlag = 0 < 1`) and higher `alpha_i` on equal `(P, bFlag)` in 15 lines.
  2. **12-line black-box `1-frozen` active-bundle bound**: whenever `exists_efx0_or_frozen_envies_two_types` on `S = {s_fr}` fails at active bundle `j != s_fr` (`(c_1, c_2)`), `EFX0` of `y_2` on the 3-agent complement `Fin 4 \ {s_fr}` forces `2 * (c_1 * w_{r,1} + c_2 * w_{r,2}) <= M_1 * w_{r,1} + M_2 * w_{r,2} + max(w_{r,1}, w_{r,2})` for every `r notin {s_fr, j}` alongside `w_{s_fr,0} + min(w_{s_fr,1}, w_{s_fr,2}) < c_1 * w_{s_fr,1} + c_2 * w_{s_fr,2}` (and constructive type-2 `FrozSpill` `d_2 = (M_2 + 1 - floor(f_1 * w_{u_2,1} / w_{u_2,2})) / 3` covers lone-`B` spillover directly).
- **[computation]** Verified across `300,000` trials (`m_0 = 1`) and `240,000` trials (`m_0 = 2`) under `M_1 <= M_2` that pure single-numeraire `b = 2` (`0` misses on `(3, 1)`, `(2, 2)`, and `(1, 3)` for both `m_0 = 1` and `m_0 = 2`, solving CE1-swapped, CE2, and all 18 Z3 zero-overlap counterexamples) is complete, and verified exact continuum `UNSAT` in Z3 `QF_LRA`/`QF_LIRA` for `(3, 1)` at `M_1 = 3, 4, 5` and `(2, 2)` at `M_1 = 3` across all `M_2 >= M_1`.

## Next Turn Plan
1. Add `exists_alpha_prio_walrasian_waterfill` / `exists_seller_optimal_waterfill_alpha_prio` to `SellerOptimalWaterfill.lean` and author, compile, and push `OneZeroComplete.lean` (`exists_typeCount_efx0_one_zero` via `1 <-> 2` swap to `M_1 <= M_2`).
2. Author, compile, and push `TwoZerosComplete.lean` (`exists_typeCount_efx0_two_zeros`) and `FourAgentsThreeTypes.lean` (`exists_complete_efx0_four_agents_three_types` over `Z` and `exists_complete_efx0_four_agents_three_types_real` over `R`).
3. Audit transitive imports from `FourAgentsThreeTypes.lean` (pruning any non-load-bearing side modules per `REVIEW.md` S2), add `certificates/additive-efx-three-types/`, run 15-venue `check_prior_art.py` and all 5 CI gates, and promote PR #487 to Ready.
