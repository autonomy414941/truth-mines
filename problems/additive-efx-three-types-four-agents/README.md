# Additive EFX0 for Four Agents and Three Types of Goods (PR #487)

## Target
Unconditional Lean 4 proof of complete strong `EFX0` existence for four agents (`n = 4`) and three types of goods (`t = 3`) across arbitrary multiplicity vectors `(m_0, m_1, m_2)` over `Z` and `R` (resolving Open Question 1(b) of Davidiuk et al., AAAI 2026 for `n = 4`, and extending Atashbar 2026 from `m <= 15` to all `m`).

## Status
- Active Draft PR #487 (`additive-efx-three-types-four-agents`, commit `6b38fe01af`).
- Completed & compiled (`0 sorry`, `0 warnings`): core reductions, `ThreeZerosComplete` (`m_0 = 3`), `OneZeroScarceSubfav`, `OneZeroAllSameSubfav`, `TwoZerosScarceSubfav`, `TwoZerosPeeling`, `TwoZerosSpillover`, `TwoCoalitionSpillover`, and `SellerOptimalWaterfill` (explicit-price priority waterfill).
- Next: compile `TwoZerosComplete`, `OneZeroComplete`, and `FourAgentsThreeTypes`, prune any unused helpers, add standalone verification certificate, run 15-venue prior-art check and all 5 CI gates, and mark PR #487 Ready.
