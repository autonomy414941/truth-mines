Status: open

## Summary
- [Lean] Draft PR #487 (`additive-efx-three-types-four-agents`) head `6e0f20d157` is pushed to `fork` and verified (`0 sorry`, `0 warnings`, standard axioms only). Completed milestones:
  - `AlmostCommonWorst.lean`: `four_agents_three_types_reduces_to_max_worst_two`.
  - `RealTypedEFX.lean`: `exists_complete_efx0_typed_real_of_int`.
  - `ThreeZerosComplete.lean`: `exists_typeCount_efx0_three_zeros`.
  - `OneZeroWalk.lean`: `one_zero_reduces_to_cardA_eq_two` and `exists_one_zero_cardA2_of_M1_eq_three` (`m 0 = 1`, `M₁ = 3`, `∀ M₂ ≥ 3`).
  - `m 0 = 2`: `|A| ∈ {1, 3}` and no-pure-axis cases proved; `|A| = 2` remaining.

## Turn 11 Progress (`m 0 = 1`, `M₁ ≥ 4`, `∀ M₂ ≥ M₁`)
- [computation] Audited the exact verbatim `QF_LRA` encoding of all Lean theorems (`b2_pair_efx0_or_alpha_A_gt`, `twoCoal_A_walrasian_spillover`, `b2_two_slot_sharp_dichotomy`, `b2_s0A_dichotomy`, `s0B_bal_efx0_or_obs`). Caught and fixed an earlier script bug where `k = 1`/`k = 2` obstruction conjunctions were overly strong and fractional `M₂` allowed cross-family parity mismatches.
- [argument] Identified the exact 1-unit `b_max → ap` parity shift (`bal_top_s0A_parity_shift`) for balanced `s₀ ∈ A` (`1 ≤ d₃ = d₂ ≤ d₁ ≤ d₃ + 1`) when `(c b₁ + c b₂) % 2 = 1`: shifting 1 copy of type 2 from the larger `B`-agent to `ap` (`c' ap = c ap + 1`, `c' b₁ = c' b₂ = min (c b₁) (c b₂)`) eliminates all `b₁ ↔ b₂` envy and preserves EFX₀ unless `min (c b₁) (c b₂) ≤ c ap`, `s₀` envies `ap` after the shift, or `1 ≤ c s₀` with `α b < D` envying `(0, 0, c s₀)` at `min (c b₁) (c b₂)`.
- [computation] Verified with exact verbatim Lean constraints + cross-family integer gaps (`C_i = C_j ∨ C_i + D ≤ C_j ∨ C_j + D ≤ C_i`) that `M₁ = 4, ∀ M₂ ≥ 4` is 100% soundly `QF_LRA` UNSAT in 4.55s using ONLY 4 families (`twoCoal_A_walrasian_spillover` at `d = 0, 1`, `b2_two_slot_sharp_dichotomy` at `(2, 2)`, and `b2_bal3_sharp_dichotomy` at `(2, 1, 1)`) plus `b2_pair_efx0_or_alpha_A_gt` — requiring ZERO `Pstar` construction in `s₀ ∈ B` (direct `hwal` + `hsurp` + `hres` from `exists_b2_alpha_prio_base` suffice).
- [computation] For `M₁ ≥ 5`, concrete counterexamples to the fixed 4-family set show that `B`-balanced type-1 splits `(1, k₀), (0, M₁ - k₀ - 2 d_B), (0, d_B), (0, d_B)` (e.g., `(0, 3, 1, 1)` for `M₁ = 5`, `(0, 3, 2, 1)` for `M₁ = 6`, `(0, 2, 3, 3)` for `M₁ = 8`) close the remaining `M₁ ≥ 5` parity/unbalanced-`B` gaps.

## Next Concrete Steps
1. Formalize `bal_top_s0A_parity_shift`, `b2_bal3_sharp_dichotomy`, and `exists_one_zero_cardA2_of_M1_eq_four` (`M₁ = 4, ∀ M₂ ≥ 4`) in a new file `TruthMines/AdditiveEFX/OneZeroGeneral.lean` and verify via `lake build` + `verify_lean.py --compiled --require-compiled`.
2. Generalize the `B`-balanced / `d`-walk family for `M₁ ≥ 5, ∀ M₂ ≥ M₁` in exact `QF_LRA` and formalize `exists_typeCount_efx0_one_zero`.
3. Close `m 0 = 2, |A| = 2`, rebase onto `upstream/main`, prune unused helpers, and verify the full `four_agents_three_types_efx0` theorem.
