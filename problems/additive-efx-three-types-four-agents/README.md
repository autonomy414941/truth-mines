Status: open

# additive-efx-three-types-four-agents (Draft PR #487)

## Current State
- [Lean] `AlmostCommonWorst.lean`, `RealTypedEFX.lean`, and `ThreeZerosComplete.lean` compile cleanly with 0 sorry and standard axioms only.
- [Lean] `OneZeroWalk.lean` and `OneZeroComplete.lean` compile cleanly with 0 sorry: `one_zero_reduces_to_cardA_eq_two` and `exists_one_zero_cardA2_of_M1_eq_three` (`m 0 = 1`, `M1 = 3`, all `M2 >= 3`) are proved and verified.
- [Lean] `OneZeroGeneral.lean` upgraded to standard `module` / `@[expose] public section` format and compiles in 19s with 0 errors, 0 warnings, and 0 sorry (`bal_top_s0A_parity_shift` and `b2_bal3_sharp_dichotomy` with standard axioms `[propext, Classical.choice, Quot.sound]`).
- [Lean] For `m 0 = 2`, reduction to sorted `m 1 <= m 2`, `|A| in {1, 3}`, and no-pure-axis are proved; `|A| = 2` remains.

## Verified `M1 = 4` Complete Proof Tree & Fast Compilation Route
- [computation] Full homogeneous `Int` (`0 < D`) decision-tree extraction in Z3 (`QF_LRA`) succeeded across all 9 `(ts, bt0)` cross-pairs of `M1 = 4` (`M2 >= 4`) with `WFNoAlpha` only (neither `WFAlpha` nor `hN0` is needed in any of the 9 cross-pairs; `hN0` is only used in `m4_contra_tsA_env2` and `m4_bt0A_reduce`), yielding 7,792 total UNSAT leaves of 4-7 atomic linear inequalities each:
  - `tsA0_btA0` (266), `tsA0_btA1` (415), `tsA1_btA0` (231), `tsA1_btA1` (497)
  - `tsB2_btB3` (2,283; all other `tsB + btB` pairs are UNSAT with 0 `wA` and 0 gaps)
  - `tsB2_btA0` (1,287), `tsB2_btA1` (1,024), `tsB3_btA0` (910), `tsB3_btA1` (879)
- [computation] Benchmarking Lean 4 compilation showed why tactic search (`linarith` over `Q` or `omega` with 42 `Int` variables and 60 live hypotheses in local context) consumes 6-14 GiB RSS across thousands of leaves: `omega` scans all 60 live linear hypotheses over 42 variables unless unused hypotheses are absent or explicit Farkas weights are supplied.
- [argument] Emitting explicit positive integer Farkas certificates from Python (`linear_combination` or direct weighted `Int` inequality summation `add_lt_add` / `mul_le_mul_of_nonneg_left` on the 4-7 core hypotheses per leaf) avoids tactic search and context scanning completely, compiling in O(1) memory per leaf with zero `Q` scaling bridge needed.

## Next Concrete Steps
1. Emit explicit integer Farkas linear combinations at the leaves of the already-verified Z3 `Int` decision-tree generator for the 9 `M1 = 4` pairs (plus `m4_wA0_prune`, `m4_wA1_prune`, `m4_bt0A_reduce`, `m4_contra_tsA_env2`, `m4_contra_tsA_bt0B`) and assemble `exists_one_zero_cardA2_of_M1_eq_four`.
2. Generalize `m 0 = 1, |A| = 2` to `M1 >= 5` (`M2 >= M1`), then close `m 0 = 2, |A| = 2`.
3. Rebase onto latest `upstream/main`, prune unused helpers, and run full verification before marking PR #487 Ready.
