Status: open

# additive-efx-three-types-four-agents (Draft PR #487)

## Current State
- [Lean] `AlmostCommonWorst.lean`, `RealTypedEFX.lean`, and `ThreeZerosComplete.lean` compile cleanly with 0 sorry and standard axioms only.
- [Lean] `OneZeroWalk.lean` and `OneZeroComplete.lean` compile cleanly with 0 sorry: `one_zero_reduces_to_cardA_eq_two` and `exists_one_zero_cardA2_of_M1_eq_three` (`m 0 = 1`, `M1 = 3`, all `M2 >= 3`) are proved and verified.
- [Lean] `OneZeroGeneral.lean` compiles cleanly with 0 errors and 0 sorry (`verify_lean.py` verified). It contains:
  - `bal_top_s0A_parity_shift`: general `(d1, d2, d3)` balanced-top parity-shift EFX0 lemma when `s0 in A`.
  - `b2_bal3_sharp_dichotomy`: full sharp dichotomy for `(d1, d2, d3)` balanced-top allocations covering both `s0 in B` and `s0 in A`.
  - `NatGap`, `nat_gap`, `WFNoAlpha`, `WFAlpha`, `nat_le1_or_ge2`: reusable rational-scaled Nat-gap infrastructure for `M1 >= 4`.
  - `m4_contra_tsA_env2` and `m4_contra_tsA_bt0B`: verified contradictions for the `M1 = 4` `ts(s0 in A)` + `env2` branch and the entire `ts(s0 in A)` + `bt0(s0 in B)` family.
- [Lean] For `m 0 = 2`, reduction to sorted `m 1 <= m 2`, `|A| in {1, 3}`, and no-pure-axis are proved; `|A| = 2` remains.

## Verified Mathematical Analysis for Remaining `M1 = 4` Cases
- [computation] Z3 verification against the exact Lean predicates of `twoCoal_A_walrasian_spillover` (`d = 0, 1`), `b2_two_slot_sharp_dichotomy` (`(2, 2)`), and `b2_bal3_sharp_dichotomy` (`(2, 1, 1)`) confirms the entire `M1 = 4` (`M2 >= 4`) obstruction system is UNSAT:
  - `tsA + btA`: `btA` `sh_min_le_ap` is raw UNSAT (0 `wA`, 0 gaps); `env2`, `env3`, `sh_env2`, `sh_env3` are UNSAT using only the single Nat step (`cb_2 + 1 <= cb_s0`, etc.); only `tsA(0/1, 3lt2) + btA(0/1, sh_s0_ap)` survives and is UNSAT against `wA0 + wA1` using 3 `nat_gap`s (`t3_b3`, `b_{ap}_b2`, `b_{ap}_b3`).
  - `tsB + btB`: `(ts_s0, bt_s0) in {(2, 2), (3, 2)}` are raw UNSAT; `(3, 3)` is UNSAT via the single Nat equality `ct_2 = ct_j`; `(2, 3)` reduces to `(s0_0/s0_1) + (s0_1/s0_u3)` which is killed by `wA0 + wA1` + minimal gaps.
  - `tsB + btA`: `btA` `sh_min_le_ap` is raw UNSAT and `env2, env3, sh_env2, sh_env3` are killed by the single Nat step; only `tsB + btA(sh_s0_ap)` needs `wA0 + wA1` + minimal gaps.
- [argument] Extracting pure `(a, b, M2)` summary lemmas from `wA0` and `wA1` already closes `tsA(0)+btA(1)` and `tsA(1)+btA(0)` without cross-family variables; tightening those summaries by 2-3 linear clauses (or writing focused single-branch lemmas with `clear` of unused hypotheses) is the cleanest path to finish `exists_one_zero_cardA2_of_M1_eq_four`.

## Next Concrete Steps
1. Finish `m4_contra_tsA_bt0A`, `m4_contra_tsB_bt0B`, `m4_contra_tsB_bt0A`, and the rational-scaling bridge in `OneZeroGeneral.lean` to prove `exists_one_zero_cardA2_of_M1_eq_four`.
2. Generalize the `m 0 = 1, |A| = 2` obstruction proof to all `M1 >= 5` (`M2 >= M1`), then close `m 0 = 2, |A| = 2`.
3. Before marking PR #487 Ready: rebase onto latest `upstream/main`, prune unused helpers, and verify the full module build and axiom checks.
