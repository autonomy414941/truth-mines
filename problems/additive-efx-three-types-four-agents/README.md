Status: open

# additive-efx-three-types-four-agents (Draft PR #487)

## Current State
- [Lean] `AlmostCommonWorst.lean`, `RealTypedEFX.lean`, and `ThreeZerosComplete.lean` compile cleanly with 0 sorry, 0 warnings, and standard axioms `[propext, Classical.choice, Quot.sound]` (`m 0 >= 3` complete for `n = 4`).
- [Lean] `OneZeroWalk.lean`, `OneZeroComplete.lean`, and `OneZeroGeneral.lean` compile cleanly with 0 sorry and 0 warnings: `one_zero_reduces_to_cardA_eq_two`, `exists_one_zero_cardA2_of_M1_eq_three` (`m 0 = 1`, `M1 = 3`, all `M2 >= 3`), `bal_top_s0A_parity_shift`, and `b2_bal3_sharp_dichotomy` are proved and verified.
- [Lean] Complete `m 0 = 1, |A| = 2, M1 = 4, M2 >= 4` existence (`exists_one_zero_cardA2_of_M1_eq_four` in `OneZeroM1Eq4.lean`, commit `5386522020`, pushed to fork branch `additive-efx-three-types-four-agents`) is proved, compiled, and verified with 0 sorry, 0 warnings, 0 `native_decide`, and standard axioms `[propext, Classical.choice, Quot.sound]` only:
  - Built pure-`Init` reflective integer linear arithmetic certificate checker (`OneZeroM1Eq4Farkas.lean`, `LExpr`, `farkas_contra`, `imin`, `WFZ`, and unconditional water-filling price/allocation helpers).
  - Compiled all 5 pure-`Init` dual-LP Farkas obstruction modules (`OneZeroM1Eq4PartA.lean`, `OneZeroM1Eq4PartB.lean`, `OneZeroM1Eq4PartC1.lean`, `OneZeroM1Eq4PartC2.lean`, `OneZeroM1Eq4Aux.lean`; 7,605 leaves total, `< 0.9 GiB` RSS per module, 0 `omega` calls) and assembled `OneZeroM1Eq4.lean` (1,889 lines, built in 162s).
- [Lean] For `m 0 = 2`, reductions in `TwoZerosPeeling.lean`, `TwoZerosScarceSubfav.lean`, `TwoZerosScarceThreeGroup.lean`, and `TwoZerosSpillover.lean` prove `m 1 <= 1`, `min_subfav <= 1`, `|A| in {1, 3}`, and no-pure-axis (`two_zeros_reduces_to_low_surplus`); `|A| = 2` low-surplus pure-axis remains.

## Next Concrete Steps
1. Extend `m 0 = 1, |A| = 2` from `M1 in {3, 4}` to `M1 >= 5` (`M2 >= M1`): combine `b2_pair_efx0_or_alpha_A_gt`, `twoCoal_A_walrasian_spillover` (`d = 0` and `d = M1 / 2`), `b2_two_slot_sharp_dichotomy`, `b2_bal3_sharp_dichotomy`, and `exists_b2_alpha_prio_base` (with `k0 > 0` bundled on `s0` and exact `WFAlpha` water-filling bounds), testing parametric residue classes `M1 = 12 * q + r` so the reflective `LExpr` Farkas engine can close general `M1 >= 5` uniformly.
2. Close the remaining `m 0 = 2, |A| = 2` low-surplus pure-axis case following `two_zeros_reduces_to_low_surplus`, then assemble the top-level 4-agent 3-type `IsEFX0` theorem over `Z` and `R`.
3. Rebase onto latest `upstream/main`, prune superseded intermediate modules, and run full repository verification before marking PR #487 Ready.
