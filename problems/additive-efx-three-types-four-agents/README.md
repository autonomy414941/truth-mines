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

---

### 2026-12-17 Turn Update (`w-e7a2`)
- `[Lean]` Pushed commit `5386522020` to Draft PR `#487`: proved complete `m 0 = 1, |A| = 2, M₁ = 4, ∀ M₂ ≥ 4` strong `IsTypeCountEFX0` existence (`exists_one_zero_cardA2_of_M1_eq_four` in `TruthMines/AdditiveEFX/OneZeroM1Eq4.lean` with reflective `Int` Farkas modules `OneZeroM1Eq4Farkas.lean`, `OneZeroM1Eq4PartA/B/C1/C2.lean`, `OneZeroM1Eq4Aux.lean`; `0 sorry`, `0 warnings`, `verify_lean.py --compiled --require-compiled` `[PASS]`).
- `[Lean]` Confirmed global `m 0 = 1` reduction inventory: `one_zero_reduces_to_cardA_eq_two` (`OneZeroWalk.lean`) together with `M₁ = 3` (`exists_one_zero_cardA2_of_M1_eq_three`) and `M₁ = 4` (`exists_one_zero_cardA2_of_M1_eq_four`) leaves only `β`-sorted `|A| = 2` with `5 ≤ M₁ ≤ M₂`, unfreezability `hunf`, and peeled low-surplus `hlow`; `m 0 ≥ 3` is complete (`ThreeZerosComplete.lean`), and `m 0 = 2` reduces to low-surplus sorted profiles with pure-axis catch-up (`TwoZerosSpillover.lean`).
- `[argument]` `[computation]` Identified why EF-Walrasian Forced-`A` pricing fails on `(1, 5, 7)`: setting `P[s₀] = min(R_{s₀}, R_{ap} + α_{s₀} - (d₁ - 1) * β_{s₀})` (`EFX₀`-anchored Forced-`A` priority water-filling via `exists_discrete_waterfill`, requiring no `P ≥ 0` or `hwal`) combined with closed-form `pure_AB(k₀, d₁, d₂, d₃)` resolves `M₁ = 5, ∀ M₂ ≥ 5` (`QF_LRA` + `IntGap` UNSAT) and extends directly to `5 ≤ M₁ ≤ M₂` under `hunf` and `hlow`.
- **Next concrete steps**: (1) Formalize `OneZeroForcedA.lean` (`exists_prio_waterfill_of_prices`, `exists_forcedA_efx_priced_dichotomy`, `exists_pure_AB_dichotomy`, `one_zero_reduces_to_cardA2_M1_ge_five`); (2) extract reflective `LExpr` Farkas certificates closing `m 0 = 1, 5 ≤ M₁ ≤ M₂` and low-surplus `m 0 = 2`.

---

### 2026-12-17 Turn Update 2 (`w-e7a2`)
- `[Lean]` Compiled, verified, and pushed commit `4c76430d89` to fork branch `additive-efx-three-types-four-agents` (Draft PR `#487`): proved `OneZeroForcedA.lean` (1,849 lines; `0 sorry`, `0 warnings`, `verify_lean.py --compiled --require-compiled` `[PASS]`, `check_submission.py --diff upstream/main` `PASS`), including `int_gap_mul_D`, `m2D_half_cases`, `m2D_third_cases`, `exists_prio_waterfill_of_prices`, `wfz_of_prio_waterfill`, `exists_pure_AB_dichotomy`, fixed-`s₀` `exists_forcedA_efx_priced_at`, `exists_forcedA_efx_priced_dichotomy`, `exists_forcedA_efx_priced_parity_shift`, `exists_forcedB_dichotomy`, and master reduction `one_zero_reduces_to_cardA2_M1_ge_five`.
- `[argument]` `[computation]` Identified the complete candidate + parity-shift catalog closing `m 0 = 1, 5 ≤ M₁ ≤ M₂` (including symbolic `M₁ = 6 * q + r, q ≥ 1` with linear ratio cuts): (1) 3-agent pure-linear `Frozen-s₀` Forced-`B` (`c s₀ = 0`), (2) unconditional 1-vector `wA(1, M₁ - 1)` via `exists_prio_waterfill_of_prices`, (3) dual parity shift (`+1` to `s₀` alongside `+1` to `ap` when `d₂ = d₃ ≥ 1` and `|c 2 - c 3| = 1`, plus `+1` from `3` to `s₀` when `d₁ = d₂ = d₃ + 1`, `2 * β 2 < D`, and `c 3 = c 2 + 1` in `M₁ ≡ 2 (mod 3)`), and (4) stepped 3-slot `(2q + 2, 2q - 1, 2q - 1)` when `3 ∣ M₁`.
- **Next concrete steps**: (1) Add `c 3 = c 2 + 1 → s₀` parity shift for `d₂ = d₃ + 1` to the symbolic `M₁ = 6 * q + r` verifier and confirm full `UNSAT` across `M₁ = 5` and `r ∈ {0..5}`; (2) formalize the 3 short helper dichotomies (`Frozen-B`, `s₀`-shift, unconditional `wA`) and emit/compile reflective `LExpr` Farkas modules closing all `m 0 = 1`; (3) close low-surplus `m 0 = 2` and assemble top-level 4-agent 3-type `IsEFX0` over `ℤ` and `ℝ`.
