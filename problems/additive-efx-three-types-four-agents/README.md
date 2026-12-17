Status: open

Summary (Draft PR #487, branch additive-efx-three-types-four-agents, commit d9b07c4d5f):
- [Lean] Exposed six base Walrasian and b=2 dichotomy theorems in TruthMines.AdditiveEFX.OneZeroComplete and extended TruthMines.AdditiveEFX.OneZeroWalk (0 sorry, 0 warnings, verified via verify_lean.py --compiled --require-compiled) with conc_d2_eq_one_s0A_no_obs_k0, bal_top_s0A_even_M2_obs_b_bounds, and s0B_two_slot_sharp_of_witness.
- [computation] Z3 QF_LIRA verification confirms M = (3, 3) closes on pair = (2, 1, 0) alone, M = (3, M2) for M2 >= 4 closes via sing + pair + twoCoal_AB + twoCoal_BA, even M2 closes via conc threshold + single bal_top + twoCoal, and odd (M1, M2) closes via swap12_rev_sorted_cardA_two mirror inequalities.
- [argument] Next step: finish b2_two_slot_sharp_dichotomy and pair_M1_eq_three_efx0_or_B_lt_half_M2, close M1 = 3 and even/odd M2 cases in OneZeroWalk, add RealTypedEFX transfer, and prune unused helpers.
