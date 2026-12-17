Status: open

### Verified Lean Progress (Draft PR #487, commit `56da690fc9`)
- `[Lean]` `RealTypedEFX.lean`: `exists_complete_efx0_typed_real_of_int` lifts arbitrary integer `EFX₀` existence for three good types to arbitrary nonnegative real valuations via rational hyperplane separation (`0 sorry`).
- `[Lean]` `AlmostCommonWorst.lean`: `four_agents_three_types_reduces_to_max_worst_two` reduces four-agent three-type `EFX₀` to `max_worst ≤ 2` and `1 ≤ m 0 < |N₀| ≤ 4` (`m 0 ∈ {1, 2, 3}`, `0 sorry`).
- `[Lean]` `ThreeZerosComplete.lean`: `exists_typeCount_efx0_three_zeros` proves complete `m 0 = 3` existence (`0 sorry`).
- `[Lean]` `OneZeroWalk.lean` & `OneZeroComplete.lean` (`0 sorry`, `0 warnings`, verified compiled):
  - `one_zero_reduces_to_cardA_eq_two` and `swap12_rev_sorted_cardA_two`: reduces `m 0 = 1` to `β`-sorted `|A| = 2, |B| = 2`, `3 ≤ M₁ ≤ M₂`, unfreezable, low-surplus profiles, with type-`1`/`2` swap duality.
  - `conc_d2_eq_one_s0A_no_obs_k0`, `bal_top_s0A_even_M2_obs_b_bounds`, `s0B_two_slot_sharp_of_witness`, `b2_two_slot_sharp_dichotomy` (including sharp `min`-lower bound on `P u₂`), and `pair_M1_eq_three_efx0_or_B_lt_half_M2`.
  - `twoCoal_A_walrasian_spillover`: proves the general two-coalition `A`-Walrasian type-`2` spillover water-filling dichotomy for all `2 * d ≤ M₁` and `M₂` using `(2 * P i + bFlag i, -α i)` priority water-filling.

### Next Exact Step (`M₁ = 3, ∀ M₂ ≥ 3` and `4 ≤ M₁ ≤ M₂`)
- `[argument]` `[computation]` Complete parity-free, division-free linear proof of `exists_one_zero_cardA2_of_M1_eq_three` (`M₁ = 3` for all `M₂ ≥ 3`), verified symbolically for all `M₂ ≥ 4` in `QF_LRA`:
  1. In `b2_two_slot_sharp_dichotomy` at `(M₁, d₁, d₂) = (3, 2, 1)`, `s₀ ∈ A` and `M₂ = 3` are already excluded (`pair_M1_eq_three_efx0_or_B_lt_half_M2`), and `w s₀ 0 + c s₀ * w s₀ 2 < w s₀ 1 + c u₁ * w s₀ 2` contradicts `P u₂ + D < P u₁ < β s₀ + D` (when `1 ≤ c u₁`) or `|N₀| ≥ 2` + `α 1 + β 2 ≤ α s₀ + β 1` (when `c u₁ = 0`). Hence `w s₀ 0 + c s₀ * w s₀ 2 < c u₂ * w s₀ 2`, giving `1 ≤ c u₂ = c u₃`, `c s₀ + c u₁ + 2 * c u₂ = M₂`, `c u₁ + 1 ≤ c u₂`, `(c u₂ - 1) * D ≤ α s₀ + c s₀ * D < c u₂ * D`, `P u₂ < D`, and `(α s₀ + β u₂ - α u₂ ≤ P u₂) ∨ (α s₀ + 2 * β u₁ - α u₁ - β u₂ ≤ P u₂)`.
  2. Combining this with `twoCoal_A_walrasian_spillover` at `d = 1` (`P u_hi1 > D`, `P u_lo1 ≥ 2 * D`, `1 ≤ c₁ 2, c₁ 3`, `|c₁ 2 - c₁ 3| ≤ 1`) and `d = 0` (`P u_hi0 > 0`, `P u_lo0 ≥ 3 * D`, `1 ≤ c₀ 2, c₀ 3`, `|c₀ 2 - c₀ 3| ≤ 1`) — using only the integer gap upgrades `c₁ b + 1 ≤ c u₂ - c s₀ + c₁ u_hi1` (when `c₁ b * D < α b + c₁ u_hi1 * D`) and `c₀ b + 2 ≤ c u₂ - c s₀ + c₀ u_hi0` (when `c₀ b * D < α b + (c₀ u_hi0 - 1) * D`), WITHOUT needing `hc_alpha`, `c₂ = c₃` parity splits, or `c s₀ / c u₁` positivity splits — is unconditionally unsatisfiable over `ℚ` (`linarith` complete on every branch).
- `[computation]` After formalizing `exists_one_zero_cardA2_of_M1_eq_three`, combine `b2_two_slot_sharp_dichotomy`, `b2_s0A_dichotomy` (`d₃ ≥ 1`), `exists_conc_cap0_exit_threshold`, `twoCoal_A_walrasian_spillover`, and `swap12_rev_sorted_cardA_two` to close `4 ≤ M₁ ≤ M₂`, then complete `m 0 = 2` (`|A| = 2`), rebase onto `upstream/main`, and prune unused helpers.
