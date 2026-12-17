# additive-efx-three-types-four-agents (Draft PR #487)
Status: open

## Current Verified State (HEAD `3c10457c62` on `fork/additive-efx-three-types-four-agents`)
- [Lean] All modules in `TruthMines.AdditiveEFX` compile cleanly (`0 sorry`, `0 warnings`, standard axioms `[propext, Classical.choice, Quot.sound]`, `verify_lean.py --compiled --require-compiled` PASS).
- [Lean] Already complete and compiled:
  - `m₀ = 0` (`exists_typeCount_efx0_three_types_of_zero_stock`) and `m₀ = 3` (`exists_typeCount_efx0_three_zeros`).
  - `m₀ = 1` reduction (`one_zero_reduces_to_sorted_m1_le_m2` in `SubfavSymmetryWaterfill.lean`) to `β`-sorted `3 ≤ M₁ ≤ M₂`, `1 ≤ |A| ≤ 3`, `hunf`, `hlow`, `max_worst ≤ 2`, `1 < |N₀|`.
  - `m₀ = 1` skewed cases `|A| = 3` (`exists_one_zero_of_cardA_eq_three`) and `|A| = 1` (`exists_one_zero_of_cardA_eq_one`) in `OneZeroSkewed.lean`.
- [Lean] New verified theorems pushed in commits `7805887aeb`, `fb74d598c9`, and `3c10457c62` (`OneZeroComplete.lean`, 4,206 lines):
  - `b2_sing_efx0_or_cj0_obs`, `b2_two_slot_s0B_dichotomy`, and `b2_pair_efx0_or_alpha_A_gt`.
  - `s0A_pstar_walrasian`, `s0A_efx0_of_no_obs`, `s0B_bal_efx0_or_obs`, and unified `b2_s0A_dichotomy` covering both `s₀ ∈ A = {0, 1}` and `s₀ ∈ B = {2, 3}` across all `0`-overlap two-slot `conc(d₂) = (M₁ - d₂, d₂, 0)` and near-balanced three-slot `bal(t) = (M₁ - t, ⌈t/2⌉, ⌊t/2⌋)` partitions (eliminating welfare-tie gaps when `W(A) = W(B)`).
  - `conc_s0A_obs_b_parity_and_width`: proves width `< D` uniqueness of `c b₂ - c b₁` under two-slot `obs_b` (`d₂ ≥ 2, s₀ ∈ A`) and even parity `(c b₁ + c b₂) % 2 = 0` when `(d₂ - 1) * β b₂ ≤ D`, directly opposing the odd parity `(c' b₁ + c' b₂) % 2 = 1` of three-slot `obs_b`.
  - Exported (`theorem`/`lemma`) key dichotomies from `OneZeroComplete.lean` so downstream walk formalization can live in a lightweight importing module with fast (~6s) incremental builds.

## Computational Findings & Obstructions Avoided
- [computation] Normalized `QF_LIRA` checks confirm `b = 2` alone (`F_conc(b=2) ∪ F_bal(b=2)`) is insufficient at `M = (3, 4)` (`w = [[51, 26, 24], [50, 25, 24], [27, 2, 24], [26, 1, 24]]`) and `M = (4, 5)` (`w = [[293, 118, 20], [119, 60, 20], [62, 3, 20], [1, 2, 20]]`, where `2coal_AB`/`2coal_BA` also fail, solved by `b = 1` at `(3, 1, 1)`).
- [computation] Fixed `O(1)` subsets of `(d₂, t)` are refuted at `M = (37, 167)`, `w = [[3607, 135, 2], [9386, 305, 6], [6392, 1, 70], [3839, 1, 37]]` (`conc(d₂)` succeeds only on interior window `d₂ ∈ [6..17]` on `b = 2` and `d₂ ∈ [63..68]` on `b = 1`). The full discrete walk `F_conc ∪ F_bal` across `b ∈ {2, 1}` (`exists_one_zero_of_swap12`) is 100% `UNSAT` (always yields `EFX₀`) across all tested adversarial and random `β`-vectors.
- [argument] Recording full Walrasian IC (`hwal`) alongside welfare maximality (`hv_max`) and actual `k = 1` envy in the two-slot `s₀ ∈ B` branch sharpens `b2_s0A_dichotomy` to match exact seller-optimal waterfill failure cones, decoupling the `b = 2` (`M₁ ≤ M₂`) and `b = 1` (`M₂ ≥ M₁`) walks cleanly.

## Immediate Next Steps
1. Create a lightweight downstream module importing `OneZeroComplete` (and `SubfavSymmetryWaterfill`, `OneZeroSkewed`), tighten the exported `hwal` / `hv_max` / `s0B` `k = 1` envy clauses in `b2_s0A_dichotomy` as needed for the 1D discrete walk across `conc(d₂)` (`0 ≤ d₂ ≤ ⌊M/2⌋`) and `bal(t)` (`2 ≤ t ≤ ⌊2M/3⌋`) on `b ∈ {2, 1}`, and close `exists_one_zero_of_cardA_eq_two` and `exists_typeCount_efx0_one_zero`.
2. Proceed to the remaining `m₀ = 2` pure-axis low-surplus closure, assemble the top-level `Fin 4` / `Fin 3` integer and real (`RealTypedEFX.lean`) theorems, and prune any unused auxiliary modules/lemmas per `REVIEW.md`.
