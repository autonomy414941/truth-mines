# Waring's Problem for Fifth and Higher Powers (`G(k)` and `G(1, k)`)

Pure-kernel Lean 4 formalization advancing **Waring's Problem for Fifth and Higher Powers** (`G(k)`) and **Zenkin–Benfield–Lippard's Exact Positive-Power Constant** (`G(1, k)`, `arXiv:2404.08193v2`, March 31, 2025).

## Summary of Main Results

### 1. Short-Window Homogeneous Splitting Reduction and New Explicit Upper Bounds on `G(1, k)` (`7 ≤ k ≤ 15`)
In *"Integers that are not the Sum of Positive Powers"* (`arXiv:2404.08193v2`, March 31, 2025, Table 1 & Section 12), Brennan Benfield and Oliver Lippard bounded `G(1, k) ≤ G(k) + d` by searching directly for a single integer `n*` admitting exact positive `k`-th power representations of all `G(k)` consecutive lengths `d, d + 1, ..., d + G(k) - 1`. Because direct search for `G(k)` simultaneous lengths grows prohibitively, their Table 1 stopped at `k = 9` (`G(1, 7) ≤ 40`, `G(1, 8) ≤ 51`, `G(1, 9) ≤ 64`), stating that *"computing small values of `d` for large values of `k` becomes unattainable"* and posing lower `d`, improved `G(k)` substitutions, and bounds for higher `k` in Section 12.

In `Defs.lean` and `ExactPositivePowerAnchors.lean`, we resolve this bottleneck:
- **Short-Window Homogeneous Splitting Transfer (`exactPositiveWaringAsymptoticBound_of_short_window`)**: Whenever `c^k` splits into `r ≥ 2` positive `k`-th powers (`isSumOfPositivePowers_homog_split`), a base integer `nBase` only needs to cover a short window `[d, d + r - 2]` of width `r - 1` (independent of `G(k)`): multiplying by `c^k` automatically covers the entire contiguous interval `[d, d * r + r - 2]`, proving `G(1, k) ≤ s + d` for every `G(k) ≤ s ≤ (d + 1) * (r - 1)`.
- **Minkowski Binary-Interval Doubling (`isSumOfPositivePowers_interval_add_pair`)**: Builds width-`(r - 1)` windows algebraically from `3`–`6` equal-sum-of-like-powers collisions.
- **New Primitive `(6, 3, 4)` Sixth-Power Identity (`sixth_power_primitive_three_four_collision`)**: `11^6 + 88^6 + 90^6 = 21^6 + 74^6 + 78^6 + 92^6 = 995846858345` (global base GCD `1`).
- **Unconditional Universal Exact-Power Anchors and Conditional `G(1, k)` Transfer Bounds for `7 ≤ k ≤ 15`**: Every universal anchor interval `[d, M]` (`∃ nStar, ∀ u ∈ [d, M], IsSumOfPositivePowers k u nStar`) and parametric transfer theorem `1 ≤ s → s ≤ M - d + 1 → WaringAsymptoticBound k s → ExactPositiveWaringAsymptoticBound k (s + d)` is proved unconditionally in `ExactPositivePowerAnchors.lean`; instantiating `WaringAsymptoticBound k s` at the published circle-method bounds of Jörg Brüdern & Trevor D. Wooley (*J. Reine Angew. Math.* 2023(805), 115–142) yields the explicit `WaringAsymptoticBound k s_BW → ExactPositiveWaringAsymptoticBound k (s_BW + d)` corollaries below:

| Exponent `k` | Unconditional Anchor Window `[d, M]` | Prior Table 1 Bound (`arXiv:2404.08193v2`) | Lean Transfer Corollary (`WaringAsymptoticBound k s_BW → ExactPositiveWaringAsymptoticBound k B`) |
| --- | --- | --- | --- |
| `7` | `d = 7` (`[7, 54]`) | `G(1, 7) ≤ 40` | **`s = 31 → G(1, 7) ≤ 38`** (`s ≤ 48 → s + 7`) |
| `8` | `d = 9` (`[9, 78]`); algebraic `d = 10` | `G(1, 8) ≤ 51` | **`s = 39 → G(1, 8) ≤ 48`** (`s ≤ 70 → s + 9`) |
| `9` | algebraic `d = 15` (`[15, 158]`) | `G(1, 9) ≤ 64` | **`s = 47 → G(1, 9) ≤ 62`** (`s ≤ 144 → s + 15`) |
| `10` | **`d = 18`** (`[18, 226]`) | *(none)* | **`s = 55 → G(1, 10) ≤ 73`** (`s ≤ 209 → s + 18`) |
| `11` | **`d = 21`** (`[21, 328]`) | *(none)* | **`s = 63 → G(1, 11) ≤ 84`** (`s ≤ 308 → s + 21`) |
| `12` | **`d = 42`** (`[42, 815]`) | *(none)* | **`s = 72 → G(1, 12) ≤ 114`** (`s ≤ 774 → s + 42`) |
| `13` | **`d = 52`** (`[52, 1111]`) | *(none)* | **`s = 81 → G(1, 13) ≤ 133`** (`s ≤ 1060 → s + 52`) |
| `14` | **`d = 46`** (`[46, 1173]`) | *(none)* | **`s = 90 → G(1, 14) ≤ 136`** (`s ≤ 1128 → s + 46`) |
| `15` | **`d = 46`** (`[46, 1314]`) | *(none)* | **`s = 99 → G(1, 15) ≤ 145`** (`s ≤ 1269 → s + 46`) |

### 2. Unconditional `O(N^(7/10))` Eisenstein–Loeschian Six-Fifth-Power Gap Compression, Threshold Certificates, and Local Obstructions
In `FifthPowerDicksonAscentAndEisensteinReduction.lean`:
- **Breaking the `O(N^(4/5))` Classical Fifth-Power Greedy Gap Exponent (`fifth_power_global_seven_tenths_compression`)**: Pairing `(u ± v₁)`, `(u ± v₂)`, and `(u ± (v₁ + v₂))` collapses six fifth powers into `6 u^5 + 40 u^3 Q + 20 u Q^2` in a single Loeschian norm `Q = v₁^2 + v₁ v₂ + v₂^2` (`eisenstein_six_fifth_powers_biquadratic_identity`). Via two-stage parity-matched Bachet–Loeschian `X^2 + 3 Y^2 = 4 Q` approximation (`loeschian_two_stage_quarter_power_approx`, `0 ≤ T - Q ≤ 6 * u.sqrt + 5`) inside the positivity cone `4 Q ≤ 3 u^2 ⟹ v₁ + v₂ ≤ u`, every integer `N ≥ 6144` lies in `[6 u^5, 34 u^5]` for some `u ≥ 4` and within `420 * u^3 * u.sqrt + 458 * u^3 = O(N^(7/10))` above a sum of `6` nonnegative fifth powers.
- **Sharpness of Benfield–Lippard Conjecture 5.2 (`conjecture_five_two_sharp_threshold_witness`)**: Pure-kernel proof that `87918` is not a sum of at most `17` fifth powers while admitting an exact `18`-fifth-power decomposition, alongside sharp certificates for `98604` (`≤ 16` vs. `17`), `32016` (`≤ 18` vs. `19`), and `223` (`g(5) ≥ 37`).
- **Machine-Checked Local Eisenstein Obstructions**:
  1. *All-multiplicity varied-center `mod 3` obstruction* (`eisenstein_multiblock_universal_mod_three_obstruction`): every finite sum of Eisenstein zero-sum six-fifth-power blocks—even with arbitrary distinct centers—is divisible by `3`.
  2. *Equal-center `25`-adic ramification obstruction and varied-center escape* (`eisenstein_equal_center_ramified_twentyfive_obstruction`, `eisenstein_varied_center_twentyfive_escape`): any `m`-block equal-center sum with `¬ (5 ∣ m)` (`6, 12, 18, 24` fifth powers) satisfies `5 ∣ S → 25 ∣ S` (missing `5, 10, 15, 20 mod 25`), whereas two varied centers hit all four classes.
  3. *Single-block `mod 11` obstruction* (`eisenstein_single_block_mod_eleven_obstruction`): `E(u, v₁, v₂) % 11 ∉ {4, 7}`.

### 3. Singular-Series Infinite-Descent and Combinatorial Simplex Lower Bounds on `G(k)` and `G(1, k)`
In `SingularSeriesDescentObstructions.lean`, we prove unconditionally:
- `G(k) ≥ k + 1` for all `k ≥ 2` (`not_waringAsymptoticBound_self`),
- `G(2^r * m) ≥ 2^(r + 2)` for all `r ≥ 2, m ≥ 1` (`not_waringAsymptoticBound_dyadic`: `G(4) ≥ 16`, `G(8) ≥ 32`, `G(12) ≥ 16`, `G(16) ≥ 64`),
- `G(p^r * (p - 1) * m) ≥ p^(r + 1)` for all odd primes `p`, `r ≥ 0, m ≥ 1` with `(p, r, m) ≠ (3, 0, 1)` (`not_waringAsymptoticBound_odd_prime_totient`: `G(6) ≥ 9`, `G(10) ≥ 11`, `G(18) ≥ 27`, `G(20) ≥ 25`),
- `G(k) ≤ G(1, k)` (`waringAsymptoticBound_of_exactPositiveWaringAsymptoticBound`).

## Module Layout
- `Defs.lean`: Core definitions (`IsSumOfPositivePowers`, `IsSumOfAtMostPowers`, `WaringAsymptoticBound`, `ExactPositiveWaringAsymptoticBound`), homogeneous `(1, r)`-splitting (`isSumOfPositivePowers_homog_split`), anchor transfer (`exactPositiveWaringAsymptoticBound_of_anchor`), and Eisenstein six-fifth-power biquadratic collapse.
- `SingularSeriesDescentObstructions.lean`: Combinatorial simplex lower bound `G(k) ≥ k + 1` and unified `p`-adic singular-series infinite-descent engine.
- `ExactPositivePowerAnchors.lean`: Short-window anchor transfer, new primitive `(6, 3, 4)` identity, and explicit `G(1, k)` bounds for `7 ≤ k ≤ 15`.
- `FifthPowerDicksonAscentAndEisensteinReduction.lean`: Unconditional `O(N^(7/10))` six-fifth-power gap compression, Conjecture 5.2 sharp threshold certificates, and `mod 3, 11, 25` Eisenstein obstructions.
- `Questions.lean`: Open and settled `@[open_question]` frontier declarations.
