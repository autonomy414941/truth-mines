# Shifted and Lacunary Lonely Runner Bounds (`TruthMines.Results.LonelyRunnerShiftedLacunary`)

Machine-checked advances on the **Lonely Runner Conjecture** and **Wills' Shifted Lonely Runner Problem** (`distInt (v_i * t + s_i) ≥ δ` uniformly across arbitrary real phase shifts `s_i ∈ ℝ`, where general shifted LRC fails at `k = 5` for speeds `(1, 2, 3, 4, 5)` by Criado–Santos 2026), built directly on `TruthMines.Results.LonelyRunnerSpectralGap.Defs.distInt`.

Every theorem in this directory strictly improves the best published or preprinted constant in its regime.

## Summary of New Mathematical Results vs. Prior Record Holders

| Regime | Best Prior Bound in Literature | New Machine-Checked Theorem | Lean Declaration(s) |
| :--- | :--- | :--- | :--- |
| **All-`k ≥ 1` Lacunary LRC** (`δ = 1/(k+1)`) | `(k+1)^{3e/(k+1)}` (`3e ≈ 8.1548`, unshifted; Rosenfeld, Oct 2025, Cor. 10) | **`(k+1)^{(37/5)/(k+1)}`** (`37/5 = 7.4 < 2.7223 e`), **uniformly for all real shifts `s_i ∈ ℝ` and all `k ≥ 1`** | `shifted_lacunary_lrc_all_k` |
| **Asymptotic Lacunary LRC** (`1 + c log(k+1)/(k+1) ≤ v_{i+1}/v_i`, `δ = 1/(k+1)`) | `c > 2e ≈ 5.4366` (shifted endpoint-shaving threshold); `c > 3e ≈ 8.1548` (unshifted; Rosenfeld, Oct 2025, Sec. 8); `c > 8e ≈ 21.746` (Dubickas 2011, Cor. 1.2) | **`c > 19/4 = 4.75 < 1.7475 e < 2e`** (and all `c > α ∈ [37/8, 5]` with `delayPoly5 (1/α) > 0`, root `c_* ≈ 4.748496`), **for all shifts `s_i ∈ ℝ`** | `shifted_lacunary_lrc_sub_two_e`, `shifted_lacunary_lrc_above_delayPoly5` |
| **Tail-Lacunary LRC with Arbitrary Slowest `m₀` Speeds** (`δ = 1/(k+1)`) | `m₀ ≤ ⌊(k+1)/(8e)⌋` (`≈ 4.6%`), `c > 8e ≈ 21.746` (unshifted; Czerwiński 2018, Thm. 4) | **`m₀ ≤ (k+1)/7`** (`≈ 14.3%`, `3.11×` prefix) at **`c > 5 < 1.840 e < 2e`** (`> 4.3×` smaller constant), **for all shifts `s_i ∈ ℝ`** | `shifted_tail_lacunary_lrc_seventh_prefix` |
| **Shifted Superincreasing Existence** (`∑_{j < i} v_j ≤ v_i`, finite & `n = ∞`) | `δ = 1/69 ≈ 0.014493` (measure `0`, Hausdorff dim `< 1`; Yi–Gill–Kim–Bu, Dec 2026, App. A7, Thm. A7.1) | **`δ = (2√3 - 3)/10 ≈ 0.046410 > 9/194 > 1/22`** (`3.20×` improvement, finite & `n = ∞`, real & integer speeds) | `weakly_superincreasing_shifted_loneliness_infinite`, `superincreasing_int_shifted_loneliness_finite` |
| **Shifted Superincreasing Positive Measure** (`∑_{j < i} v_j < v_i` on `ℤ`) | `δ = 1/97`, Lebesgue measure `≥ (14/15)^k` (Yi–Gill–Kim–Bu, Dec 2026, Cor. 21.3(a)) | **`δ = 1/94` with strictly larger measure `≥ (15/16)^k > (14/15)^k`**; **`δ = 1/91` at identical measure `≥ (14/15)^k`**; and **`δ = 1/90` with tradeoff measure `≥ (12/13)^k < (14/15)^k`** | `superincreasing_positive_measure_one_over_94`, `superincreasing_positive_measure_one_over_91_same_base`, `superincreasing_positive_measure_one_over_90` |
| **Shifted `2`-Lacunary Sequences** (`v_{i+1} ≥ 2 v_i`, finite & `n = ∞`) | `δ = 1/81` (ratio-`2` infinite bound; Dubickas 2006); context: `1/64` (broader `|T ∩ (2^j, 2^{j+1}]| ≤ 1` class; Rosenfeld–Shen 2025, Thm. 9 worked example) and `1/(n+1)` (unshifted finite-`n`; Barajas–Serra 2009) | **`δ = (√2 - 1)/4 ≈ 0.103553 > 1/10`** (`8.39×` over ratio-`2` `1/81`, finite & `n = ∞`, all shifts `s_i ∈ ℝ`) | `two_lacunary_shifted_loneliness_infinite`, `two_lacunary_int_shifted_loneliness_finite` |
| **Per-Dyadic-Block `C = 1`** (`∀ j ∈ ℤ, |T ∩ (2^j, 2^{j+1}]| ≤ 1`) | `δ = 1/64 = 0.015625` (unshifted; Rosenfeld–Shen, Mar 2025, Thm. 9 worked example at `C = 1, k = 6`) | **`δ = 3/125 = 0.024`** (`1.536×` improvement, `T ⊆ [t₀, ∞) ⊂ ℝ_{>0}` and `T ⊆ ℤ_{>0}`, **all real shifts `s_v ∈ ℝ`**) | `per_dyadic_block_1_real_shifted_loneliness`, `per_dyadic_block_1_int_shifted_loneliness` |

## Proof Techniques

### 1. Zero-Shave Connected-Component Adjoint Measure Method (`ZeroShaveLacunaryLRC.lean`)
Prior local-obstruction and Lovász Local Lemma arguments for lacunary LRC either round speeds to a dyadic tree (paying a factor of `2` from dyadic rounding plus `3/2` from midpoint partition, yielding `3e` in Rosenfeld 2025 and `8e` in Dubickas 2011 / Czerwiński 2018) or shave `h / v_n` off every connected component at each scale (hitting the `2e` endpoint-shaving barrier).

We eliminate both losses simultaneously:
- **Zero-shave component bound on `[1, T + 1]`**: Representing the cumulative good set `F_s ⊆ [1, T + 1]` after `s` runners as a finite union of pairwise-disjoint closed intervals `L_s`, every surviving component `[a', b']` of `F_{s+1}` either retains a right endpoint `b' = b` from `L_s` or terminates at a newly created cut point `(m - δ - s_s) / v_s ∈ (a, b)`. Injectivity of right endpoints (`(L'.map Prod.snd).Nodup`) bounds `|L_s| ≤ 1 + ∑_{j < s} (v_j T + 3)` without discarding any endpoints, while `volume_Icc_real_bad_le` bounds the measure removed by runner `n` on `F_{n-r+1}` by `2δ · μ(F_{n-r+1}) + (2δ / v_n) · |L_{n-r+1}|`.
- **Backward Pascal-binomial adjoint telescoping (`adjBinom`, `tail_adjoint_telescoping`)**: Defining the alternating delay-binomial sequence
  $$\mu_j = \sum_{m r \le j} (-2\delta)^m \binom{j - m(r - 1)}{m},$$
  Pascal's identity gives `\mu_j - \mu_{j+1} = 2\delta \mu_{j+1-r}` for all `j + 1 ≥ r`, while `\mu_j = 1` for `j < r`. Pairing the zero-shave measure recurrence with `\mu_{k-1-n}` over `n ∈ [m₀, k)` telescopes all intermediate measures `μ(F_s)` with non-negative remainders whenever `\mu_j ≥ 0`, yielding the closed-form existence criterion `exists_positive_shifted_lonely_time_of_tail_adjoint`.
- **Degree-`5` delay polynomial (`delayPoly5`)**: On `[0, 5r)`, `\mu_j` is bracketed between its `4`-term alternating truncation `adjUpper4` and `5`-term truncation `adjLower5` (`adjBinom_sandwich_at_lrc`). Rescaling `r = ⌈(k+1)/α⌉` converges to
  $$P_5(\tau) = -1 + 2(1 - \tau)^2 - \frac{4}{3}(1 - 2\tau)^3 + \frac{2}{3}(1 - 3\tau)^4 - \frac{4}{15}(1 - 4\tau)^5,$$
  which satisfies `P_5(4/19) = 721 / 12380495 > 0` (`c_* = 1/\tau_* ≈ 4.748496 < 19/4 = 4.75 < 2e`). For small and intermediate `k`, pure-integer falling-factorial inequalities (`l5Int15`, `s4Int12`) and binary-power dyadic comparisons cover every `k ≥ 1` at `c = 37/5 = 7.4 < 3e`.

### 2. Halved Endpoint-Shaving Measure Recurrence (`NonDyadicLacunaryMeasure.lean`)
On any interval `[a, b]` of length `L ≥ 2h / v_n`, `volume_Icc_real_bad_le` bounds the `δ`-bad measure of speed `v_n` by `2δ L + 2δ / v_n`, yielding the sharpened non-dyadic recurrence hypothesis `2(δ + h)(1 + 1/(Gh)) ≤ (1/r)(1 - 1/r)^{r-1}` (`non_dyadic_lacunary_good_times_measure_ge`, closed form `non_dyadic_lacunary_closed_form_measure_ge`) in place of the `2(δ + h)(1 + 2/(Gh))` boundary term of Yi–Gill–Kim–Bu (Dec 2026, Proposition 21.2). On strictly superincreasing integer sequences (`G = 2^{r-1}`), evaluating at `r = 16` simultaneously improves both threshold (`1/94 > 1/97`) and measure base (`(15/16)^k > (14/15)^k`), evaluating at `r = 15` improves the threshold to `1/91` at the identical measure base `(14/15)^k`, and evaluating at `r = 13` reaches `1/90` with smaller measure base `(12/13)^k < (14/15)^k`.

### 3. Two-Step Nested-Interval Phase-Separation Engine (`TwoStepPhaseSeparation.lean`, `SuperincreasingAndTwoLacunary.lean`)
When an interval `[a, b]` of length `L` fails to contain a single-runner good subinterval of length `w_{k+1}` for runner `k`, its `v_k`-image must straddle an integer within `[m - δ + v_k w_{k+1}, m + δ - v_k w_{k+1}]`, splitting `[a, b]` into two disjoint good pieces across the forbidden zone of width `2δ / v_k`. If runner `k + 1` simultaneously obstructs both pieces, their integer centers `m₁ < m₂` force `(1 - 2δ) / v_{k+1} + 2 w_{k+2} ≤ L - 2δ / v_k`. Choosing `L` below this two-center threshold guarantees either `1`-step or `2`-step nested closed-interval advancement (`one_or_two_step_advance`), yielding compact-intersection witnesses at `(2√3 - 3)/10` for superincreasing speeds and `(√2 - 1)/4` for `2`-lacunary speeds.

### 4. Base-`8` Multi-Cut Nested Intervals for `C = 1` (`PerDyadicBlockShifted.lean`)
Under the exact per-dyadic-block hypothesis `∀ j ∈ ℤ, |T ∩ (2^j, 2^{j+1}]| ≤ 1` of M. Rosenfeld and A. Shen (`arXiv:2503.20529v1`, Section 7), fixed binary-tree midpoint splitting permits up to `3` bad half-cells per dyadic scale, yielding unshifted `δ = 1/64` (`Theorem 9` worked example at `C = 1, k = 6`, p. 12). Grouping three consecutive dyadic blocks `(2^J, 2^{J+3}]` into a single base-`8` window `[a, b]` of width `(1 + δ) / (4 · 2^J) = (32 / 125) / 2^J` bounds the strictly interior forbidden intervals `(l_m, r_m) ⊂ (a, b)` by at most `1`, `1`, and `2` across the three sub-blocks (at most `5` surviving closed subintervals in total) while keeping total measure loss `< (2 + 1 + 1) δ / 2^J = (12 / 125) / 2^J`, forcing at least one surviving closed good subinterval of width `≥ (4 / 125) / 2^J = (32 / 125) / 2^{J+3}` at every scale across arbitrary real phase shifts.

## Module Overview

- `TruthMines/Results/LonelyRunnerShiftedLacunary/TwoStepPhaseSeparation.lean`: Nested closed-interval intersection lemma, `distInt` characterization, `1`-or-`2`-step phase-separation advancement (`one_or_two_step_advance`, `exists_shifted_lonely_time_of_advancement`).
- `TruthMines/Results/LonelyRunnerShiftedLacunary/SuperincreasingAndTwoLacunary.lean`: Shifted superincreasing gap `(2√3 - 3)/10` (`weakly_superincreasing_shifted_loneliness_infinite`, `weakly_superincreasing_shifted_loneliness_finite`, `superincreasing_int_shifted_loneliness_finite`, `superincreasing_int_shifted_loneliness_infinite`) and shifted `2`-lacunary gap `(√2 - 1)/4` (`two_lacunary_shifted_loneliness_infinite`, `two_lacunary_shifted_loneliness_finite`, `two_lacunary_int_shifted_loneliness_finite`).
- `TruthMines/Results/LonelyRunnerShiftedLacunary/NonDyadicLacunaryMeasure.lean`: Exact `1`-periodic bad-set Lebesgue measure bound (`volume_Icc_real_bad_le`), sharpened non-dyadic `(r, G)`-lacunary measure lower bound (`non_dyadic_lacunary_good_times_measure_ge`, `non_dyadic_lacunary_closed_form_measure_ge`, `non_dyadic_lacunary_shifted_loneliness_infinite`), and superincreasing positive-measure bounds (`superincreasing_positive_measure_one_over_94`, `superincreasing_positive_measure_one_over_91_same_base`, `superincreasing_positive_measure_one_over_90`).
- `TruthMines/Results/LonelyRunnerShiftedLacunary/ZeroShaveLacunaryLRC.lean`: Zero-shave connected-component boundary-loss engine and Pascal-binomial adjoint telescoping (`exists_positive_shifted_lonely_time_of_tail_adjoint`), all-`k ≥ 1` shifted lacunary LRC at `c = 37/5 = 7.4` (`shifted_lacunary_lrc_all_k`), sub-`2e` shifted lacunary LRC (`delayPoly5`, `shifted_lacunary_lrc_above_delayPoly5`, `shifted_lacunary_lrc_sub_two_e` for `c > 19/4 = 4.75`), and shifted tail-lacunary LRC with arbitrary slowest `⌊(k+1)/7⌋` speeds at `c > 5` (`shifted_tail_lacunary_lrc_seventh_prefix`).
- `TruthMines/Results/LonelyRunnerShiftedLacunary/PerDyadicBlockShifted.lean`: Shifted `C = 1` per-dyadic-block bound `δ = 3/125 = 0.024` (`per_dyadic_block_1_real_shifted_loneliness`, `per_dyadic_block_1_int_shifted_loneliness`) for arbitrary real phase shifts `s_v ∈ ℝ` on positive real sets `T ⊆ [t₀, ∞)` (`t₀ > 0`) and positive integer sets `T ⊆ ℤ_{>0}`.

## References

- M. Rosenfeld, *The lonely runner conjecture holds for eight runners*, arXiv:2509.14111v2 (Oct 2025), Section 8, Theorems 8–9 and Corollary 10.
- M. Rosenfeld and A. Shen, *Local obstructions in sequences revisited*, arXiv:2503.20529v1 (Mar 2025), Sections 7–9, Theorems 8–10.
- H. Yi, K. Gill, R. Kim, and B. Bu, *Barely lonely runners: four to seven speeds and short odd relations*, arXiv:2610.40694v3 (Dec 2026), Section 21 (Proposition 21.2, Corollary 21.3(a)) and Appendix A7 (Theorem A7.1).
- S. Czerwiński, *The lonely runner problem for lacunary sequences*, Discrete Math. 341(5) (2018), 1301–1306 (Theorem 4).
- A. Dubickas, *The lonely runner problem for sequences with fast growth*, Glas. Mat. Ser. III 46(66) (2011), 25–30 (Corollary 1.2).
- A. Dubickas, *An approximation by lacunary sequence of vectors*, Combin. Probab. Comput. 17(3) (2008), 339–345; Math. Scand. 99 (2006), 136–146.
- Y. Peres and W. Schlag, *Two Erdős problems on lacunary sequences: chromatic number and Diophantine approximation*, Bull. Lond. Math. Soc. 42(2) (2010), 295–300.
- J. Barajas and O. Serra, *On the chromatic number of circulant graphs*, Discrete Math. 309(18) (2009), 5687–5696.
- R. K. Pandey, *A note on the lonely runner conjecture*, J. Integer Seq. 12 (2009), Article 09.4.6.
- F. Criado and F. Santos, *Counterexamples to the shifted lonely runner conjecture*, arXiv:2603.24784 (2026).

## Result Package Layout

This package follows the `TruthMines/Results/LonelyRunnerShiftedLacunary/` specification/proof split:
[`Statement.lean`](Statement.lean) declares the public `Claim.*` propositions and supporting definitions, and [`Solution.lean`](Solution.lean) proves them with standard Lean kernel axioms only.

- `TruthMines.Results.LonelyRunnerShiftedLacunary.Claim.shifted_lacunary_lrc_all_k` (proved in [`Solution.lean`](Solution.lean) as `TruthMines.Results.LonelyRunnerShiftedLacunary.shifted_lacunary_lrc_all_k`)
- `TruthMines.Results.LonelyRunnerShiftedLacunary.Claim.shifted_lacunary_lrc_sub_two_e` (proved in [`Solution.lean`](Solution.lean) as `TruthMines.Results.LonelyRunnerShiftedLacunary.shifted_lacunary_lrc_sub_two_e`)
- `TruthMines.Results.LonelyRunnerShiftedLacunary.Claim.shifted_lacunary_lrc_above_delayPoly5` (proved in [`Solution.lean`](Solution.lean) as `TruthMines.Results.LonelyRunnerShiftedLacunary.shifted_lacunary_lrc_above_delayPoly5`)
- `TruthMines.Results.LonelyRunnerShiftedLacunary.Claim.shifted_tail_lacunary_lrc_seventh_prefix` (proved in [`Solution.lean`](Solution.lean) as `TruthMines.Results.LonelyRunnerShiftedLacunary.shifted_tail_lacunary_lrc_seventh_prefix`)
- `TruthMines.Results.LonelyRunnerShiftedLacunary.Claim.weakly_superincreasing_shifted_loneliness_infinite` (proved in [`Solution.lean`](Solution.lean) as `TruthMines.Results.LonelyRunnerShiftedLacunary.weakly_superincreasing_shifted_loneliness_infinite`)
- `TruthMines.Results.LonelyRunnerShiftedLacunary.Claim.superincreasing_int_shifted_loneliness_finite` (proved in [`Solution.lean`](Solution.lean) as `TruthMines.Results.LonelyRunnerShiftedLacunary.superincreasing_int_shifted_loneliness_finite`)
- `TruthMines.Results.LonelyRunnerShiftedLacunary.Claim.superincreasing_positive_measure_one_over_94` (proved in [`Solution.lean`](Solution.lean) as `TruthMines.Results.LonelyRunnerShiftedLacunary.superincreasing_positive_measure_one_over_94`)
- `TruthMines.Results.LonelyRunnerShiftedLacunary.Claim.superincreasing_positive_measure_one_over_91_same_base` (proved in [`Solution.lean`](Solution.lean) as `TruthMines.Results.LonelyRunnerShiftedLacunary.superincreasing_positive_measure_one_over_91_same_base`)
- `TruthMines.Results.LonelyRunnerShiftedLacunary.Claim.superincreasing_positive_measure_one_over_90` (proved in [`Solution.lean`](Solution.lean) as `TruthMines.Results.LonelyRunnerShiftedLacunary.superincreasing_positive_measure_one_over_90`)
- `TruthMines.Results.LonelyRunnerShiftedLacunary.Claim.two_lacunary_shifted_loneliness_infinite` (proved in [`Solution.lean`](Solution.lean) as `TruthMines.Results.LonelyRunnerShiftedLacunary.two_lacunary_shifted_loneliness_infinite`)
- `TruthMines.Results.LonelyRunnerShiftedLacunary.Claim.two_lacunary_int_shifted_loneliness_finite` (proved in [`Solution.lean`](Solution.lean) as `TruthMines.Results.LonelyRunnerShiftedLacunary.two_lacunary_int_shifted_loneliness_finite`)
- `TruthMines.Results.LonelyRunnerShiftedLacunary.Claim.per_dyadic_block_1_real_shifted_loneliness` (proved in [`Solution.lean`](Solution.lean) as `TruthMines.Results.LonelyRunnerShiftedLacunary.per_dyadic_block_1_real_shifted_loneliness`)
- `TruthMines.Results.LonelyRunnerShiftedLacunary.Claim.per_dyadic_block_1_int_shifted_loneliness` (proved in [`Solution.lean`](Solution.lean) as `TruthMines.Results.LonelyRunnerShiftedLacunary.per_dyadic_block_1_int_shifted_loneliness`)
