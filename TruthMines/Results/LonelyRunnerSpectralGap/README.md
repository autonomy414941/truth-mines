# Fastest-Runner Spectral-Gap Bounds and Odd Signed Relations for the Lonely Runner Problem

Lean 4 formalization of the **Fastest-Runner Spectral-Gap Method** for the Wills–Goddyn Lonely
Runner problem, proving asymmetric weight-elimination theorems, closing both borderline odd
signed-relation gaps (`k = 8, ML(v) ≤ 1/9` and `k = 10, ML(v) ≤ 1/10`) left open by
Yi–Gill–Kim–Bu (`arXiv:2610.40694v3`, Dec 2026), strengthening the odd signed-relation counting
bound across all `k` (including the arXiv-open regime `k ≥ 15`, `16+` runners), and establishing an
all-`k` (`k ≥ 3`) order-`k^{-3}` supercritical surplus in total Riesz weight `W = k tan²(π δ)`
(which translates to a strictly smaller two-sided `Θ(k^{-7/2})` surplus in `δ` itself) together
with the `2^{-k}`-scaled good-times measure lower bound and the lacunary dyadic dissociated upper
bound `(1 - 2 · 2^{-h})^k ≤ exp(-k δ)` ruling out polynomial good-times measure lower bounds.

## Mathematical Overview

For ordered positive integer speeds `0 < v₀ < v₁ < ⋯ < v_{k-1}` (`k = m + 1 ≥ 3`), real-valued
trigonometric minorants supported on the symmetric cube `{-1, 0, 1}^k` encounter a sharp extremal
barrier at `W = ∑_{i < k} tan²(π δ_i) = 1`: Yi–Gill–Kim–Bu (`arXiv:2610.40694v3`, Theorem 1.19(b)
and Proposition 18.1) proved that among real trigonometric polynomials `P ≤ 1_{B_δ}` supported on
`{-1, 0, 1}^k`, the maximum constant term is `2^{-k} max(1 - W, 0)`, vanishing for all `W ≥ 1` (in
particular at the uniform baseline `δ₀(k) = (1/π) arctan(1/√k)` where `k tan²(π δ₀(k)) = 1`).

This package bypasses that symmetric-cube barrier with **zero** extra hypotheses on `v` by
combining two universal arithmetic facts for strictly increasing positive integers:

1. **Fastest-Runner Spectral Gap (`Defs.lean`, `fastest_runner_spectral_gap`)**:
   Every integer combination `∑_{j < m} ε_j v_j + r v_m` with `|ε_j| ≤ 1` and `|r| ≥ m = k - 1`
   is strictly nonzero because `|∑_{j < m} ε_j v_j| ≤ m (v_m - 1) < m v_m ≤ |r| v_m`. Thus high
   harmonics `|r| ≥ k - 1` on the fastest coordinate `x_{k-1}` are automatically orthogonal on
   `[0, 1]` to every `{-1, 0, 1}^{k-1}` polynomial on the slower `k - 1` runners.
2. **Support-`2` Exclusion (`Defs.lean`, `signed_relation_even_card_ge_4`)**:
   For distinct positive speeds without odd signed relations, every nonzero `{-1, 0, 1}`-relation
   has even support of cardinality `|S| ≥ 4`.

## Main Verified Results

* **Theorem A — Fastest-Runner Fejér Weight Elimination and Odd-Relation Count
  (`FejerFastestRunner.lean`, `Questions.lean`)**:
  Using `h_{k, N}(y) = 2 sin²(π y) F_N(k y)` (supported on harmonics `{0, 1} ∪ {r ≥ k - 1}`),
  whenever `v` has no odd signed relation, `δ_j < 1/2` (`j < k - 1`), `δ_{k-1} < 1/k`, and
  `∑_{j < k - 1} tan²(π δ_j) < 1`, the open good-times set `goodTimesOpen v δ` has strictly
  positive Lebesgue measure (`fejer_fastest_runner_weight_elimination`), with explicit finite-`N`
  lower bound `(2^{-k} / N) (1 - 2/N - ∑_{j < k - 1} tan²(π δ_j))` when `δ_{k-1} ≤ 1/(k + 1)`
  (`fejer_asymmetric_good_times_measure`). Contrapositively, when `ML(v) ≤ δ < 1/k` and
  `(k - 1) tan²(π δ) < 1`, the count of odd signed-relation vectors of minimum support `≥ s`
  satisfies `2^s (1 - (k - 1) tan²(π δ)) ≤ (1 + (k - 1) tan²(π δ)) |oddRelationCubeSet v|`
  (`fastest_runner_odd_relation_count_ge`), replacing `k tan²(π δ)` by `(k - 1) tan²(π δ)` across
  all `k ≥ 8` (including the arXiv-open regime `k ≥ 15`).
* **Theorem B — Unconditional Borderline `k ≥ 8` and `k ≥ 10` Odd Signed Relations
  (`FejerFastestRunner.lean`, `Questions.lean`)**:
  * **`k ≥ 8` at LRC threshold `1/(k + 1)` (`lrc_threshold_odd_signed_relation`,
    `short_odd_signed_relation_8_runners`)**: Since `7 tan²(π/9) < 1` (whereas
    `8 tan²(π/9) ≈ 1.0598 > 1`), every `8` positive integer speeds with `ML(v) ≤ 1/9` satisfy an
    odd signed relation of odd support `≤ 7`, extending Yi–Gill–Kim–Bu Theorem 1.14 from `k ≥ 9`
    to all `k ≥ 8`, improving Table 3 at `k = 8` from `|m|₁ ≤ 13` to `|m|₁ ≤ 7` (`±1`
    coefficients), and removing the support-`4` assumption of Corollary 18.4 at `k = 8`.
  * **`k ≥ 10` at barely-lonely threshold `1/k` (`barely_lonely_odd_signed_relation_10_runners`,
    `barely_lonely_odd_signed_relation`)**: At the critical boundary `k = 10, δ = 1/10 = 1/k`
    (where `10 tan²(π/10) ≈ 1.0557 > 1` but `9 tan²(π/10) ≈ 0.9502 < 24/25`), an exact rational
    degree-`11` Markov–Lukács sum-of-squares Chebyshev minorant supported on `{0, 1, 9, 10, 11}`
    proves unconditionally that every `10` positive integer speeds with `ML(v) ≤ 1/10` satisfy an
    odd signed relation of odd support `≤ 9`, extending Yi–Gill–Kim–Bu Corollary 1.16(b) to all
    `k ≥ 10` and removing the support-`4` assumption of Corollary 18.4 at `k = 10`.
* **Theorem C — Supercritical `Θ(k^{-3})` Riesz-Weight Surplus, `Θ(k^{-7/2})` Threshold Surplus,
  and Lacunary Dyadic Measure Separation (`SupercriticalWeightSurplus.lean`, `Questions.lean`)**:
  Using the period-`1/(k - 1)` cubic cosine minorant
  `Q_{k-1}(δ, y) = (tan²(π δ) / (8 (k - 1)²)) (cos(2π(k - 1)y) - cos(2π(k - 1)δ))² (1 - (-1)^{k-1} cos(2π(k - 1)y))`
  on the indicator gap `1_{Ω} - Φ_w` together with `|S| ≥ 4` support exclusion, for every `k ≥ 3`
  and `δ ≤ 1/4` with `(k - 8) tan²(π δ) ≤ 1`,
  `|goodTimesOpen v δ| ≥ 2^{-k} (2 q₀(k - 1, δ) - (k tan²(π δ) - 1))`
  where `2 q₀(k - 1, δ) ≥ tan²(π δ) / (16 (k - 1)²)` (`cubicGap_good_times_measure_bound`).
  This bound includes the exponential Riesz factor `2^{-k}`, giving
  `|goodTimesOpen v δ₀(k)| ≥ 2^{-k} / (16 k (k - 1)²)` at `W = 1` (`baseline_good_times_measure_ge`).
  Setting `δ(k - 1) = weightSurplusLonelinessThreshold (k - 1) = (1/π) arctan √((1 + 1/(16 k (k - 1)²)) / k)`
  yields:
  1. An exact order-`k^{-3}` surplus `k tan²(π δ(k - 1)) - 1 = 1 / (16 k (k - 1)²)` in total Riesz
     weight (`weightSurplus_tan_sq_sub_one`) with positive good-times measure
     (`weightSurplus_good_times_pos`, `weightSurplus_max_loneliness`).
  2. A strictly smaller two-sided order-`k^{-7/2}` surplus in `δ` itself over `δ₀(k)`:
     `1 / (96 π k (k - 1)² √k) ≤ δ(k - 1) - δ₀(k) ≤ 1 / (32 π k (k - 1)² √k)`
     (`weightSurplusLonelinessThreshold_sub_baseline_bounds`), reflecting the Jacobian
     `(d/dW)((1/π) arctan √(W/k))|_{W=1} = √k / (2π(k + 1)) = Θ(k^{-1/2})`.
  3. **Lacunary dyadic obstruction to polynomial good-times measure bounds
     (`isDissociated_dyadicLacunarySpeeds`, `dyadicLacunarySpeeds_goodTimesOpen_measure_le`,
     `exists_dissociated_goodTimesOpen_measure_le_exp`,
     `exists_dissociated_baseline_goodTimesOpen_measure_le_exp`)**: For any `k` and `δ ∈ (0, 1/2]`,
     choosing `h = ⌈log₂(1/δ)⌉` and `v_j = 2^{h j}` yields positive strictly increasing dissociated
     speeds (no signed relations at all) for which every good time must avoid all-zero and all-one
     disjoint `h`-bit blocks, forcing
     `|goodTimesOpen v δ| ≤ (1 - 2 · 2^{-h})^k ≤ (1 - δ)^k ≤ exp(-k δ)` (and at most
     `exp(-√k / (2π))` at `δ₀(k)`). Thus actual good-times Lebesgue measure admits **no**
     polynomial-in-`k` lower bound near `δ asymp 1/√k`.

### Comparison of the Three Scales Against `arXiv:2610.40694v3` and Jung (2026)

| Source (`NoOddSignedRelation v`) | Surplus `ΔW = k tan²(π δ) - 1` | Threshold surplus `Δδ = δ - δ₀(k)` | Measure lower bound at `W = 1` (`δ = δ₀(k)`) |
| --- | --- | --- | --- |
| Symmetric `{-1, 0, 1}^k` minorant (`arXiv:2610.40694v3` Thm 1.17, Prop 18.1) | `0` (sharp barrier at `W = 1`) | `0` | `0` (`2^{-k}(1 - W)` for `W < 1`) |
| Yi–Gill–Kim–Bu (`arXiv:2610.40694v3` Thm 18.2, `c_k - (W - 1)`) | `c_k = Θ(8^{-k} k^{-3k + 3/2})` | `Θ(8^{-k} k^{-3k + 1})` | `c_k = Θ(8^{-k} k^{-3k + 3/2})` |
| Jung (`doi:10.5281/zenodo.24979345`, keeping `2^{-k}(W - 1)`) | `2^k C_k = O(k^{-1/2} (9/32)^k)` | `O(k^{-1} (9/32)^k)` | `C_k = O(k^{-1/2} (9/64)^k)` |
| **This package (`SupercriticalWeightSurplus.lean`, `k ≥ 3`)** | **`1 / (16 k (k - 1)²) = Θ(k^{-3})`** | **`Θ(k^{-7/2})`** | **`2^{-k} / (16 k (k - 1)²)`** (exponential `2^{-k}`) |

In Theorem 18.2 of `arXiv:2610.40694v3`, dropping the `2^{-k}` factor on the penalty `W - 1` makes
the `W = 1` measure lower bound and the permissible `W`-surplus coincide at
`c_k = (h_k / (2k + 1)) sin^{2k-2}(π a_k) = Θ(8^{-k} k^{-3k + 3/2})`. Retaining the exact
`2^{-k}(1 - W)` Riesz constant term via `|S| ≥ 4` support exclusion (`integral_rieszPoly_const_ge`)
and cancelling the `2^{-(k-1)}` factor of `integral_prod_sin_sq_mul_cubicGapPoly` against `2^{-k}`
is what lifts `ΔW` to `Θ(k^{-3})` and `Δδ` to `Θ(k^{-7/2})` while keeping `2^{-k}` in the actual
Lebesgue measure bound—consistent with both our `exp(-k δ)` lacunary dyadic upper bound and
Proposition 21.2 of `arXiv:2610.40694v3` (which gives an exponential measure lower bound
`(1 - 1/r)^k` at fixed small `δ` for lacunary sequences).

## Module Layout

| File | Contents |
| --- | --- |
| [Core: `UnitCircleDistance.lean`](../../Core/Geometry/UnitCircleDistance.lean) | Native `UnitAddCircle` norm (`distInt`) and common distance identities |
| `Defs.lean` | `goodTimesOpen`, `MaxLonelinessAtMost`, `IsOddSignedRelation`, `NoOddSignedRelation`, `IsDissociated`, `fastest_runner_spectral_gap`, `signed_relation_even_card_ge_4` |
| `TrigIntegrals.lean` | `[0, 1]` cosine orthogonality, Lebesgue measure bridge, real-cosine product formula on `Fin m → Fin 3`, `rieszPoly_eq_sum_cos`, and master `integral_asymmetricMinorant_ge` |
| `SupercriticalWeightSurplus.lean` | `cubicGapPoly`, `cubicGap_good_times_measure_bound` (with `2^{-k}`), `weightSurplus_tan_sq_sub_one` (`Θ(k^{-3})`), `weightSurplusLonelinessThreshold_sub_baseline_bounds` (`Θ(k^{-7/2})`), and `dyadicLacunarySpeeds` (`(1 - 2 · 2^{-h})^k ≤ exp(-k δ)`) |
| `FejerFastestRunner.lean` | Fejér kernel identity, `fejer_fastest_runner_weight_elimination`, `lrc_threshold_odd_signed_relation` (`k ≥ 8`), `fastest_runner_odd_relation_count_ge`, and `barely_lonely_odd_signed_relation` (`k ≥ 10` via exact rational SOS) |
| `Questions.lean` | Summary theorems and open frontier declarations (`k ≥ 15` LRC, uniform dissociated loneliness floor [Question 21.1], distinct-pair sum-free `k ≥ 8` barely-lonely conjecture [Conjecture 1.20]) |

## Frontier Boundary Notes

* **Lonely Runner threshold (`15 ≤ k`, `16+` total runners)**: ArXiv preprints reach `15` total
  runners (`k ≤ 14` moving speeds, Allikvere `arXiv:2609.02604v2`). Cases `16`–`19` total runners
  (`15 ≤ k ≤ 18`) currently rest on unrefereed Zenodo computer-assisted preprints: Allikvere
  (`doi:10.5281/zenodo.23304361`, `16` runners), Toner (`doi:10.5281/zenodo.23552885`, `17`
  runners assuming `≤ 16`), and Silver (`doi:10.5281/zenodo.24641893`,
  `doi:10.5281/zenodo.24822931`), whose accompanying Lean 4 repository provides unconditional Lean
  theorems through `8` runners and a parameterized assembly with explicit finite-cover and
  reduced-basis hypotheses above `8` runners.
* **Dissociated vs. odd-relation-free speeds**: Question 21.1 of Yi–Gill–Kim–Bu
  (`arXiv:2610.40694v3`) asks whether `inf {ML(V) : V dissociated} > 0` (and likewise for sets
  without odd signed relations). Proposition 21.2 and Corollary 21.3 answer affirmatively with
  exponential good-times measure `(1 - 1/r)^k` for lacunary / bounded-dyadic-density sets (giving
  `ML(V) ≥ 1/97` for superincreasing sets, whereas Proposition 1.18 constructs superincreasing
  dissociated sets `V_{k-3}` with `ML(V_{k-3}) = (2^{k-3} + 1)/(5 · 2^{k-3} + 1) → 1/5` and
  Table 4 reaches `< 3579/19421` for `k ≥ 15`). Proposition 21.4 and Corollary 21.5, as well as
  Theorems A and C above, hold under the weaker hypothesis `NoOddSignedRelation v`.

## References

* J. M. Wills (1967), *Zwei Sätze über inhomogene diophantische Approximation von
  Irrationalzahlen*, Monatshefte für Mathematik 71, 263–269; L. Goddyn (1998).
* W. Bienia, L. Goddyn, P. Gvozdjak, A. Sebő, and M. Tarsi (1998), *Flows, view obstructions, and
  the lonely runner problem*, J. Combin. Theory Ser. B 72, 1–9; T. Bohman, R. Holzman, and
  D. Kleitman (2001); J. Renault (2004); J. Barajas and O. Serra (2008); M. Rosenfeld (2025),
  `arXiv:2509.14111`.
* B. Bedert (2025), *Riesz products and the Lonely Runner Conjecture: A wider gap of loneliness*,
  `arXiv:2511.16636`.
* T. Sungkawichai and T. Trakulthongchai (2026), *Eleven, twelve, and thirteen lonely runners*,
  `arXiv:2604.23906v3`; M. Beck and S. Everett (2026), *Lonely Runner Relations*,
  `arXiv:2609.06259`; J. Allikvere (2026), *Fourteen and fifteen lonely runners*,
  `arXiv:2609.02604v2`, and unrefereed Zenodo preprint *Sixteen lonely runners*,
  `doi:10.5281/zenodo.23304361`; Toner (2026), unrefereed Zenodo preprint for `17` lonely runners
  assuming `≤ 16`, `doi:10.5281/zenodo.23552885`; X. Hu and Y. Jing (2026), *Near optimal gap in
  the Lonely Runner Conjecture*, `arXiv:2610.23790`.
* D. H. Silver (2026), unrefereed Zenodo preprints *Unconditional computer-assisted proofs and
  Lean 4 verification of the lonely runner conjecture up to 18 runners*,
  `doi:10.5281/zenodo.24641893`, and *The lonely runner conjecture for 19 runners and
  unconditional Lean 4 companion theorems*, `doi:10.5281/zenodo.24822931` (unconditional Lean 4
  theorems through `8` runners; parameterized assembly with explicit finite-cover and reduced-basis
  hypotheses for `9`–`19` runners).
* H. Yi, K. Gill, R. Kim, and B. Bu (2026), *Barely lonely runners: four to seven speeds and
  short odd relations*, `arXiv:2610.40694v3` (https://arxiv.org/abs/2610.40694); V. Bonfioli
  (2026), *Seven speeds with loneliness at most 1/8: a Lean 4 proof of the classification*,
  `doi:10.5281/zenodo.24991827`.
* H. C. Jung (2026), *Good times for integer runners without odd signed relations*,
  `doi:10.5281/zenodo.24979345`.

## Result Package Layout

This package follows the `TruthMines/Results/LonelyRunnerSpectralGap/` specification/proof split:
[`Statement.lean`](Statement.lean) declares the public `Claim.*` propositions and supporting definitions, and [`Solution.lean`](Solution.lean) proves them with standard Lean kernel axioms only.

- `TruthMines.Results.LonelyRunnerSpectralGap.Claim.fastestRunnerFejerWeightElimination` (proved in [`Solution.lean`](Solution.lean) as `TruthMines.Results.LonelyRunnerSpectralGap.fastestRunnerFejerWeightElimination`)
- `TruthMines.Results.LonelyRunnerSpectralGap.Claim.borderline8And10RunnerOddSignedRelations` (proved in [`Solution.lean`](Solution.lean) as `TruthMines.Results.LonelyRunnerSpectralGap.borderline8And10RunnerOddSignedRelations`)
- `TruthMines.Results.LonelyRunnerSpectralGap.Claim.supercriticalWeightSurplusWithoutOddRelations` (proved in [`Solution.lean`](Solution.lean) as `TruthMines.Results.LonelyRunnerSpectralGap.supercriticalWeightSurplusWithoutOddRelations`)
