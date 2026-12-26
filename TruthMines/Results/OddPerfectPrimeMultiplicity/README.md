# OddPerfectPrimeMultiplicity

Pure-kernel Lean 4 formalization of new linear lower bounds on the total prime factor count
`Ω(N) = ArithmeticFunction.cardFactors N` in terms of the distinct prime factor count
`ω(N) = ArithmeticFunction.cardDistinctFactors N` for any odd perfect number `N`
(`Odd N ∧ ArithmeticFunction.sigma 1 N = 2 * N`), strictly improving the best published linear
slopes and constant terms due to Graeme Clayton and Cody S. Hansen (*Integers* 23 (2023), #A79,
`arXiv:2303.11974`; see also Hansen, BYU MS Thesis, April 2025).

## Main Results

Let `N` be an odd perfect number (`IsOddPerfect N`), with `ω(N)` distinct prime factors and `Ω(N)`
prime factors counted with multiplicity.

| Regime | Prior Best Bound (Clayton–Hansen 2023) | New Kernel-Verified Bound | Lean Theorem |
| :--- | :--- | :--- | :--- |
| All odd perfect `N` | `(99 / 37) ω(N) - 187 / 37 ≤ Ω(N)` (`slope ≈ 2.67568`) | **`(51 / 19) ω(N) - 96 / 19 ≤ Ω(N)`** (`51 ω(N) ≤ 19 Ω(N) + 96`, `slope ≈ 2.68421`) | `odd_perfect_multiplicity_bound` |
| `3 ∤ N` | `(51 / 19) ω(N) - 46 / 19 ≤ Ω(N)` (`slope ≈ 2.68421`) | **`(78 / 29) ω(N) - 69 / 29 ≤ Ω(N)`** (`78 ω(N) ≤ 29 Ω(N) + 69`, `slope ≈ 2.68966`) | `odd_perfect_not_dvd_three_multiplicity_bound` |
| All odd perfect `N`, Euler exponent `e₀ > 1` (`e₀ ≥ 5`) | — | **`51 ω(N) ≤ 19 Ω(N) + 37`** | `odd_perfect_nonunit_euler_bound` |
| `3 ∤ N`, Euler exponent `e₀ > 1` (`e₀ ≥ 5`) | — | **`78 ω(N) + 21 ≤ 29 Ω(N)`** | `odd_perfect_not_dvd_three_nonunit_euler_bound` |

Both main bounds strictly improve Clayton and Hansen's bounds for **every** `ω(N) ≥ 0`:
`51 / 19 > 99 / 37` while `96 / 19 < 187 / 37` (`odd_perfect_strictly_improves_clayton_hansen`),
and `78 / 29 > 51 / 19` while `69 / 29 < 46 / 19`
(`odd_perfect_not_dvd_three_strictly_improves_clayton_hansen`).

## Mathematical Innovations

Prior linear bounds on `Ω(N)` in terms of `ω(N)`—Ochem and Rao (*Math. Comp.* 83 (2014),
`(18 / 7) ω - 31 / 7`), Zelinsky (*Integers* 18 (2018), #A48; *Integers* 21 (2021), #A76,
`(302 / 113) ω - 386 / 113`, `(29 / 11) ω - 20 / 11` for `3 ∤ N`), and Clayton and Hansen
(*Integers* 23 (2023), #A79, `(99 / 37) ω - 187 / 37`, `(51 / 19) ω - 46 / 19` for `3 ∤ N`)—hit a
structural bottleneck when primes `p` of exponent `2` in `N` have `σ₁(p²) = Φ₃(p) = p² + p + 1`
factoring entirely inside `W₁ = A ∪ B`, where `A = Φ₃(S₁)` and `B = Φ₃(S₂,₁) / 3`:

1. **Refined Multiplicity Reserve on `W₁ = A ∪ B`**: instead of pooling `W₁ ∩ (T ∪ {p₀})` into a
   single `≥ 4` exponent inequality, we partition `T` and `{p₀}` across `A`, `B`, and `(T ∪ {p₀}) \ W₁`,
   tracking the residual exponent capacity `4 |B ∩ S| + g_B + e_B - |B ∩ T| - |B ∩ {p₀}|` left over
   after accounting for the primary `S₂,₁` preimages. Alone, this raises the `3 ∤ N` bound directly
   from `51 / 19` to **`78 / 29`**.
2. **All-`W₁` `(B, B, A)` Classification for `S₃,₂`** (`sThreeTwo_all_wOne_classification`): using
   unique factorization in the Eisenstein integers `ℤ[ζ₆]` (`EisensteinInt`), we prove without
   `sorry` or `native_decide` that `Φ₃(p)` for an odd prime `p ∈ S₃,₂` can never factor as `(A, A, A)`
   (`no_triple_cyclotomic_odd_primes`, formalizing Hansen–Nielsen *Integers* 22 (2022), #A71,
   Proposition 4.3), `(A, A, B)` (`no_two_direct_one_scaled_cyclotomic`), or `(B, B, B)`
   (`no_three_scaled_cyclotomic`). Every `p ∈ S₃,₂` whose prime factors all lie in `W₁` must
   therefore have the `(B, B, A)` pattern and consume two multiplicity slots from `B`.
3. **Universal `(S₂,₂, S₃,₁)` Linked-Prime Collision Identity and `W₁ × W₁` Exclusion**
   (`sTwoTwo_sThreeOne_collision_identity`, `no_three_mul_wOne_pair`): whenever `p ∈ S₂,₂`
   (`Φ₃(p) = q₁ c`, `q₁ < c`) and `p' ∈ S₃,₁` (`Φ₃(p') = 3 q₂ c`, `q₂ ≤ c`) share their larger
   prime factor `c`, parity and mod-`3` bounds force `p' + p + 1 = c` unconditionally, yielding
   `q₁ + 2 ≤ p` and the exact cyclotomic identity
   `Φ₃(p - q₁) = 3 q₁ q₂`.
   Combined with three Eisenstein Diophantine exclusions—`no_three_mul_double_cyclotomic_ge_five`
   (`(A, A)`), `no_three_mul_direct_scaled_cyclotomic` (`(A, B)` and `(B, A)`), and
   `no_three_mul_two_scaled_cyclotomic` (`(B, B)`)—no `p ∈ S₂,₂^W` and `p' ∈ S₃,₁^W` can share
   their linked prime, unlocking the tightened fiber bound
   `2 |S₁| + 2 |S₂,₁| + 2 |S₂,₂^W| + |S₂,₂^N| + |S₃,₁^W| ≤ 2 |T| + 2 |S_{1 mod 3}| + 2`
   and lifting the general unconditional slope to **`51 / 19`**.

## Module Map

- `TruthMines/Results/OddPerfectPrimeMultiplicity/EisensteinCyclotomic.lean`: Standalone `ℤ[ζ₆]` Euclidean
  domain arithmetic (`EisensteinInt.exists_div_mod`, Bézout/Euclid lemma `prime_norm_dvd_mul`,
  prime-norm peeling, Hansen–Nielsen Lemma 2.1 `linear_coeff_of_unit_mul`), `q = 3 ∨ q ≡ 1 (mod 3)`
  for prime divisors of `Φ₃(n)`, and the six core Diophantine exclusions.
- `TruthMines/Results/OddPerfectPrimeMultiplicity/LinkingAndCollisions.lean`: Mixed `(A, B)` Eisenstein
  exclusions, Euler's Odd Perfect Number Theorem (`euler_odd_perfect_form`), exact prime-exponent
  conservation (`oddPerfect_factorization_eq_sum`), `Real.sqrt`-free linking and semi-linking
  disjointness theorems, the universal `(S₂,₂, S₃,₁)` collision identity, and the `(B, B, A)`
  classification on `S₃,₂`.
- `TruthMines/Results/OddPerfectPrimeMultiplicity/MultiplicityBounds.lean`: Canonical `minFac` factor
  selectors, fiber-sum linking inequalities, weighted multiplicity-reserve bounds, and the main
  `ℕ` and `ℚ` theorems (`51 / 19` general, `78 / 29` for `3 ∤ N`, and `e₀ > 1` corollaries).
- `TruthMines/Results/OddPerfectPrimeMultiplicity/Questions.lean`: `#frontier` registrations of
  `OddPerfectNumberConjecture` (open) and `OddPerfectLinearMultiplicityBounds` (settled).

## Verification

```sh
python3 -B tools/verify_lean.py --standalone --jobs 1 \
  TruthMines/Results/OddPerfectPrimeMultiplicity/EisensteinCyclotomic.lean \
  TruthMines/Results/OddPerfectPrimeMultiplicity/LinkingAndCollisions.lean \
  TruthMines/Results/OddPerfectPrimeMultiplicity/MultiplicityBounds.lean \
  TruthMines/Results/OddPerfectPrimeMultiplicity/Questions.lean
python3 -B tools/check_submission.py TruthMines/Results/OddPerfectPrimeMultiplicity
```
