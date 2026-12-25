# Primitive Weird Prime Powers, Hasler's Primitivity Criterion, and Odd Weird Bounds

Pure-kernel Lean 4 formalization (`0 sorry`, `0 native_decide`, standard axioms only) settling
Open Question 6.3 and advancing Open Questions 6.2, 6.4, and 6.6 (Erdős Problem #470) of
Gianluca Amato, Maximilian F. Hasler, Giuseppe Melfi, and Maurizio Parton, *"Primitive abundant
and weird numbers with many prime factors"* (*Journal of Number Theory* 201 (2019), 436–459,
`arXiv:1802.07178`; see also OEIS `A002975`, `A006037`, `A273815`, `A287728`, M. F. Hasler's
2014/2020 OEIS `A002975` conjecture, and Giuseppe Melfi's December 2025 MathOverflow #506281).

## Main Machine-Checked Results

1. **Affirmative Settlement of Open Question 6.3 & Sharp `2^k * p * q^e` Threshold**
   (`LargestPrimeSquareWitnesses.lean`):
   - **Explicit witnesses** whose largest prime factor appears squared:
     - `70385835920384 = 2^10 * 4091 * 4099^2` (`Ω = 13`, `Δ = 47156`),
     - `84607414320367616 = 2^11 * 4273 * 98327^2` (`Ω = 14`, `Δ = 196478`),
     - `97283687501910016 = 2^12 * 9829 * 49157^2` (`Ω = 15`, `Δ = 96678`).
   - **Universal `e ≥ 3` obstruction (`not_isPrimitiveAbundant_two_pow_prime_prime_pow`)**:
     For every `k ≥ 1`, all odd primes `3 ≤ p < q`, and all `e ≥ 3`, `2^k * p * q^e` is never
     primitive abundant (and hence never primitive weird).
   - **Sharp minimality (`sharp_threshold_two_pow_prime_prime_pow`)**:
     Inside `2^k * p * q^e` (`k ≥ 1`, `3 ≤ p < q` primes, `e ≥ 2`), every primitive weird number
     has `e = 2`, `k ≥ 10`, `Ω ≥ 13`, and `n ≥ 70385835920384`.
2. **Repeated-Odd-Prime Jump Obstruction & Partial Settlement of Open Question 6.4 (Hasler's
   OEIS `A002975` Conjecture)** (`HaslerPrimitivityCriterion.lean`):
   - **Jump obstruction (`hasler_counterexample_jump_obstruction`)**: Any non-primitive weird
     counterexample `w` with `w / P⁺(w)` not weird must have an odd prime `3 ≤ r < q = P⁺(w)`
     satisfying `r^2 ∣ w`, `IsWeird (w / r)`, and `q * σ(q^(v_q(w) - 1)) < r * σ(r^(v_r(w) - 1))`.
   - **Arbitrary-`ω` settlement (`hasler_primitivity_iff_of_no_odd_prime_sq_lt_max`)**: Hasler's
     equivalence `IsPrimitiveWeird w ↔ ¬ IsWeird (w / P⁺(w))` holds for every weird number `w`
     having no odd prime square `r^2 ∣ w` with `r < P⁺(w)`.
   - **Closed-form polynomial semiperfectness of `2^k * p^2 * q` & three-prime `b ≤ 2` settlement
     (`hasler_primitivity_iff_two_pow_prime_le_sq_prime_pow`)**: Whenever `2^k * p` is deficient
     and `2^k * p * q` is abundant (`k ≥ 1`, `3 ≤ p < q` primes), `2^k * p^2 * q` is semiperfect via
     an explicit two-branch polynomial identity over `{1, p, q, p^2}`, proving Hasler's conjecture
     for all weird numbers `w = 2^k * p^b * q^c` with `1 ≤ b ≤ 2`.
3. **Pure-Kernel Companion Baseline Bounds for Odd Weird Numbers (Erdős Problem #470)**
   (`OddWeirdFactorBounds.lean`, self-contained machine-checked baseline alongside
   `NoOddWeirdNumberConjecture`, cf. Liddy & Riedl 2018):
   - `odd_not_deficient_three_prime_support`: Any odd non-deficient integer with three distinct
     primes has prime support `{3, 5, 7}`, `{3, 5, 11}`, or `{3, 5, 13}`.
   - `omegaCount_ge_6_of_odd_isWeird`: Every odd weird number satisfies `Ω(n) ≥ 6` (eliminating
     all `Ω ≤ 4` algebraically and proving all `121` odd primitive abundant numbers at `Ω = 5` are
     semiperfect).
   - `card_primeFactors_ge_5_of_odd_squarefree_isWeird` and
     `card_primeFactors_ge_8_of_odd_squarefree_not_3_dvd`: Every odd squarefree weird
     number has `ω(n) ≥ 5`, and `ω(n) ≥ 8` if `3 ∤ n`.

## Module Map

- `DefsAndBinaryBasis.lean`: Core definitions, abundance complementation, super-linear `σ` scaling,
  binary-basis semiperfectness and converse extraction for `2^k * B` (`Odd B`), and two-prime
  non-weirdness.
- `LargestPrimeSquareWitnesses.lean`: Universal `e ≥ 3` obstruction, explicit `Ω = 13, 14, 15`
  witnesses settling Open Question 6.3, and sharp `Ω = 13` / `70385835920384` minimality.
- `HaslerPrimitivityCriterion.lean`: Repeated-odd-prime jump obstruction, arbitrary-`ω` squarefree-below-max
  settlement, polynomial semiperfectness of `2^k * p^2 * q`, and three-prime `b ≤ 2` settlement.
- `OddWeirdFactorBounds.lean`: Odd `Ω ≥ 6` and squarefree `ω ≥ 5` / `ω ≥ 8` (`3 ∤ n`) bounds for
  Erdős Problem #470.
- `Statement.lean` / `Solution.lean`: Formal specification and exact claim proofs for `PrimitiveWeirdLargestPrimeSquaredSettlement`, `TwoPowPrimePrimeCubeObstruction`, and `HaslerWeirdPrimitivityReductionAndThreePrimeSettlement`. (The unproved open frontier definitions `NoOddWeirdNumberConjecture`, `OddPrimeCubePrimitiveWeirdExistence`, and `HaslerGeneralWeirdPrimitivityConjecture` from legacy `Questions.lean` are preserved as prose above.)
