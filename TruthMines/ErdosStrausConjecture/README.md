# Erdős–Straus Conjecture (`TruthMines.ErdosStrausConjecture`)

Pure-kernel Lean 4 formalization of exact non-weakening reductions, structural prime partitions, finite-cover obstructions, and height/finiteness theorems for the Erdős–Straus conjecture (`4/n = 1/x + 1/y + 1/z`) and the Sierpiński conjecture (`5/n = 1/x + 1/y + 1/z`).

## Modules

1. `Defs.lean`
   - Cleared-denominator Egyptian fraction predicates `HasEgyptianThreeRep` and `HasEgyptianTwoRep` with exact rational equivalences (`hasEgyptianThreeRep_iff_rat`, `hasEgyptianTwoRep_iff_rat`).
   - `ErdosStrausAt`, `SierpinskiAt`, `IsMordellExceptionalModEightForty` (`{1, 121, 169, 289, 361, 529}`), and `TypeOneWitness` / `TypeTwoWitness`.
   - Scaling and divisor-lifting theorems (`hasEgyptianThreeRep_mul_left`, `hasEgyptianThreeRep_of_dvd`) plus base cases (`2, 3, 5, 7`).

2. `MordellReductionAndPrimePartition.lean`
   - Explicit polynomial witnesses covering every residue class outside Mordell's six quadratic-residue classes modulo `840` (`erdosStrausAt_of_not_mordellExceptional`).
   - Complete non-weakening equivalence `erdosStraus_iff_prime_mordell_classes`.
   - `prime_egyptian_exact_partition`: for prime `p ≥ 5` and ordered `0 < x ≤ y ≤ z`, proves `p ∤ x`, `p ∣ z`, `p^2 ∤ x, y, z`, `p < 4 * x ≤ 3 * p`, disjoint Type I vs Type II dichotomy, and `4 * x < 2 * p` in Type II.
   - Unified divisor-of-`x^2` bijective characterization for both Type I (`typeOne_iff_divisor_sq`) and Type II (`typeTwo_iff_divisor_sq`) via automatic coprimality `coprime_four_mul_sub_prime_of_not_dvd`.

3. `FiniteCoverImpossibilityAndQuadraticObstructions.lean`
   - `no_rep_for_prime_divisor_of_shift` and `no_rep_for_shift_three_when_divisors_mod_three_eq_one`: odd-prime and modulo-`3` obstructions to fixed-`x` Type I and Type II representations.
   - `wang_modulus_has_three_mod_four_prime_factor`: every Type II witness modulus `4 * a * c * d - 1` (`a, c, d ≥ 1`) has a prime factor `q ≡ 3 (mod 4)`.
   - `crt_simultaneous_escape_mod_eightForty` and `infinite_progression_avoids_finite_prime_obstructions`: CRT construction of an infinite arithmetic progression `R + M * k ≡ 1 (mod 840)` simultaneously hitting arbitrary target residues modulo any finite list of distinct primes `q ≥ 11`.

4. `HeightAndTwoTermReduction.lean`
   - `hasEgyptianThreeRep_iff_twoTerm_remainder`: exact two-term reduction `n < k * x ∧ HasEgyptianTwoRep (k * x - n) (n * x)`.
   - `hasEgyptianTwoRep_iff_coprime_divisors`: Rav's exact coprime-divisor characterization (`b = t * u * v` with `Nat.Coprime u v` and `a ∣ t * (u + v)`).
   - `egyptian_three_height_bounds` and `egyptian_three_finite_solutions`: sharp polynomial height bounds on `(x, y, z)` and finiteness of ordered solutions for every `k, n ≥ 1`.

5. `Questions.lean`
   - Registers the open conjectures `ErdosStrausConjecture` and `SierpinskiFiveNumeratorConjecture`, together with the settled structural theorems `ErdosStrausMordellPrimeReduction`, `ErdosStrausPrimeTypeOneOrTypeTwo`, `ErdosStrausInfiniteEscapeProgression`, and `EgyptianThreeFiniteSolutionSet`.

## Verification

All modules are verified in pure-kernel Lean 4 (`-DwarningAsError=true -DautoImplicit=false`) with zero `sorry`, zero `native_decide`, and standard axioms `[propext, Classical.choice, Quot.sound]` only.
