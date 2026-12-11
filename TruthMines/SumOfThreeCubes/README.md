# The Sum of Three Cubes Problem (`TruthMines/SumOfThreeCubes`)

Pure-kernel Lean 4 formalization advancing the **Sum of Three Cubes Problem** (`x ^ 3 + y ^ 3 + z ^ 3 = k`, Mordell 1953; Heath-Brown 1992; Booker & Sutherland 2021).

## Modules and Main Theorems

- **`Defs.lean`**: Formulates `IsSumOfThreeCubes`, `IsLocallyAdmissibleModNine` (`k % 9 ∉ {4, 5}`), `MordellThreeCubesConjecture`, `HeathBrownInfiniteThreeCubesConjecture`, and `OpenBelowThousandSet = {114, 390, 627, 633, 732, 921, 975}`. Proves the modulo-`9` obstruction (`isLocallyAdmissibleModNine_of_isSumOfThreeCubes`), verifies that all seven remaining open integers below `1000` lie in the critical Mordell-Cassels classes `k % 9 ∈ {3, 6}` (`all_openBelowThousand_mod_nine_three_or_six`), and certifies all three known primitive solutions to `x ^ 3 + y ^ 3 + z ^ 3 = 3` together with Cassels' congruence `x ≡ y ≡ z [ZMOD 9]` (`mordell_three_distinct_solutions`).
- **`BelowOneThousandReduction.lean`**: Pure-kernel verification (with zero `native_decide`) of all `771` solved nonnegative integers `0 ≤ k < 1000` (`1,541` signed integers in `(-1000, 1000)`), including Huisman's `74` and Booker & Sutherland's `33, 42, 165, 579, 795, 906`. Proves:
  - `isSumOfThreeCubes_iff_below_firstOpenThreshold`: complete unconditional resolution for `|k| < 114`, pinpointing `114` as the exact smallest open positive integer.
  - `below_oneThousand_iff_openSeven`: non-weakening equivalence reducing Mordell's conjecture on `|k| < 1000` to `OpenBelowThousandSet`.
- **`RationalAndInfiniteFamilies.lean`**:
  - `infinitely_many_rational_three_cubes`: strengthens Ryley's (1825) and Richmond's (1930) rational three-cubes theorem to **infinite multiplicity** for every `r : ℚ` via Manin's positive-definite degree-nine identity.
  - `infinitely_many_int_three_cubes_cube` & `infinitely_many_int_three_cubes_two_mul_cube`: settles Heath-Brown's infinite-multiplicity conjecture unconditionally on `d ^ 3` and `2 * d ^ 3` for all `d : ℤ` via Mahler's (1936) degree-four and Lehmer's (1956) degree-three identities.
- **`QuadraticFibrationAndModularForcing.lean`**:
  - `isSumOfThreeCubes_iff_cube_or_quadraticFibration`: exact Booker-Sutherland quadratic-discriminant fibration reduction `4 (k - z ^ 3) = d (d ^ 2 + 3 w ^ 2)`.
  - `mod_three_forcing_of_mod_nine_three` & `mod_three_forcing_of_mod_nine_six`: `3`-adic residue and pair-sum forcing on `k % 9 ∈ {3, 6}`.
  - `inert_prime_dvd_both_of_dvd_quadratic_form`: quadratic nonresidue descent at odd primes `p ≡ 2 (mod 3)`.
  - `not_prime_dvd_pair_sum_of_cubic_nonresidue` & `excluded_pair_sum_primes_for_firstOpenCase`: rules out `{3, 7, 13, 31, 37, 43, 67, 73, 79}` from dividing any pair sum `x + y`, `y + z`, or `z + x` in `x ^ 3 + y ^ 3 + z ^ 3 = 114`.
- **`LocalGlobalAndDegreeBarriers.lean`**:
  - `locally_solvable_all_moduli_iff_admissibleModNine` & `no_modular_obstruction_for_openBelowThousand`: proves via finite-field `ZMod p` coset sums, Hensel lifting at `p = 2`, `p = 3` (from modulo `9`), and `p ≥ 5`, and CRT that `x ^ 3 + y ^ 3 + z ^ 3 ≡ k [ZMOD M]` is solvable for **every** `M ≥ 1` iff `k % 9 ∉ {4, 5}`, ruling out all single-modulus or local Hasse obstructions on `OpenBelowThousandSet`.
  - `quadratic_polynomial_family_rigidity`, `no_quadratic_polynomial_family_for_noncube`, & `no_quadratic_polynomial_family_for_openBelowThousand`: proves via `fermatLastTheoremThree` that no non-cube integer admits a nonconstant rational polynomial parameterization of degree `≤ 2`, establishing strict degree optimality of Lehmer's degree-three family.
- **`Questions.lean`**: `@[open_question]` frontier declarations for `#frontier` and `#frontier_json`.
