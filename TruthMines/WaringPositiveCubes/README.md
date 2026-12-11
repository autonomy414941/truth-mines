# Waring's Problem for Positive Cubes (`G(3) ≤ 6`, Jacobi's `8042` Conjecture, and `G(3) = 4`)

In 1770, Edward Waring conjectured that every positive integer is a sum of at most nine positive
integer cubes (`g(3) = 9`, proved by Wieferich 1909 and Kempner 1912, with `23` and `239` the sole
nine-cube integers by Dickson 1939). For sufficiently large integers (`G(3)`), Maillet (1895)
observed that integers `N ≡ 4, 5 (mod 9)` are not sums of three signed integer cubes (`G(3) ≥ 4`),
Linnik (1943) proved `G(3) ≤ 7`, and Siksek (2016, `arXiv:1505.00647`) proved Jacobi's 1851
seven-cube observation that every integer `N > 454` is a sum of at most seven positive cubes.
Whether `G(3) ≤ 6`, whether every integer `N > 8042` is a sum of at most six positive cubes
(Jacobi 1851, OEIS A018889), and whether `G(3) = 4` remain famous open problems in additive number
theory (see Maynard, *J. Lond. Math. Soc.* 113 (2026), §4.2).

## Contents

- `Basic.lean`: Formal definitions of `IsSumOfCubes`, `IsSumOfPosCubes`, `IsSumOfAtMostPosCubes`,
  and `IsSumOfSignedCubes`; exact positive/nonnegative cube equivalences
  (`isSumOfCubes_iff_atMostPosCubes`, `isSumOfCubes_iff_pos_range`); Maillet's signed three-cube
  mod-9 obstruction (`not_isSumOfSignedCubes_three_of_mod_nine`) and `waring_g3_lower_bound_four`
  (`G(3) ≥ 4`); multiplicative cube scaling (`isSumOfCubes_mul_cube`); and modular residue-class
  and contiguous Dickson cube-ascent theorems (`dickson_modular_cube_ascent`,
  `dickson_cube_ascent`).
- `PolynomialDigitEngine.lean`: Pure-kernel carry-free base-`B` generating-polynomial evaluator
  `evalCubeBase B K = ∑_{i=0}^K B^(i^3)` with structural binary squaring (`fastPow`), degree
  truncation (`powMod`), and precomputed-square divide-and-conquer digit positivity stacks
  (`PowStack` / `checkStack`, zero `native_decide`). Certifies inside Lean 4's kernel:
  - `not_isSumOfCubes_eight_23_and_239`: `23` and `239` require `9` positive cubes;
  - `siksek_seven_cubes_sharp_threshold_454`: `454` requires `8` cubes, while `[455, 8042]` is
    covered in at most `7` cubes;
  - `not_isSumOfCubes_six_8042` and `isSumOfCubes_six_8043_to_64336`: `8042` requires `7` cubes,
    while every integer in the eightfold scaling base window `[8043, 64336]` (`64336 = 8 × 8042`)
    is a sum of at most `6` positive cubes.
- `ReductionsAndObstructions.lean`:
  - **Strict Non-Weakening Reductions**:
    - `jacobi_six_cubes_iff_not_dvd_cube` and unconditional `jacobi_six_cubes_iff_not_dvd_eight`:
      `JacobiSixCubesConjecture ↔ ∀ u > 8042, ¬(8 ∣ u) → IsSumOfCubes 6 u`.
    - `isCubeSurjectiveMod_prime_of_mod_three_eq_two`, `isCubeSurjectiveMod_mul_of_coprime`, and
      `waring_six_cubes_of_five_cubes_on_multiples`: reduces `G(3) ≤ 6` to five-cube
      representability on multiples of `M = 6 ∏ᵢ pᵢ` (`pᵢ ≡ 2 (mod 3)`) of arbitrarily small
      positive density `1/M` with explicit threshold `N₁ + (M - 1)^3`.
  - **Four Machine-Checked Literature Obstructions**:
    - `symmetric_paired_six_cube_prime_obstruction`: imposing any common factor `m ≥ 2` on three
      pair sums `aⱼ + bⱼ` in `N = ∑_{j=0}^2 (aⱼ^3 + bⱼ^3)` forces `m ∣ N`, excluding every prime
      `N > m`. In Siksek's Lemma 2.1 (`arXiv:1505.00647`, eq. (4)),
      `N = (2t)^3 + ∑ ((r + 1 + xⱼ)^3 + (r - xⱼ)^3)` has odd pair sums `2r + 1` (and
      `N ≡ 8 t^3 (mod 6r + 3)`), so dropping `(2t)^3` forces `2r + 1` (indeed `6r + 3`) to divide
      `N` and excludes primes larger than that modulus; the parity case `m = 2` (excluding odd
      integers) applies specifically to decompositions that require even pair sums `2 ∣ (aⱼ + bⱼ)`.
    - `two_pair_common_sum_quadratic_obstruction`: in the Bertault–Ramaré–Zimmermann / DHL
      equal-sum two-pair identity `4 (N - a₃^3 - b₃^3) = s (2 s^2 + 3 Q)`, every prime
      `q ≡ 3 (mod 4)` dividing `(a₁ - b₁)^2 + (a₂ - b₂)^2` enters to square `q^2`, blocking first
      powers of primes `q ≡ 3 (mod 4)` in `Q`.
    - `deshouillers_seeded_six_cubes_to_227062667137579367113368` and
      `deshouillers_modular_ascent_ceiling_obstruction`: derives from the rounded four- and
      five-cube sub-intervals `DeshouillersPublishedTables` (cf.
      Deshouillers–Hennecart–Landreau, *Math. Comp.* 69 (2000), 421–439, §4 and Table 1, using
      rounded class-0 lower cutoff `400000005`) the nine residue-class five-cube windows
      `[1290741, dhlFiveCubeUpper r]`, six-cube coverage on
      `[1290741, 227062667137579367113368]`, and the exact universal `∀ k : ℕ` single-cube shift
      ceiling relative to those nine `dhlFiveCubeUpper` windows at
      `N_* = 227062667137579367113369 ≡ 1 (mod 9)` (whereas retaining DHL Table 1's sharper last
      class-0 four-cube exception `396953532` reaches `N_*` via single-cube steps
      `N_* - 61007314^3 - 223509^3 = 399576996 ≡ 0 (mod 9)`).
    - `wooley_exceptional_set_counting_obstruction`: exact rational pigeonhole barriers on Wooley's
      4-, 5-, and 6-cube exceptional-set exponents (*Acta Arith.* 170 (2015), `arXiv:1502.01944`)
      at `τ = (2/7)(1/4 - 0.24871567)` and uniformly for all `τ ≤ 1/14`.
- `Questions.lean`: `@[open_question]` frontier registrations (`3` open famous conjectures, `6`
  settled threshold, reduction, and obstruction theorems).
