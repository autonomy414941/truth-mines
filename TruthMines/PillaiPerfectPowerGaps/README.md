# Pillai's Conjecture on Differences of Perfect Powers (`TruthMines.PillaiPerfectPowerGaps`)

Pure-kernel Lean 4 formalization of **Pillai's conjecture** on differences of perfect powers
(`a^x - b^y = c` for `a, b, x, y ≥ 2`, OEIS A001597), its classical conditional reductions from the
`abc` and Weak Hall conjectures, the unconditional quantitative **Polynomial Pillai Theorem** in
characteristic zero, exact nilpotent–cyclotomic classifications of Pillai's `(2^x, 3^y)` equations,
and the universal failure of local-to-global modular congruence obstructions.

## Mathematical Overview

S. S. Pillai (1936, 1945) conjectured that consecutive gaps in the ordered sequence of perfect
powers `4, 8, 9, 16, 25, 27, 32, 36, ...` (`a^x` with `a, x ≥ 2`) tend to infinity—equivalently,
for every fixed integer `c ≥ 1`, the exponential Diophantine equation `b^y + c = a^x` has only
finitely many solutions with `a, b, x, y ≥ 2`. The case `c = 1` is Catalan's conjecture (proved by
Mihăilescu, 2004); finiteness remains open for every `c ≥ 2` (even `c = 2`, where `3^3 - 5^2 = 2`
is conjectured to be the sole solution).

This package establishes five verified results with zero `sorry`, zero `native_decide`, and only
Lean's standard axioms `[propext, Classical.choice, Quot.sound]`:

1. **Non-Weakening Equivalences, Even-Exponent Locus, and Unbounded Multiplicity Across `c`**
   (`TruthMines/PillaiPerfectPowerGaps/Defs.lean`):
   - `pillaiTupleConjecture_iff_powerPairConjecture`,
     `pillaiPowerPairConjecture_iff_gapsTendToInfinity`, and
     `pillaiTupleConjecture_iff_gapsTendToInfinity`: exact three-way equivalence between 4-tuple
     finiteness, perfect-power pair finiteness, and diverging consecutive perfect-power gaps.
   - `exists_prime_exponent_reduction`: every Pillai solution reduces to prime exponents `(p, q)`.
   - `pillai_even_exponents_height_bound` and `pillai_even_exponents_finite`: unconditional
     finiteness of `{ (a, b, x, y) ∈ pillaiTupleSet c | 2 ∣ x ∧ 2 ∣ y }` via `4 * a^x ≤ (c + 1)^2`.
   - `exists_finset_subset_pillaiPowerPairSet_card_eq`: for every `m : ℕ`, `c = 2^(2m + 3)` admits
     at least `m` distinct perfect-power pairs `(M, N)` with `N + c = M`, proving no uniform
     solution-count bound can hold across `c` without excluding `(x, y) = (2, 2)`.

2. **Waldschmidt `abc` and Mohan Nair Weak Hall Conditional Reductions**
   (`TruthMines/PillaiPerfectPowerGaps/WaldschmidtAbcAndNairHallReductions.lean`):
   - `waldschmidt_pillai_gcd_reduction`: full non-coprime `d = gcd(a^x, b^y)` reduction proving
     `natRadical ((b^y / d) * (c / d) * (a^x / d)) * d ≤ a * b * c` (Waldschmidt,
     `arXiv:0908.4031v1`, Section 6.1).
   - `quantitative_pillai_of_abc_one_tenth` and `pillaiTupleConjecture_of_abcAtOneTenth`: a single
     rational-exponent `abc` bound at `ε = 1 / 10` (`C^10 ≤ K * rad(A*B*C)^11`) forces
     `(a^x)^5 ≤ (K * c^11)^6` for all `(x, y) ≠ (2, 2)` and implies `PillaiTupleConjecture`.
   - `nair_cube_square_identity`, `nair_pillai_bound_of_weak_hall`, and
     `pillaiTupleConjecture_of_weakHall_and_fixedExponentFiniteness`: Mohan Nair's (*Quart. J.
     Math. Oxford* 29:483–487, 1978) multiplier identity `Y^2 + c * a^u * b^v = X^3`
     (`u ≤ 4, v ≤ 3`) bounds `a^x ≤ (K_H * c^E)^2` whenever `x, y ≥ 14 * E` under Weak Hall
     `X^3 ≤ K_H * (X^3 - Y^2)^E`, reducing Pillai's conjecture to Schinzel–Tijdeman fixed-exponent
     finiteness.

3. **Sharp GCD-Free Quantitative Polynomial Pillai Theorem**
   (`TruthMines/PillaiPerfectPowerGaps/PolynomialPillaiTheorem.lean`):
   - `polynomial_pillai_coupled_degree_bounds` and `polynomial_pillai_wronskian_inequality`: over
     any field `K` of characteristic zero, every non-constant solution `P^n - Q^m = F ≠ 0`
     (`n, m ≥ 2`) satisfies `(n - 2) * deg P + (m - 2) * deg Q + 2 ≤ 2 * deg F` without assuming
     `gcd(P, Q) = 1`, handling both `W(P^n, Q^m) ≠ 0` and the degenerate logarithmic-derivative
     regime `W(P^n, Q^m) = 0`.
   - `no_nonconstant_polynomial_pillai_for_constant_gap`: impossibility of `P^n - Q^m = C c` for
     every nonzero scalar `c ∈ K` (including Polynomial Catalan).
   - `quantitative_polynomial_pillai_bounds` and `polyPillaiInvariantSet_finite`: explicit bounds
     `n, m ≤ 2 * deg F` and `deg P, deg Q ≤ 3 * deg F` across all `n, m ≥ 2` (sharpening Heintze,
     *Glasnik Mat.* 58:67–74, 2023, `arXiv:2201.10964`).
   - `davenport_extremal_polynomial_pillai_identity` and
     `exists_infinite_polynomial_pillai_pairs_at_two_two`: Davenport's `(X^2 + 2)^3 - (X^3 + 3X)^2
     = 3X^2 + 8` attains simultaneous equality in the Wronskian and degree bounds, while every
     non-constant `F ∈ K[X]` admits infinitely many solution pairs `(P_k, Q_k)` at `(n, m) = (2, 2)`.

4. **Exact `(2^x, 3^y)` Nilpotent–Cyclotomic Sieves and Universal Local Obstruction Failure**
   (`TruthMines/PillaiPerfectPowerGaps/FixedBaseSieveAndLocalBarriers.lean`):
   - Complete positive-integer `↔` classifications of `2^x - 3^y = 1`, `3^y - 2^x = 1`,
     `2^x - 3^y = 5`, `2^x - 3^y = 13`, `2^x - 3^y = 7`, `3^y - 2^x = 11`, and `2^x - 3^y = 23`
     including all three Stroeker–Tijdeman / Pillai (1936/1982) double-collision gaps
     `c ∈ {-1, 5, 13}` using only `2^{k_2}`-nilpotency and a single Fermat/cyclotomic modulus
     `M ∈ {5, 17, 85, 257}`.
   - `exists_arbitrarily_large_pillai_local_solutions`: for every `c ≥ 1`, modulus `M ≥ 1`, and
     threshold `B ≥ 2`, coprime radical splitting `M = M₁ * M₂` relative to `c` and elementary
     pigeonhole periodicity produce `a, b, x, y ≥ B` (`a ≠ b`) with `b^y + c ≡ a^x [MOD M]`,
     proving that no finite family of congruences can obstruct arbitrarily large Pillai solutions.

5. **Frontier Registration** (`TruthMines/PillaiPerfectPowerGaps/Questions.lean`):
   - Registers 5 settled `@[open_question]` declarations and 3 open frontier conjectures
     (`PillaiConjecture`, `PillaiGapTwoUniqueSolutionConjecture`, and
     `PillaiNonQuadraticUniformMultiplicityConjecture`).

## References

- S. S. Pillai, *On $a^x - b^y = c$*, J. Indian Math. Soc. (N.S.) **2** (1936), 119–122;
  *On the equation $2^x - 3^y = 2^X + 3^Y$*, Bull. Calcutta Math. Soc. **37** (1945), 15–20.
- A. Schinzel and R. Tijdeman, *On the equation $y^m = P(x)$*, Acta Arith. **31** (1976), 199–204.
- M. Nair, *A note on the equation $x^3 - y^2 = k$*, Quart. J. Math. Oxford (2) **29** (1978), 483–487.
- R. J. Stroeker and R. Tijdeman, *Diophantine equations*, in *Computational Methods in Number
  Theory, Part II*, Math. Centre Tracts **155** (1982), 321–369.
- M. A. Bennett, *On some exponential equations of S. S. Pillai*, Canad. J. Math. **53** (2001), 867–892.
- M. Waldschmidt, *Perfect Powers: Pillai's works and their developments*, `arXiv:0908.4031v1` (2009).
- S. Heintze, *Pillai's conjecture for polynomials*, Glasnik Mat. **58** (2023), 67–74 (`arXiv:2201.10964`).
- T. Miyazaki and I. Pink, *Number of solutions to a special type of unit equations in two unknowns, III*,
  `arXiv:2403.20037v2` (2024).

## Verification

```bash
LEAN_CONCURRENCY_SLOTS=7 LEAN_MAX_MEMORY_MB=16384 \
  LEAN_PATH=".lake/build/lib/lean" \
  python3 -B tools/verify_lean.py --standalone --jobs 1 \
  --lean-bin /usr/local/bin/lean-mathlib \
  TruthMines/PillaiPerfectPowerGaps

python3 -B tools/check_submission.py --diff fork/main
```
