# The Erdős–Straus and Sierpiński–Schinzel Egyptian Fraction Conjectures (1948 / 1956)

This package (`TruthMines.ErdosStrausEgyptianFractions`) formalizes the structural reductions,
unconditional `834 / 840` modular resolutions, and Jacobi-reciprocity covering-system barriers for
the **Erdős–Straus Conjecture** (`4 / n = 1 / x + 1 / y + 1 / z` for all `n ≥ 2`), together with
the **Sierpiński (`5 / n`)** and **Schinzel (`m / n`)** generalized three-unit-fraction conjectures.

## Main Machine-Checked Results

1. **Bilinear Divisor Completion, Prime Reduction, and Unconditional Resolution Outside Mordell's
   Six Mod-`840` Square Classes (`PrimeReductionAndMordellClasses.lean`)**:
   * **Rational equivalence and bilinear completion**: `isErdosStraus_iff_rat` and
     `four_mul_xyz_iff_bilinear_completion` (`4 x y z = n(x y + x z + y z) ↔ n < 4x ∧ nx < (4x - n)y ∧ nx < (4x - n)z ∧ ((4x - n)y - nx)((4x - n)z - nx) = (nx)^2`).
   * **Odd-prime reduction**: `erdosStraus_all_iff_odd_primes`.
   * **Type-I / Type-II parametric identities and Mordell's `840` theorem**: proves
     `isErdosStraus_of_typeOne` (`4 A B ∣ n + A + B`) and `isErdosStraus_of_typeTwo`
     (`4 A B C ∣ (B + C) n + A`), resolves all `834` residue classes modulo `840` outside
     `{1, 121, 169, 289, 361, 529} = {1^2, 11^2, 13^2, 17^2, 19^2, 23^2}` in pure kernel (zero
     `native_decide`), and reduces `ErdosStrausConjecture` non-weakeningly to primes in those six
     square classes (`erdosStraus_all_iff_mordell_six_primes`).

2. **Jacobi-Reciprocity Square Obstructions and Finite Covering-System Impossibility
   (`QuadraticResidueAndCoveringBarriers.lean`, `Questions.lean`)**:
   * **Master Jacobi reciprocity lemma (`jacobiSym_neg_eq_neg_one_of_mul_sq_add_one`)**: whenever
     `D * s^2 + 1 = 4 * M * K` (`M, K ≥ 1`), `D ≡ 3 (mod 4)` and `jacobiSym (-K) D = -1`.
   * **Universal Type-I and Type-II square barriers**: `not_typeOne_dvd_of_sq` proves
     `¬ (4 A B ∣ s^2 + A + B)` for **all** `A, B ≥ 1` and `s : ℕ`; `not_typeTwo_dvd_of_coprime_sq`
     proves `¬ (4 A B C ∣ (B + C) s^2 + A)` whenever `Nat.Coprime s A`.
   * **Finite covering-system impossibility in every Mordell class
     (`infinite_uncovered_squares_in_each_mordell_class`)**: for every
     `r ∈ {1, 121, 169, 289, 361, 529}` and any finite families `L₁, L₂` of Type-I and Type-II
     identities of arbitrarily large moduli, infinitely many integers `n ≡ r (mod 840)` fail every
     identity in `L₁` and `L₂` simultaneously.

## References

* P. Erdős, *On a Diophantine equation*, Mat. Lapok 1 (1950), 192–210.
* R. Obláth, *Sur l'équation diophantienne `4/n = 1/x_1 + 1/x_2 + 1/x_3`*, Math. Z. 52 (1950),
  345–384.
* W. Sierpiński, *Sur les décompositions de nombres rationnels en fractions primaires*, Mathesis 65
  (1956), 16–32.
* L. J. Mordell, *Diophantine Equations*, Academic Press, London, 1969, Chapter 30, pp. 287–290.
* C. Elsholtz and T. Tao, *Counting the number of solutions to the Erdős–Straus equation on unit
  fractions*, Forum of Mathematics, Pi 1 (2013), e3, 1–69 (`https://arxiv.org/abs/1107.1010`).
