# Lehmer's Mahler Measure Problem under Coefficient Congruences (`TruthMines.Results.LehmerMahlerCongruenceBounds`)

Pure-kernel Lean 4 formalization directly over Mathlib's canonical `Polynomial.mahlerMeasure`
(`Mathlib.Analysis.Polynomial.MahlerMeasure` and `Mathlib.NumberTheory.MahlerMeasure`) and
Sylvester resultant `Polynomial.resultant` (`Mathlib.RingTheory.Polynomial.Resultant.Basic`),
advancing explicit constants at `r = 2` and `(m, r) ∈ {(7, 3), (7, 6), (9, 8)}`, establishing
constructive Bilu-free two-class infinite families (including `(5, 4, 2)`), and proving
independent-phase single-lift resultant barriers in Piyush Kumar Jha and R. Thangadurai,
[*On Lehmer's Problem*](https://arxiv.org/abs/2610.33631) (`arXiv:2610.33631v1`,
October 24, 2026), building on Peter Borwein, Edward Dobrowolski, and Michael J. Mossinghoff,
[*Lehmer's problem for polynomials with odd coefficients*](https://annals.math.princeton.edu/2007/166-2/p02)
(*Annals of Mathematics* **166** (2007), 347–366).

## Module Overview

1. **`MahlerMeasureAndResultantDivisibility.lean`**:
   Defines `intMahlerMeasure`, `IsLehmerCandidate`, `InSingleResidueClass`, and
   `InAlternatingResidueClass`; proves the Kronecker strict gap `1 < M(P)`, the complex
   maximum-modulus unit-circle growth bound for reciprocal reversals, the single- and
   multi-auxiliary Sylvester resultant–Mahler measure inequalities, modulo-`m` resultant power
   divisibility, and root-of-unity resultant nonvanishing.
2. **`WeightedCyclotomicCofactors.lean`**:
   Develops unit-circle half-angle square-root factorizations, Bernoulli-powered weighted AM-GM
   bounds `((m + 1)^(m + 1)) t^m (1 - t) ≤ m^m`, the general weighted cyclotomic cofactor machine
   `(((m + 1) / 4)^d ≤ M(P)^(r + k))`, real-root intermediate-value Mahler measure lower bounds,
   and universal quadratic candidate elimination (`|a_1| ≥ 3` and `M(P) ≥ |a_1| - 1`).
3. **`SingleClass2AndEvenModuli.lean`**:
   Improves Jha–Thangadurai `Theorem 1.2` for `r = 2` from `(m / 4)^(2 / 3)` (`m ≥ 5`) to
   `((m + 1) / 4)^(4 / 5)` for all `m ≥ 4` (via `d / (d + 1) ≥ 4 / 5` for even `d ≥ 4` and separate
   quadratic elimination at `d = 2`) and, via even-modulus doubling
   `(1 + z^d)(1 + z)(1 - z^d) = (1 + z)(1 - z^(2d))`, upgrades even moduli `m = 2q ≥ 4` to
   `q^(4 / 9)` (via `d / (2d + 1) ≥ 4 / 9` for even `d ≥ 4` and quadratic elimination at `d = 2`;
   `c_{2, 4} ≥ 2^(4 / 9) ≈ 1.360790` vs. `1.024828`, and `c_{2, 6} ≥ 3^(4 / 9) ≈ 1.629448` vs.
   `(3 / 2)^(2 / 3) ≈ 1.310371`).
4. **`TorusPhaseFactorizationAndPairedSuprema.lean`**:
   Establishes exact half-angle phase factorizations on `𝕋² = S¹ × S¹` and four-variable
   sum-of-squares certificates proving the exact paired-lift torus supremum `12 (s - 1)` (with
   attainment at `(z, w) = (1, -1)`) for all `s ≥ 3` (`m = 2s + 1 ≥ 7`), together with the torus
   upper bound `≤ 25 / 2` for `m = 5` and the mod-`3` / mod-`6` product torus upper bound `≤ 9`.
5. **`MissingModulus6AndOddPairedBounds.lean`**:
   Proves the general odd-modulus (`m = 2s + 1 ≥ 7`) disjunctive paired-lift bounds yielding the
   uniform lower bounds `min(2, B)` for `r = 3` and `min(17 / 10, B)` for `r = m - 1`, where
   `B = (m^2 / (12 (s - 1)))^(2 / 5)`. The caps `2` and `17 / 10` are essential (for instance,
   `X^2 + 3X + 1 ∈ 𝒫_{101, 3}` has `M = (3 + √5) / 2 ≈ 2.618 < B ≈ 3.131`), and for `m ≥ 11`
   (e.g., `m = 13, r = 3`, where `B ≈ 1.513 < 1.674`) [Jha–Thangadurai, Theorem 1.2](https://arxiv.org/pdf/2610.33631#page=3)
   is stronger. Checking divisor-modulus and parity reductions as well:
   - At `(m, r) ∈ {(7, 3), (7, 6)}` (`7` prime, mixed parity) and `(m, r) = (9, 8)` (`8 ≡ 2 (mod 3)`,
     mixed parity), neither Borwein–Dobrowolski–Mossinghoff (2007) nor Jha–Thangadurai Lemma 3.1
     applies, so `(49 / 24)^(2 / 5) ≈ 1.330392` at `(7, 3), (7, 6)` and `(9 / 4)^(2 / 5) ≈ 1.383162`
     at `(9, 8)` strictly improve `(7 / 6)^(2 / 3) ≈ 1.108233` and `(3 / 2)^(2 / 3) ≈ 1.310371`.
   - At `(m, r) = (9, 3)`, `(9 / 4)^(2 / 5) ≈ 1.383162` improves only the unreduced `Theorem 1.2`
     display `(3 / 2)^(2 / 3)`, because reduction modulo `3` places `P` in `𝒫_{3, 0}` where
     Jha–Thangadurai Lemma 3.1 already gives `M(P) ≥ √10 / 2 ≈ 1.581139`.
   - At `(m, r) = (6, 5)`, `single_class_5_mod_6_mahler_bound` gives an elementary mod-`3` /
     mod-`6` paired-resultant proof of `2^(2 / 5) ≈ 1.319508`; since every `P ∈ 𝒫_{6, 5}` has all
     odd coefficients, Borwein–Dobrowolski–Mossinghoff (2007, restated as Jha–Thangadurai
     Theorem 2.4) already yields the stronger bound `5^(d / (4(d + 1)))` (`≥ 5^(1 / 5) ≈ 1.37973`
     for `d ≥ 4`, and `M(P) ≥ 4` at `d = 2`).
6. **`AlternatingResidueClassesAndBarriers.lean`**:
   Proves the general even-degree alternating congruence
   `(1 - X^2) P(X) ≡ (1 + A X + E X^2) - X^d (E + A X + X^2) (mod m)`, establishes constructive
   Bilu-free Mahler measure bounds for four infinite two-class families `(m - 1, 2)`, `(1, 2)`,
   `(0, 2)`, and `(m - 1, 1)`, sharpens Jha–Thangadurai's constant
   `c_{5, 4, 2} ≥ (976 / 975)^(1 / 3) ≈ 1.00034176` (`Theorem 1.3` & `Theorem 7.1`) to
   `(3 / 2)^d ≤ M(P)^(d + 3)` (`M(P)^3 ≥ 9 / 4`, i.e. `M(P) ≥ (3 / 2)^(2 / 3) ≈ 1.310371` for
   `d ≥ 6`, `M(P)^7 ≥ 81 / 16` for `d ≥ 4`, and `M(P)^5 ≥ 9 / 4` for all even `d ≥ 2`), and proves
   both the independent-phase coprime single linear-lift sign-torus barrier `≥ m` (`3 ≤ m ≤ 6`) and
   the independent-phase unmultiplied quadratic-lift triangle barrier `≥ 5` at `(5, 4, 2)`.
7. **`Questions.lean`**:
   Registers 4 settled theorems and 2 open frontier conjectures via `@[open_question, search_keys ...]`.

## Verification

- `lake build TruthMines.Results.LehmerMahlerCongruenceBounds.Questions`
- `python3 -E -B -O tools/verify_lean.py --compiled TruthMines/Results/LehmerMahlerCongruenceBounds/*.lean`
