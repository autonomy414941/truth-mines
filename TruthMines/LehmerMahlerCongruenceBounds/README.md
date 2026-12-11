# Lehmer's Mahler Measure Problem under Coefficient Congruences (`TruthMines.LehmerMahlerCongruenceBounds`)

Pure-kernel Lean 4 formalization directly over Mathlib's canonical `Polynomial.mahlerMeasure`
(`Mathlib.Analysis.Polynomial.MahlerMeasure` and `Mathlib.NumberTheory.MahlerMeasure`) and
Sylvester resultant `Polynomial.resultant` (`Mathlib.RingTheory.Polynomial.Resultant.Basic`),
advancing explicit constants, resolving the omitted modulus `m = 6`, establishing Bilu-free
two-class infinite families, and proving single-lift resultant barriers in Piyush Kumar Jha and
R. Thangadurai, [*On Lehmer's Problem*](https://arxiv.org/abs/2610.33631) (`arXiv:2610.33631v1`,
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
3. **`SingleClassTwoAndEvenModuli.lean`**:
   Sharpens Jha–Thangadurai `Theorem 1.2` for `r = 2` from `(m / 4)^(2 / 3)` (`m ≥ 5`) to
   `((m + 1) / 4)^(4 / 5)` for all `m ≥ 4` and, via even-modulus doubling
   `(1 + z^d)(1 + z)(1 - z^d) = (1 + z)(1 - z^(2d))`, upgrades even moduli `m = 2q ≥ 4` to
   `q^(4 / 9)` (`c_{2, 4} ≥ 2^(4 / 9) ≈ 1.360790` vs. `1.024828`, and
   `c_{2, 6} ≥ 3^(4 / 9) ≈ 1.629448` vs. `(3 / 2)^(2 / 3) ≈ 1.310371`).
4. **`TorusPhaseFactorizationAndPairedSuprema.lean`**:
   Establishes exact half-angle phase factorizations on `𝕋² = S¹ × S¹` and four-variable
   sum-of-squares certificates proving the paired-lift torus suprema `12 (s - 1)` for all `s ≥ 3`
   (`m = 2s + 1 ≥ 7`), `25 / 2` for `m = 5`, and `18` (`6^2 / 18 = 2`) for the omitted modulus `m = 6`.
5. **`MissingModulusSixAndOddPairedBounds.lean`**:
   Resolves the omitted modulus `m = 6` in Jha–Thangadurai `Theorem 1.2` for `r = 5`
   (`c_{5, 6} ≥ 2^(2 / 5) ≈ 1.319508`, improving the mod-`2` fallback `(5 / 4)^(1 / 3) ≈ 1.077217`)
   and upgrades odd moduli `m = 2s + 1 ≥ 7` for `r = 3` and `r = m - 1` from
   `min{2, (m / 6)^(2 / 3)}` and `min{ρ, (m / 6)^(2 / 3)}` to paired-lift bounds scaling as
   `(m^2 / (12 (s - 1)))^(2 / 5)` (yielding `c_{3, 7}, c_{6, 7} ≥ (49 / 24)^(2 / 5) ≈ 1.330363` vs.
   `(7 / 6)^(2 / 3) ≈ 1.108233`, and `c_{3, 9}, c_{8, 9} ≥ (9 / 4)^(2 / 5) ≈ 1.383162` vs.
   `(3 / 2)^(2 / 3) ≈ 1.310371`).
6. **`AlternatingResidueClassesAndBarriers.lean`**:
   Proves the general even-degree alternating congruence
   `(1 - X^2) P(X) ≡ (1 + A X + E X^2) - X^d (E + A X + X^2) (mod m)`, establishes constructive
   Bilu-free Mahler measure bounds for four infinite two-class families `(m - 1, 2)`, `(1, 2)`,
   `(0, 2)`, and `(m - 1, 1)`, sharpens Jha–Thangadurai's flagship constant
   `c_{5, 4, 2} ≥ (976 / 975)^(1 / 3) ≈ 1.00034176` (`Theorem 1.3` & `Theorem 7.1`) to
   `(3 / 2)^d ≤ M(P)^(d + 3)` (`M(P)^3 ≥ 9 / 4`, i.e. `M(P) ≥ (3 / 2)^(2 / 3) ≈ 1.310371` for
   `d ≥ 6`, `M(P)^7 ≥ 81 / 16` for `d ≥ 4`, and `M(P)^5 ≥ 9 / 4` for all even `d ≥ 2`), and proves
   both the coprime single linear-lift torus barrier `≥ m` (`3 ≤ m ≤ 6`) and the unmultiplied
   quadratic-lift three-point barrier `≥ 5` at `(5, 4, 2)`.
7. **`Questions.lean`**:
   Registers 4 settled theorems and 4 open frontier questions via `@[open_question, search_keys ...]`.
