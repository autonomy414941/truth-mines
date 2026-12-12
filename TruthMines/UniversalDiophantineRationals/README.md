# Universal Diophantine Definition of $\mathbb{Z}$ in $\mathbb{Q}$ with 5 Quantifiers

This directory contains a pure-kernel Lean 4 formalization proving that $\mathbb{Q} \setminus \mathbb{Z}$ is Diophantine over $\mathbb{Q}$ with **$5$ unknowns**—equivalently, that $\mathbb{Z}$ is **$\forall_5$-definable** in $\mathbb{Q}$ by a single explicit six-variable integer polynomial $F \in \mathbb{Z}[X, Y_1, Y_2, Y_3, Y_4, Y_5]$:

$$\forall x \in \mathbb{Q},\quad x \notin \mathbb{Z} \iff \exists y_1, y_2, y_3, y_4, y_5 \in \mathbb{Q},\; F(x, y_1, y_2, y_3, y_4, y_5) = 0.$$

This improves Zhi-Wei Sun's July 30, 2026 world record of **$7$ unknowns** (`arXiv:2607.28606`) and Nicolas Daans's 2024 record of **$10$ unknowns** (*J. London Math. Soc.* **109**(2) (2024), e12864; `arXiv:2301.02107v2`), narrowing Daans's **Question 5.7** (the minimum number $m$ of universal quantifiers required to define $\mathbb{Z}$ in $\mathbb{Q}$) from $2 \le m \le 7$ to **$2 \le m \le 5$**.

## Main Formalized Results

1. **Quaternion Trace-Sum Integrality & Odd-Place Hilbert Reciprocity (`QuaternionTraceAndHilbertReciprocity.lean`)**:
   - **Odd-Prime Ramification Guarantee (`exists_odd_ramified_prime_of_dyadic_five_and_even_val`)**: Whenever $A \in 5 + 8\mathbb{Z}_{(2)}$ (`IsDyadicFiveModEight A`) and $b \in \mathbb{Q}^\times$ has even $2$-adic valuation (`HasEvenDyadicVal b`), the quaternion algebra $(A, 2b)_{\mathbb{Q}}$ splits at $\infty$ and $\mathbb{Q}_2$ ($(5, 2)_{\mathbb{Q}_2} = -1$) and therefore ramifies at an odd prime $w$ (`IsLocallyRamifiedOdd w A (2 * b)`), proved explicitly via Gauss quadratic reciprocity (`jacobi_product_five_mod_eight_eq_neg_one`).
   - **Fixed-Parameter Quaternion Trace Collapse (`integral_at_ramified_odd_of_tau_zero`, `integral_at_ramified_odd_of_tau_param`, `integral_at_ramified_odd_of_tau_four`)**: Eliminates two existential unknowns directly at the quaternion-norm level by proving $w$-adic integrality `IsLocalInt w c` at every odd ramified prime $w$ of $(A, B)_{\mathbb{Q}}$ across three fixed rational trace specializations:
     - $\tau = 0$: $c^2 - A y^2 - 16 B (r^2 - A s^2) = 16$;
     - $\tau = \frac{2a}{1 + 4a^2}$ (for $A = 1 + 4a^2$): $c^2 - A y^2 - 16 A B (r^2 - A s^2) = 16 A$;
     - $\tau = 4$ (for $1 - 16 A \neq 0$): $(1 - 16 A)(c^2 - A y^2) - 16 B (r^2 - A s^2) = 16$.

2. **Universal Dyadic-Safe Rational Parameterizations & Finite-Field Character Sums (`DyadicParametersAndTargetWitnesses.lean`)**:
   - Defines four rational parameter families `AFirstParam`, `ASecondParam`, `AThirdParam`, and `DLFourthParam` together with the dehomogenized conic family `dehomogB DL s = s^2 + s + (1 - DL) / 4`.
   - Proves that `IsDyadicFiveModEight` holds **for all $t \in \mathbb{Q}$** across every parameter family (`isDyadicFiveModEight_AFirstParam`, `isDyadicFiveModEight_ASecondParam`, `isDyadicFiveModEight_AThirdParam`, `isDyadicFiveModEight_DLFourthParam`), forcing `HasEvenDyadicVal (dehomogB DL s)` and `dehomogB DL s ≠ 0` universally for all $(t, s) \in \mathbb{Q}^2$ with zero auxiliary square witnesses.
   - Proves complete odd-prime coverage (`exists_witness_at_five`, `exists_witness_third_pole`, `exists_witness_first_or_second`, `exists_witness_fourth`), including an elementary finite-field character-sum and involution pairing proof (`exists_zmod_witness_DLFourthParam`) covering every prime $w > 5$ with $(\frac{5}{w}) = (\frac{-3}{w}) = -1$.

3. **Cassels's Finite-Box Legendre Theorem, `{2, w}` Stereographic Weak Approximation & Serre Two-Ternary Gluing (`LegendreAndQuaternaryHasse.lean`)**:
   - Proves Legendre's ternary quadratic form theorem (`legendre_ternary_isotropic`) from first principles via Cassels's finite-box pigeonhole and composition identity, the exact dyadic three-square equivalence $\neg \mathrm{IsLocalInt}\;2\;x \iff \exists y_1, y_2, y_3 \in \mathbb{Q},\; y_1^2 + y_2^2 + y_3^2 = 7 + 8 x^2$ (`dyadic_three_squares_iff`), and `{2, w}` stereographic weak approximation (`stereographic_weak_approx_two_and_odd`).
   - Proves zero-conflict Serre two-ternary Dirichlet gluing (`exists_canonical_quaternary_gluing`, `exists_quaternary_solution_tau_four`, and the four Case I/IV solvers) solving the fixed-$\tau$ quaternary norm equations over $\mathbb{Q}$ across both residue classes $w \equiv 1 \pmod 4$ and $w \equiv 3 \pmod 4$.

4. **Five-Unknown Polynomial Definition of $\mathbb{Q} \setminus \mathbb{Z}$, $\forall_9\exists_5$ Reduction & Split-Discriminant Obstruction (`FiveUnknownRationalsComplement.lean`, `Questions.lean`)**:
   - Combines the dyadic three-square factor with the eight odd-prime quaternion branches into a single explicit integer polynomial `fiveUnknownComplementPoly : MvPolynomial (Fin 6) ℤ` with universally non-vanishing cleared denominators on $\mathbb{Q}^6$, proving `rationals_complement_diophantine_5_unknowns` ($x \notin \mathbb{Z} \iff \exists y_1, y_2, y_3, y_4, y_5 \in \mathbb{Q},\; F(x, y_1, y_2, y_3, y_4, y_5) = 0$).
   - Deduces $\forall_5$-definability of $\mathbb{Z}$ in $\mathbb{Q}$ (`integers_universally_definable_5_quantifiers`, advancing Daans's Question 5.7 to $m \le 5$), explicit $\forall_9\exists_5$ polynomial compilations over $\mathbb{Q}$ (`forall9_exists5_integer_compilation`, `forall9_exists5_lagrange_compilation`, and `naturals_exists4_forall5_definable`) via Lagrange's four-square theorem (`Nat.sum_four_squares`), and the sharp $2$-adic split-discriminant parity obstruction (`dyadic_split_discriminant_odd_valuation_obstruction`) for $D_L \equiv 1 \pmod 8$.

## Module Structure

- `QuaternionTraceAndHilbertReciprocity.lean`: Local integrality predicates, Gauss reciprocity on $5 \pmod 8$ discriminants, odd-place quaternion ramification, and fixed-$\tau$ trace-sum integrality theorems.
- `DyadicParametersAndTargetWitnesses.lean`: Universal $5 \pmod 8$ dyadic parameter families, finite-field involutions and character-counting witnesses over `ZMod w`, and all four odd-prime target witness theorems.
- `LegendreAndQuaternaryHasse.lean`: Cassels's proof of Legendre's ternary theorem, dyadic three-square characterization, `{2, w}` stereographic weak approximation, and Serre two-ternary Dirichlet gluing.
- `FiveUnknownRationalsComplement.lean`: Universal rational bridge `cBridge`, six-variable integer polynomial `fiveUnknownComplementPoly`, five-unknown Diophantine equivalence for $\mathbb{Q} \setminus \mathbb{Z}$, $\forall_5$-definability of $\mathbb{Z}$, $\forall_9\exists_5$ compilations, and $2$-adic split-discriminant obstruction.
- `Questions.lean`: `@[open_question]` frontier declarations (including Daans's Question 5.7 at $m = 4$ and $m = 2$, existential definability of $\mathbb{Z}$ in $\mathbb{Q}$ with fewer than $26$ unknowns, and the four settled record, compilation, and obstruction theorems).

## References

- Nicolas Daans, *Universally defining $\mathbb{Z}$ in $\mathbb{Q}$ with $10$ quantifiers*, J. London Math. Soc. **109**(2) (2024), e12864 (`arXiv:2301.02107v2`).
- Zhi-Wei Sun, *$\mathbb{Q} \setminus \mathbb{Z}$ is diophantine over $\mathbb{Q}$ with $7$ unknowns*, preprint, July 30, 2026 (`arXiv:2607.28606`).
- Zhi-Wei Sun, *$\mathbb{Z}$ is diophantine over $\mathbb{Q}$ with $26$ unknowns*, preprint, November 13, 2026 (`arXiv:2611.14605v2`).
- Manjul Bhargava and Ashay Burungale, *A Diophantine definition of $\mathbb{Z}$ in $\mathbb{Q}$*, preprint, November 19, 2026 (`arXiv:2611.16130`).
