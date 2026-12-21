# Cohen–Lenstra heuristics for imaginary quadratic class groups

This package targets the unit-rank-zero **Cohen–Lenstra conjecture** (Cohen and Lenstra 1984,
Example 5.9(i) and Section 9.I (C3); Cohen 1993, Conjecture 5.10.1(3)) for every odd prime $p$
and every finite abelian $p$-group $G$:

$$\lim_{X \to \infty} \frac{\#\{d < 0 \text{ squarefree} : |\operatorname{disc}(\mathbb{Q}(\sqrt{d}))| \le X,\ \operatorname{Cl}(\mathcal{O}_{\mathbb{Q}(\sqrt{d})})[p^\infty] \cong G\}}{\#\{d < 0 \text{ squarefree} : |\operatorname{disc}(\mathbb{Q}(\sqrt{d}))| \le X\}} = \frac{\prod_{k=1}^\infty (1 - p^{-k})}{|\operatorname{Aut}(G)|}.$$

## Modules

- [Question.lean](Question.lean) (`0` `sorry`): Canonical Mathlib target specification (`Conjecture`) using `QuadraticAlgebra ℚ (d : ℚ) 0`, `NumberField.discr`, `NumberField.RingOfIntegers`, `ClassGroup`, and `Sylow p`.
- [EulerProduct.lean](EulerProduct.lean) (`0` `sorry`): Monotone convergence (`hasProd_cohenLenstraEulerFactor`), two-sided Weierstrass bounds $1 - \frac{1}{p - 1} \le \eta_p \le 1 - \frac{1}{p}$, and strict positivity `cohenLenstraWeight_pos` for odd primes $p \ge 3$.
- [PSylowSurjections.lean](PSylowSurjections.lean) (`0` `sorry`): Group-theoretic surjection calculus (`surjCount_self_eq_aut_card`, `surjCount_eq_zero_of_card_le_of_noniso`, `card_hom_eq_sum_subgroup_surjCount`) and canonical $p$-Sylow restriction equivalence (`pSylowHomEquiv`, `pSylow_surjCount_eq`) proving $|\operatorname{Surj}(C, H)| = |\operatorname{Surj}(P, H)|$ for every finite commutative group $C$, $P \in \operatorname{Sylow}_p(C)$, and finite abelian $p$-group $H$.
- [Main.lean](Main.lean): Draft headline target `cohen_lenstra_imaginary_quadratic : Conjecture` (in progress via $q$-Bonferroni surjection-moment inversion and unramified dihedral CFT field counting over `TruthMines.Core.NumberTheory.Arith.CFT`).
