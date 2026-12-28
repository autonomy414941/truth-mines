# Unconditional Sub-Exponential `abc` Inequality over Arbitrary Algebraic Number Fields

Fix a number field $K$. Write $h_K(x)$ for the absolute logarithmic Weil height and $r_K(x)$ for the normalized logarithmic radical. This package proves $\log^+ h_K(x) = o(r_K(x))$ as $r_K(x)\to\infty$, with a quantitative bound uniform in $x\in K\setminus\{0,1\}$. The constant may depend on $K$.

Previous unrestricted estimates over number fields give $\log^+ h_K(x) \ll_K 1+r_K(x)$. Scoones obtains a subexponential estimate under additional restrictions on prime factors. Zhang and Pasten give subexponential estimates for rational triples. [Győry (2022)](https://doi.org/10.5486/PMD.2022.9431), [Scoones, Corollary 10](https://arxiv.org/pdf/2111.07791), [Zhang](https://ryzfsu.github.io/papers/abc-log-bound-subexponential.html), [Pasten](https://arxiv.org/abs/2612.02284).

## Main Formally Verified Results

For every algebraic number field `K` (`[Field K] [NumberField K]`), let `absoluteLogHeight x = Height.logHeight₁ x / [K : ℚ]` denote the normalized absolute logarithmic Weil height and `logarithmicRadical x` denote the normalized logarithmic radical (`1 / [K : ℚ]` times the sum of $\log N(\mathfrak{p})$ over finite places where $v(x) \neq 1$ or $v(1 - x) \neq 1$):

* **Quantitative Sub-Exponential Bound (`number_field_abc_subexponential_quantitative`)**:
  There exists an explicit constant $C_K > 0$ such that for all $x \in K \setminus \{0, 1\}$, setting $W = \max(r_K(x), 16)$,
  $$\log^+ h_K(x) \le C_K \cdot \frac{W \log \log W}{\log W}.$$
* **$\varepsilon$-Sub-Exponential Bound (`number_field_abc_subexponential`)**:
  For every $\varepsilon > 0$, there exists $C = C(K, \varepsilon) > 0$ such that for all $x \in K \setminus \{0, 1\}$,
  $$h_K(x) \le C \exp(\varepsilon r_K(x)).$$
* **Homogeneous Triple Bound (`number_field_abc_triple_subexponential`)**:
  For every $\varepsilon > 0$, there exists $C = C(K, \varepsilon) > 0$ such that for all $a, b, c \in K \setminus \{0\}$ with $a + b = c$,
  $$\frac{h_{\mathrm{proj}}([a : b : c])}{[K : \mathbb{Q}]} \le C \exp(\varepsilon r_K(a / c)).$$

## Architecture

| Module | Contents |
| --- | --- |
| [`ArcsAndPrimes.lean`](ArcsAndPrimes.lean) | Elementary Chebyshev dyadic prime-counting lower bound, real cosine Fejér kernel second-moment discrepancy bound, and combined prime-and-arc selection `exists_good_prime_and_arc_points` |
| [`WeightedInjectivity.lean`](WeightedInjectivity.lean) | Generalized integer binomial grids, `q^s`-periodicity, dual-space weighted injectivity (Lemma 2.1 lifted from `ℚ` to `[Field K] [CharZero K]`), Gaussian elimination minor extraction, and `exists_nonsingular_submatrix_pastenMatrix` |
| [`AdelicDeterminantBound.lean`](AdelicDeterminantBound.lean) | Exact finite binomial expansion of `pastenRowC`, ultrametric and archimedean Leibniz determinant bounds, and product-formula cancellation yielding Number-Field Adelic Lemma H on `Height.logHeight` |
| [`MinkowskiShellAndGenerators.lean`](MinkowskiShellAndGenerators.lean) | Prime ideal count bound, $S_3$-involution height/radical invariance, unit-balanced generator decomposition via `NumberField.classNumber` and `Units.fundSystem`, and measure-free `ℤ`-box shell and simultaneous adelic pigeonhole |
| [`SubexponentialBound.lean`](SubexponentialBound.lean) | Unified adelic proximity extraction on the $S_3$-involution $y = x / (x - 1)$, projective tuple height bound, and end-to-end proofs of `number_field_abc_subexponential_quantitative`, `number_field_abc_subexponential`, and `number_field_abc_triple_subexponential` |
| [`Questions.lean`](Questions.lean) | Statements and proofs of the three settled bounds and the open tightenings (`NumberFieldAbcLogDenominatorQuestion` and `NumberFieldAbcConjecture`) |

## Result Package Layout

This package follows the `TruthMines/Results/NumberFieldSubexponentialAbc/` specification/proof split:
[`Statement.lean`](Statement.lean) declares the public `Claim.*` propositions and supporting definitions, and [`Solution.lean`](Solution.lean) proves them with standard Lean kernel axioms only.

- `TruthMines.Results.NumberFieldSubexponentialAbc.Claim.numberFieldAbcSubexponentialQuantitative` (proved in [`Solution.lean`](Solution.lean) as `TruthMines.Results.NumberFieldSubexponentialAbc.numberFieldAbcSubexponentialQuantitative`)
- `TruthMines.Results.NumberFieldSubexponentialAbc.Claim.numberFieldAbcSubexponential` (proved in [`Solution.lean`](Solution.lean) as `TruthMines.Results.NumberFieldSubexponentialAbc.numberFieldAbcSubexponential`)
- `TruthMines.Results.NumberFieldSubexponentialAbc.Claim.numberFieldAbcTripleSubexponential` (proved in [`Solution.lean`](Solution.lean) as `TruthMines.Results.NumberFieldSubexponentialAbc.numberFieldAbcTripleSubexponential`)
