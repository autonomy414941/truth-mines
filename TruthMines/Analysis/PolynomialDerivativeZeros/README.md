# Extremal Distances from Complex Polynomial Zeros to Higher-Derivative Zeros

## Overview

Unifies the two higher-derivative Sendov radius formalizations into one concept
(`TruthMines/Analysis/PolynomialDerivativeZeros`) addressing Blagovest Sendov's higher-derivative
extremal radius
$$\rho_{n, s} \;=\; \sup_{p \in P_n} \max_{p(a) = 0} \min_{p^{(s)}(\zeta) = 0} |a - \zeta| \qquad (1 \le s < n)$$
over degree-$n$ complex polynomials whose minimal enclosing zero disk is the closed unit disk
$\overline{\mathbb{D}} = D(0, 1)$ (*"Generalization of a Conjecture in the Geometry of Polynomials"*,
*Serdica Math. J.* **28** (2002), 283–304):

1. **Fixed-Order Asymptotic Limit & Quantitative Two-Sided Bounds**: resolves the asymptotic limit
   part of Sendov's Conjecture 5 (p. 288), proving $\lim_{n \to \infty} \rho_{n, s} = 1$ for every
   fixed $s \ge 1$, together with explicit two-sided bounds
   $$1 + \frac{8}{75 n} \;<\; \rho_{n, s} \;\le\; \frac{1}{\sqrt{1 - 25 (n - s)^{-2 / (s + 1)}}}$$
   for all $s \ge 2$ above an explicit degree threshold.
2. **Codimension-Two ($s = n - 2$) Odd-Degree Resolution & Even-Degree Disproof**: proves the
   universal codimension-two upper bound $\rho_{n, n - 2} \le \frac{2(n - 1)}{n + 1}$ ($n \ge 3$),
   resolves Sendov's odd-degree codimension-two conjecture $\rho_{2m + 1, 2m - 1} = \frac{2m}{m + 1}$
   ($m \ge 1$) with complete extremal classification and collapsed-derivative specialization
   (Conjecture 4), and refutes Sendov's even-degree codimension-two formula for every even
   $n = 2m + 2 \ge 6$ via the closed-form chiral three-point unit-circle family `chiralEvenPoly m`
   achieving deviation $2\sqrt{m / (m + 2)} > 1 + \sqrt{((n - 2)(n - 4)) / (n(n + 2))}$.

## Claims (`Statement.lean` / `Theorem.lean`)

- `sendovConjectureFiveAsymptoticLimit`: $\lim_{n \to \infty} \rho_{n, s} = 1$ for every fixed
  $s \ge 1$.
- `higherDerivativeSendovTwoSidedBounds`: universal shifted-trinomial lower bound
  $1 + \frac{8}{75 n} < \rho_{n, s}$ ($2 \le s < n$) and weighted-origin telescoping power-saving
  upper bound for all $s \ge 2$.
- `sendovOddCodimensionTwoConjecture`: exact odd-degree value
  $\rho_{2m + 1, 2m - 1} = \frac{2m}{m + 1}$ ($m \ge 1$), rigidity of `sendovOddExtremalPoly`, and
  collapsed $(2m - 1)$-st derivative characterization.
- `sendovEvenCodimensionTwoConjecture_false_for_all_ge_six`: minimal-disk certification, collapsed
  derivative distance $2\sqrt{m / (m + 2)}$, and strict exceeding of Sendov's conjectured value for
  every $m \ge 2$ ($n = 2m + 2 \ge 6$).
- `sendovEvenCodimensionTwoConjecture_disproved`: `¬ SendovEvenCodimensionTwoConjecture`.

## Files

- `Statement.lean`: transparent definitions (`higherDeriv`, `IsUnitDiskPoly`,
  `IsSendovMinimalDiskPoly`, `minHigherDerivDist`, `higherDerivSendovRadius`,
  `sendovNormalizedRadius`, `sendovOddExtremalPoly`, `chiralOmega1`, `chiralOmega2`,
  `chiralEvenPoly`, `SendovEvenCodimensionTwoConjecture`) and the five `Claim.*` propositions.
- `Proof/HigherDerivativeRadius.lean`: iterated Gauss–Lucas confinement, peripheral-zero disk
  theorem, and minimal-disk normalization equivalence.
- `Proof/ShiftedTrinomialLowerBound.lean`: shifted-trinomial lower bound $1 + \frac{8}{75 n} < \rho_{n, s}$.
- `Proof/WeightedOriginKernel.lean`: weighted origin moment bound and single-antiderivative
  telescoping kernel.
- `Proof/AsymptoticSendovConjecture.lean`: fixed-order limit $\lim_{n \to \infty} \rho_{n, s} = 1$
  and algebraic decay rate.
- `Proof/CodimensionTwoUpperBound.lean`: universal codimension-two enclosing radius and odd-degree
  extremal classification.
- `Proof/ChiralEvenDisproof.lean`: chiral three-point unit-circle family and all-degree even
  refutation.
- `Theorem.lean`: public gateway exporting the five headline theorems.

## Remaining Open Questions

The degree-monotonicity half of Sendov's Conjecture 5 ($\rho_{n+1, s} \le \rho_{n, s}$), Sendov's Conjecture 4 (collapsed-derivative extremals) beyond the odd codimension-two case, and the exact extremal value of $\rho_{2m+2, 2m}$ for even $n = 2m + 2 \ge 6$ remain open.
