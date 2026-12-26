# Higher-Derivative Sendov Asymptotics (Resolution of Sendov's Conjecture 5 Limit & Two-Sided Bounds)

## Overview

In his 2002 survey on generalizations of the 1958 Sendov critical-point problem
(Blagovest Sendov, *"Generalization of a Conjecture in the Geometry of Polynomials"*,
*Serdica Math. J.* **28** (2002), 283–304), Sendov introduced the higher-derivative extremal radius
$$\rho_{n, s} \;=\; \sup_{p \in P_n} \max_{p(a) = 0} \min_{p^{(s)}(\zeta) = 0} |a - \zeta| \qquad (1 \le s < n),$$
over degree-$n$ complex polynomials whose minimal enclosing zero disk is the closed unit disk
$\overline{\mathbb{D}} = D(0, 1)$.

While the original $s = 1$ Sendov conjecture ($\rho_{n, 1} = 1$ for all $n \ge 2$) was settled and
formalized in Lean 4 in August–December 2026 (Mazur; Tao; An; Zhang; Tomov; Borrego-Morell), and
Ismoilov, Li, Rakhimov, and Tan (`arXiv:2611.23039`, November 17, 2026) proved Sendov's
degree-independent Conjecture 3 ($\rho_{n, s} \le \frac{2s}{s + 1}$, attained at $n = s + 1$),
**Sendov's Conjecture 5** (*Serdica Math. J.* **28** (2002), p. 288) — predicting in particular that
$$\lim_{n \to \infty} \rho_{n, s} \;=\; 1 \qquad \text{for every fixed } s \ge 1$$
even though $\rho_{n, s} > 1$ for every $s \ge 2$ and $n > s$ (Sendov's Theorem 6, p. 295) —
remained open for all $s \ge 2$, with no quantitative upper bounds decaying toward $1$ as
$n \to \infty$ and no explicit lower bound rate beyond qualitative strict inequality $\rho_{n, s} > 1$.

This package gives a complete, certificate-free Lean 4 proof resolving the asymptotic limit half of
**Sendov's Conjecture 5** for all $s \ge 1$, together with explicit two-sided quantitative bounds
for all $s \ge 2$, minimal-disk normalization equivalence, and an apolarity-free proof of Sendov's
peripheral-zero disk theorem.

## Main Verified Results

* **Minimal-Disk Normalization Equivalence** (`HigherDerivativeRadius.lean`,
  `sendovNormalizedRadius_eq_higherDerivSendovRadius`):
  For all $1 \le s < n$, Sendov's minimal-enclosing-disk extremal radius `sendovNormalizedRadius n s`
  coincides identically with the closed-unit-disk extremal radius `higherDerivSendovRadius n s`.
* **Sendov's Peripheral-Zero Disk Theorem** (`HigherDerivativeRadius.lean`,
  `sendov_peripheral_zero_disk`, `sendov_peripheral_zero_dist_le`):
  For any unit-disk polynomial $p$ of degree $n > s \ge 1$ and any peripheral zero $p(a) = 0$ with
  $|a| = 1$, $p^{(s)}$ has a zero inside $D\!\left(\frac{a}{s + 1}, \frac{s}{s + 1}\right)$ (and
  hence within distance $\frac{2s}{s + 1}$ of $a$), proved purely via iterated Gauss–Lucas and
  logarithmic differentiation at $z = 1$.
* **Universal $1 + \frac{8}{75 n}$ Lower Bound** (`ShiftedTrinomialLowerBound.lean`,
  `one_add_inv_linear_lt_higherDerivSendovRadius`, `one_add_inv_linear_lt_sendovNormalizedRadius`):
  For every $s \ge 2$ and every $n > s$, shifting $z^n - z - 1$ by $c = \frac{4}{25 n}$ and
  rescaling by $r_+ - c$ ($r_+ \in (1, 3/2)$ the positive root of $t^n = t + 1$) yields an explicit
  unit-disk polynomial whose $s$-th derivative has a single $(n - s)$-fold root, proving
  $$1 + \frac{8}{75 n} \;<\; \rho_{n, s}.$$
* **Weighted Origin Moment & Single-Antiderivative Telescoping Kernel**
  (`WeightedOriginKernel.lean`, `single_antiderivative_telescoping`,
  `weighted_origin_master_inequality`, `higherDerivSendovRadius_le_of_master_lt_one`):
  Factoring $p = (X - a) P_0$, setting $g = P_0^{(s - 1)}$ and $G = p^{(s)} = (X - a) g' + s g$
  ($r = n - s$), integrating $\frac{d}{dt}[t^s g(a - a t)] = t^{s - 1} G(a) F(t)$ on $[0, 1]$
  bounds the $(s - 1)$-st moment $\|I_{s - 1}\| \le k^r / (r + s)$, while differentiating
  $\Psi(t) = \bigl(\sum_{m=0}^{s-1} \frac{A_0^m t^m}{m!}\bigr) F(t)$ collapses $s$ integration-by-parts
  steps into one identity and eliminates $a \in (0, 1]$ via split-interval $[0, 3/4] \cup [3/4, 1]$
  quadratic decay and AM–GM.
* **Resolution of Sendov's Conjecture 5 (Asymptotic Limit) & Power-Saving Upper Bound**
  (`AsymptoticSendovConjecture.lean`, `tendsto_sendovNormalizedRadius_one`,
  `tendsto_higherDerivSendovRadius_one`, `higherDerivSendovRadius_le_algebraic_rate`,
  `sendovNormalizedRadius_two_sided_sandwich`):
  For every fixed $s \ge 1$,
  $$\lim_{n \to \infty} \rho_{n, s} \;=\; 1,$$
  and for every $s \ge 2$ and $n - s \ge \max\bigl(6^{s + 1},\; 8(2s + 1)((s + 1)^2)!\bigr)$,
  $$1 + \frac{8}{75 n} \;<\; \rho_{n, s} \;\le\; \frac{1}{\sqrt{1 - 25 (n - s)^{-2 / (s + 1)}}}.$$

## Module Structure

* `HigherDerivativeRadius.lean` — Iterated formal derivatives, linear factorization over `Fin r`,
  iterated Gauss–Lucas confinement, Sendov's peripheral-zero disk theorem, and minimal-disk
  normalization equivalence.
* `ShiftedTrinomialLowerBound.lean` — Derivative-free shifted-trinomial lower bound
  $1 + \frac{8}{75 n} < \rho_{n, s}$ for all $2 \le s < n$.
* `WeightedOriginKernel.lean` — Weighted origin moment bound, single-antiderivative telescoping
  identity, pointwise quadratic-decay factor bound, and split-interval degree-reduction criterion.
* `AsymptoticSendovConjecture.lean` — Explicit degree thresholds, resolution of the limit part of
  Sendov's Conjecture 5 for all $s \ge 1$, and power-saving algebraic upper bounds.
* `Questions.lean` — `@[open_question]` frontier registrations for the settled theorems and the
  remaining open parts of Sendov's higher-derivative program (Conjecture 5 degree monotonicity and
  Conjecture 4 collapsed-derivative extremals).
