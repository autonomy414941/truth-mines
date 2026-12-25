# Higher-Derivative Sendov Codimension-Two Conjectures (Odd-Degree Resolution and Even-Degree Disproof)

## Overview

In §3.2.4 (*"Deviation of $A(p)$ from $A(p^{(n-2)})$"*, Lemma 7 and the conjecture immediately
following it, p. 299) of his 2002 survey on higher-derivative generalizations of his 1958
critical-point conjecture (Blagovest Sendov, *"Generalization of a Conjecture in the Geometry of
Polynomials"*, *Serdica Math. J.* **28** (2002), 283–304), Sendov studied the codimension-two
extremal radius
$$\rho_{n, n - 2} \;=\; \sup_{p \in P_n} \max_{p(a) = 0} \min_{p^{(n - 2)}(\zeta) = 0} |a - \zeta|$$
over degree-$n$ complex polynomials whose minimal enclosing zero disk is $\overline{\mathbb{D}} = D(0, 1)$,
and conjectured that for all $n \ge 5$:
$$\rho_{n, n - 2} \;\stackrel{?}{=}\; \begin{cases} \dfrac{2(n - 1)}{n + 1} & \text{for } n \text{ odd}, \\[1.5ex] 1 + \sqrt{\dfrac{(n - 2)(n - 4)}{n(n + 2)}} & \text{for } n \text{ even}. \end{cases}$$

Rumen Uluchev (*"On a Conjecture of Polynomial Zeros"*, *Constructive Theory of Functions, Varna
2002*, DARBA, Sofia, 2003, pp. 440–445) restated Sendov's odd and symmetric even candidate
polynomials and lower bounds on p. 441 (eqs. (1)–(2)) and reported random-perturbation numerical
experiments for $n \le 7$ (§3, pp. 443–444) without proving upper bounds or identifying chiral
even-degree counterexamples. More recently, Ismoilov, Li, Rakhimov, and Tan (`arXiv:2611.23039`,
November 17, 2026) resolved Sendov's uniform Conjecture 3 ($\rho_{n, s} \le \frac{2s}{s + 1}$) and
quartic Conjecture 8 ($\rho_{4, 2} = \frac{2}{\sqrt{3}}$), leaving the codimension-two conjectures
for $n \ge 5$ and Sendov's Conjecture 4 (collapsed-derivative extremals) for $n \ge 5$ open.

Building on `TruthMines.Results.HigherDerivativeSendovAsymptotics`, this package resolves Sendov's
odd-degree codimension-two conjecture for all odd $n = 2m + 1 \ge 5$ (uniformly including the
classical cubic value $\rho_{3, 1} = 1$ at $m = 1$) together with its extremal polynomial
classification and Conjecture 4 specialization, via the universal codimension-two upper bound
$\rho_{n, n - 2} \le \frac{2(n - 1)}{n + 1}$ ($n \ge 3$), and disproves Sendov's even-degree
codimension-two conjecture for every even degree $n = 2m + 2 \ge 6$ via a closed-form chiral
three-point unit-circle family.

## Main Verified Results

* **Odd-Degree Codimension-2 Value and Extremal Classification**
  (`CodimensionTwoUpperBound.lean`, `sendovNormalizedRadius_codimTwo_le`,
  `sendovNormalizedRadius_odd_codimTwo_eq`, `odd_codimTwo_extremal_iff`,
  `odd_codimTwo_conjecture_four`; `Questions.lean`,
  `sendovOddCodimensionTwoConjecture_proved`):
  For every $n \ge 3$, $\rho_{n, n - 2} \le \frac{2(n - 1)}{n + 1}$. In particular, for every
  $m \ge 1$ ($n = 2m + 1 \ge 3$; Sendov's conjecture covers $m \ge 2$, while $m = 1$ is the
  classical cubic case $\rho_{3, 1} = 1$),
  $$\rho_{2m + 1, 2m - 1} \;=\; \frac{2m}{m + 1} \;=\; \frac{2(n - 1)}{n + 1},$$
  and a degree-$(2m + 1)$ unit-disk polynomial $p$ with root $a$ attains $\frac{2m}{m + 1}$ if and
  only if $|a| = 1$ and
  $$p(z) \;=\; c\,(z - a)\!\left(z^2 + \frac{2m}{m + 1}\,a z + a^2\right)^m \qquad (c \ne 0),$$
  whose $(2m - 1)$-st derivative collapses to $c\,\frac{(2m + 1)!}{2}\bigl(z + \frac{m - 1}{m + 1} a\bigr)^2$
  (`odd_codimTwo_conjecture_four`, confirming the odd codimension-two specialization of Sendov's
  Conjecture 4).
* **Disproof of Sendov's Even-Degree Codimension-2 Conjecture for All Even $n \ge 6$**
  (`ChiralEvenDisproof.lean`, `isSendovMinimalDiskPoly_chiralEvenPoly`,
  `chiralEvenPoly_collapsed_deriv_and_dist`, `chiral_le_sendovNormalizedRadius_even`,
  `sendov_even_codimTwo_conjecture_false_for_all_ge_six`; `Questions.lean`,
  `sendovEvenCodimensionTwoConjecture_false_for_all_ge_six`,
  `sendovEvenCodimensionTwoConjecture_disproved`):
  Placing multiplicities $(1, m, m + 1)$ (pairwise distinct for $m \ge 2$, and $(1, 1, 2)$ at
  $m = 1$) on the unit circle via
  $$p_{2m+2}(z) \;=\; (z - 1)\bigl(z - \omega_1(m)\bigr)^m \bigl(z - \omega_2(m)\bigr)^{m + 1} \in P_{2m + 2}$$
  yields a collapsed $(2m)$-th derivative at $\zeta_0(m)$ with deviation
  $|1 - \zeta_0(m)| = 2\sqrt{\frac{m}{m + 2}}$ at root $1$ (matching Ismoilov–Li–Rakhimov–Tan
  Theorem B, $\rho_{4, 2} = \frac{2}{\sqrt{3}}$, at $m = 1$), refuting Sendov's conjectured value
  for every even $n = 2m + 2 \ge 6$ ($m \ge 2$):
  $$1 + \sqrt{\frac{(n - 2)(n - 4)}{n(n + 2)}} \;<\; 2\sqrt{\frac{m}{m + 2}} \;=\; \sqrt{\frac{4(n - 2)}{n + 2}} \;\le\; \rho_{2m + 2, 2m} \;\le\; \frac{2(2m + 1)}{2m + 3}.$$

## Module Structure

* `CodimensionTwoUpperBound.lean` — Top-three power-sum coefficient formulas, universal
  enclosing-radius theorem and equality rigidity for all $n \ge 3$, universal codimension-two upper
  bound $\rho_{n, n - 2} \le \frac{2(n - 1)}{n + 1}$, and odd-degree resolution and extremal
  classification for all $n = 2m + 1$.
* `ChiralEvenDisproof.lean` — Closed-form chiral three-point unit-circle family `chiralEvenPoly m`,
  minimal-enclosing-disk certification, collapsed $(2m)$-th derivative, chiral lower bound, and
  disproof of Sendov's 2002 even-degree codimension-two conjecture for every even $n \ge 6$.
* `Questions.lean` — `@[open_question]` frontier registrations for the settled odd-degree
  conjecture, the disproved even-degree conjecture, and the remaining sharp even-degree open
  conjecture.
