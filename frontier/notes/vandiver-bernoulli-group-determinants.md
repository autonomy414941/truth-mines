---
status: active
related: [kummer-vandiver-conjecture]
summary: One-step Raabe degree-drop refinement r_p <= floor((3k - s)/2) of Panraksa's Lemma 4.9 Bernoulli admissibility threshold for C_p x C_p integer group determinants.
---

# Coupled Raabe Refinement of Panraksa's Bernoulli Threshold for $C_p \times C_p$ Integer Group Determinants

This dossier records pure-kernel Lean 4 results (`TruthMines/VandiverBernoulliGroupDeterminants/`)
refining Lemma 4.9 and registering the Section 9 open questions of Chatchawan Panraksa,
[*Bernoulli numbers and the integer group determinants of $C_p \times C_p$*](https://arxiv.org/abs/2610.15262)
(`arXiv:2610.15262v2`, November 26, 2026), together with the rank-$3$ full-tail question of Michael
J. Mossinghoff and Christopher Pinner, [*The integer group determinants for $\mathbb{Z}_p^n$*](https://arxiv.org/abs/2609.21224)
(`arXiv:2609.21224v1`, September 18, 2026).

## Literature checked on 2026-12-12

- [Panraksa, November 2026 (`arXiv:2610.15262v2`)](https://arxiv.org/pdf/2610.15262) determines
  the exact full-tail exponent $e(p) = \min\{e \ge 1 : p^e \mathbf{Z} \subseteq S(C_p \times C_p)\} = p + 3 + 2 r^u$
  for primes $p \ge 7$, where $r^u = r(\mathcal{I}_p^u) \le r_p = r(\mathcal{I}_p)$ with equality
  under the Kummer–Vandiver conjecture $p \nmid h_p^+$ (verified for $p < 2^{31}$ by
  [Hart–Harvey–Ong, 2017](https://arxiv.org/abs/1605.02398)). Lemma 4.9 uses a degree-$2k$
  falling-factorial Bernoulli polynomial $W$ with $W(0) = 1$ to prove
  $r_p \le R_0 := \lceil 3k/2 \rceil$ ($k = \lfloor (p - 3)/4 \rfloor$) and
  $p + 3 + 2 R_0 \le \lfloor 7(p + 1)/4 \rfloor$ (Theorem A(c), Eq. 1.2). Section 9 poses the
  unconditional least-divisible-determinant problem for all $p \ge 11$, unboundedness of $r_p$
  (and $e(p) - p$), and the higher-rank full-tail exponent $e(C_p^n)$.
- [Mossinghoff–Pinner, September 2026 (`arXiv:2609.21224v1`)](https://arxiv.org/pdf/2609.21224)
  proves the inductive cyclotomic transfer $p^{2 p^{n-1}} S(\mathbb{Z}_p^{n-1}) \subseteq S_0(\mathbb{Z}_p^n)$
  (Theorem 2.3) and classifies $S(\mathbb{Z}_3^3)$ with full tail $3^{20} \mathbf{Z}$ strictly below
  the inductive bound $3^{24} \mathbf{Z}$ (Theorem 5.1(iii)).

## Pure-kernel advance in `TruthMines.VandiverBernoulliGroupDeterminants`

- **One-step Raabe degree-drop refinement of Panraksa's Lemma 4.9 threshold (`BernoulliIrregularityAndRaabeIdentity.lean`, `RaabePolynomialAndUniformBounds.lean`)**:
  Using the discrete Raabe doubling identity $\sum_{j=0}^n \binom{n}{j} 2^j B_j = (2 - 2^n) B_n$
  (`sum_choose_two_pow_mul_bernoulli`), we form the linear combination
  $P_{\text{raabe}}(X) = 2^{2k} W_1(X) - W_2(X)$ (`raabeDiffPoly p k`) over $\mathbf{F}_p[X]$.
  Eliminating both $j = 2k$ and $j = 2k - 1$ ($B_{2k-1} = 0$ for $p \ge 11$) drops the degree by
  two to $\deg \le 2k - 2$ while preserving the nonzero evaluation $P_{\text{raabe}}(1) = 2^{2k-1} \not\equiv 0 \pmod p$.
  - Using the auxiliary lower-quarter bound $s := |\mathcal{I}_p \cap \{1, \dots, k\}| \le k - 2$
    (`lower_quarter_irregular_card_le`, also immediate from $B_2 = 1/6, B_4 = -1/30$), counting the
    $R$ odd roots $\{3, 5, \dots, 2R + 1\}$, the $R - k$ upper-half even roots
    $\{2k + 2, \dots, 2R\}$, and the $s$ lower-quarter irregular even roots yields
    $$r_p \le \left\lfloor \frac{3k - s}{2} \right\rfloor$$
    (`bernoulli_admissible_threshold_le_raabe`), improving Panraksa's Lemma 4.9 bound
    $R_0 = \lceil 3k/2 \rceil$ by at least $1$ whenever $k$ is odd ($p \equiv 1, 7 \pmod 8$,
    $p \ge 17$, lowering $p + 3 + 2 R_0$ by at least $2$ in
    `raabe_strictly_beats_panraksa_lemma_on_odd_quarter`) or $s \ge 1$.
  - For every unit-vanishing subset $\mathcal{I}_{\text{unit}} \subseteq \mathcal{I}_p$, monotonicity
    gives
    $$p + 3 + 2 r(\mathcal{I}_{\text{unit}}) \le p + 3 + 2 \left\lfloor \frac{3k - s}{2} \right\rfloor \le \left\lfloor \frac{7p + 3}{4} \right\rfloor - s < \left\lfloor \frac{7(p + 1)}{4} \right\rfloor$$
    (`full_tail_exponent_le_coupled_raabe`, `full_tail_exponent_strict_improvement_all_primes`).

## Open hypotheses

- Determine whether $p^{e(p)}$ is unconditionally the least positive $p$-divisible integer group
  determinant of $C_p \times C_p$ for all primes $p \ge 11$ (`PanraksaLeastDivisibleDeterminantConjecture`).
- Determine whether $r_p$ is unbounded across primes $p \ge 7$ (`PanraksaUnboundedIrregularityThresholdQuestion`)
  and whether $S(C_p^3)$ admits a full-tail exponent strictly below $2p^2 + p + 3 + 2 r_p$ for all
  primes $p \ge 5$ (`PanraksaRank3SubquadraticFullTailQuestion`).
