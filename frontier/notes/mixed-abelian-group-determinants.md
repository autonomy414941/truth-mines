---
status: active
related: [vandiver-bernoulli-group-determinants, three-group-determinants]
summary: Improved full-tail integer group determinant bounds 5^(10t-1) Z <= S(Z_(5^t) x Z_5) (t >= 2), p^(2tp-p+5) Z <= S(Z_(p^t) x Z_p) (all primes p >= 7, t >= 2), p^(p^(s-1)(2tp-p+5)+2(p^(s-1)-1)/(p-1)) Z <= S(Z_(p^t) x Z_(p^s)) (p >= 7, 2 <= s <= t), 5^(50t+2) Z <= S(Z_(5^t) x Z_25) (t >= 2), and higher-rank Z_(p^t) x Z_p^(n-1) bounds (n >= 3, t >= 2), improving Mossinghoff-Pinner (arXiv:2609.21224v1).
---

# Sub-Mossinghoff–Pinner Full-Tail Determinant Bounds for Mixed Abelian p-Groups

This dossier records pure-kernel Lean 4 results (`TruthMines/MixedAbelianGroupDeterminants/`)
improving the full-tail upper bounds for integer group determinant sets $S(G)$ of mixed abelian
$p$-groups $\mathbb{Z}_{p^t} \times \mathbb{Z}_p$,
$\mathbb{Z}_{p^t} \times \mathbb{Z}_{p^s}$ ($2 \le s \le t$), and
$\mathbb{Z}_{p^t} \times \mathbb{Z}_p^{n-1}$ ($n \ge 3, t \ge 2$) over Michael J. Mossinghoff and
Christopher Pinner,
[*The integer group determinants for $\mathbb{Z}_p^n$*](https://arxiv.org/abs/2609.21224)
(`arXiv:2609.21224v1`, September 18, 2026).

## Literature checked on 2026-12-13

- [Mossinghoff–Pinner, September 2026 (`arXiv:2609.21224v1`)](https://arxiv.org/pdf/2609.21224)
  establishes:
  - Theorem 2.1: for $G = \mathbb{Z}_p^2$ ($p \ge 5$), Theorem 2.1(i) gives the exact full-tail
    exponent $e(\mathbb{Z}_p^2) = p + 3$ when $p = 5$ ($e(\mathbb{Z}_5^2) = 8$) and lower bound
    $p + 3$ in general; for $G = \mathbb{Z}_p^m$ ($m \ge 3, p \ge 5$), Theorem 2.1(ii) gives
    $p \mid M_G(F) \implies p^{p^{m-1} + 2 p^{m-2} + 3} \mid M_G(F)$.
  - Theorem 3.1: for $G = \mathbb{Z}_{p^t} \times \mathbb{Z}_p^{n-1}$ ($n \ge 2, t \ge 1$),
    $p \mid M_G(F) \implies p^{\alpha + (t - 1) p^{n-1}} \mid M_G(F)$ ($t p + 3$ for
    $\mathbb{Z}_{p^t} \times \mathbb{Z}_p$ when $p \ge 5$, and $(t + 1) \cdot 3$ when $p = 3$, e.g.,
    $12$ for $\mathbb{Z}_{27} \times \mathbb{Z}_3$).
  - Theorem 3.2(i) (p. 5, proof via Equation (22) on p. 11): for
    $G = \mathbb{Z}_{p^t} \times \mathbb{Z}_p$ ($t \ge 2$), when $p \ge 5$ (or $p = 3, t \ge 3$),
    $p^{2 t p} \in S_0(G)$ and $p^{2 t p + 2} \mathbf{Z} \subseteq S_0(G) \subseteq p^{t p + 3} \mathbf{Z}$
    (for $p \ge 5$).
  - Equation (22) (p. 11): for $G = \mathbb{Z}_{p^t} \times G'$,
    $M_G(x_1 - 1 + \Sigma_{p^t}(x_1) f) = p^{2 t |G'|} M_{G'}(f)$.
  - Theorem 3.3 / Equation (14) (p. 6, proof p. 12): for
    $G = \mathbb{Z}_{p^t} \times \mathbb{Z}_{p^s}$ ($t \ge s \ge 1$),
    $p^{2 t p^s + 2 s} \mathbf{Z} \subseteq S_0(G) \subseteq p^{(t + 1 - s) p^s + 3(p^s - 1)/(p - 1)} \mathbf{Z}$
    and $p^{2 t p^s} \in S_0(G)$.
- [Panraksa, November 2026 (`arXiv:2610.15262v2`)](https://arxiv.org/pdf/2610.15262) treats
  rank-$2$ elementary abelian groups $C_p \times C_p$ ($t = 1$), with irregular-prime dependence on
  Bernoulli numbers, and `TruthMines.VandiverBernoulliGroupDeterminants` improves the resulting
  higher-rank elementary abelian bounds $e(C_p^{n-1})$ for $n - 1 \ge 3$.

## Pure-kernel advances in `TruthMines.MixedAbelianGroupDeterminants`

- **Index-$p$ cyclic-power extension transfer (`CyclicPowerExtensionTransfer.lean`)**:
  - Proves `cyclicPowerStepVec_sub_equiv` and `groupDet_cyclicPowerStepVec_eq`: along the non-split
    index-$p$ subgroup $G_0 \times p\mathbb{Z}_{p^{r+1}} \subseteq G_0 \times \mathbb{Z}_{p^{r+1}}$,
    coset constancy of `cyclicPowerStepVec` cancels the extension carry cocycle on every
    off-diagonal coset block, making the group matrix permutation-similar to `transferVec` with
    $\Theta(w_k) = k p^2 \Theta(v_1)^p$ and `sum_cyclicPowerStepVec_one` preserving augmentation
    matching at $k = 1$.
  - Iterates to prove `full_tail_prod_zmod_pow_of_witness`: any augmentation-matched
    $G_0 \times \mathbb{Z}_p$ witness of determinant $p^{e_1}$ induces
    $p^{p^{s-1} e_1 + 2(p^{s-1} - 1)/(p - 1)} \mathbf{Z} \subseteq S(G_0 \times \mathbb{Z}_{p^s})$
    for all $s \ge 2$.
- **Quotient-pullback Fourier reduction and single-generator Frobenius linearization
  (`MixedQuotientFourierReduction.lean`, `FrobeniusGroupRingLinearization.lean`)**:
  - Proves `groupDet_mixedPullbackVec_eq`: pulling $F : \mathbb{Z}_p \times \mathbb{Z}_p \to \mathbf{Z}$
    back to $(1 - X) + \pi^*(F)$ on $\mathbb{Z}_{p^t} \times \mathbb{Z}_p$ satisfies
    $\Theta(\mathrm{mixedPullbackVec}\ p\ t\ F) = p^{(t-1)p} \Theta(\mathrm{mixedCompanionRank2Vec}\ p\ t\ F)$.
  - Proves `CycGroupRing.frobenius_pow_iter` and `CycGroupRing.linearize_pow_exp`, and constructs
    the single-generator circular unit `baseSlopeUnit`
    ($g_0 = (1 + X)^{p-1} - q_p(2) \sum_{j=0}^{p-1} X^j$) together with its pointwise
    Lucas-evaluated Witt quotient `baseSlopeDeriv` (`baseSlopeDeriv_spec`), realizing norm-$1$
    Frobenius-lifted slope projections for every prime $p \ge 5$ without Bernoulli irregularity
    penalty (`exists_frobenius_slope_family`, `exists_mixed_zmod5_vec`, `exists_mixed_zmod_ge7_vec`).
- **Sub-Theorem-3.2(i), Sub-Theorem-3.3 / Eq. (14), and Sub-Eq. (22) full-tail bounds
  (`MixedAbelianFullTailBounds.lean`)**:
  - $\mathbb{Z}_{5^t} \times \mathbb{Z}_5$ ($t \ge 2$):
    $5^{10 t - 1} \mathbf{Z} \subseteq S(\mathbb{Z}_{5^t} \times \mathbb{Z}_5)$
    (`zmod_pow_prod_zmod_full_tail_five`, saving $3$ powers of $5$ via
    `mixedRank2Exponent_five_lt_mossinghoffPinner`) and augmentation-matched $5^{10 t}$ witness
    (`exists_zmod_pow_prod_zmod_witness_five`).
  - $\mathbb{Z}_{p^t} \times \mathbb{Z}_p$ (all primes $p \ge 7$, regular and irregular, $t \ge 2$):
    $p^{2 t p - p + 5} \mathbf{Z} \subseteq S(\mathbb{Z}_{p^t} \times \mathbb{Z}_p)$
    (`zmod_pow_prod_zmod_full_tail_ge_7`, saving $p - 3 \ge 4$ powers of $p$ via
    `mixedRank2Exponent_ge7_lt_mossinghoffPinner`) and augmentation-matched witness
    (`exists_zmod_pow_prod_zmod_witness_ge_7`).
  - $\mathbb{Z}_{p^t} \times \mathbb{Z}_{p^s}$ ($p \ge 7, 2 \le s \le t$):
    $p^{p^{s-1}(2 t p - p + 5) + 2(p^{s-1}-1)/(p-1)} \mathbf{Z} \subseteq S(\mathbb{Z}_{p^t} \times \mathbb{Z}_{p^s})$
    (`zmod_pow_prod_zmod_pow_full_tail_ge_7`), whose exponent lies below the single-point exponent
    $2 t p^s$ by more than $p^{s-1}$ (`twoFactorExponent_ge7_lt_mossinghoffPinner`), together with
    $5^{50 t + 2} \mathbf{Z} \subseteq S(\mathbb{Z}_{5^t} \times \mathbb{Z}_{25})$ for $t \ge 2$
    (`zmod_pow_prod_zmod25_full_tail_five`, beating $50 t + 4$).
  - $\mathbb{Z}_{p^t} \times \mathbb{Z}_p^{n-1}$ ($n \ge 3, t \ge 2$):
    - For $p \ge 7$: `zmod_pow_prod_elemAbelian_full_tail_ge_7` beats Equation (22)'s
      $2 t p^{n-1} + e(\mathbb{Z}_p^{n-1})$ by more than $p^{n-2} + e(\mathbb{Z}_p^{n-1})$ for
      every $e(\mathbb{Z}_p^{n-1}) \ge 0$ (`mixedElemAbelianGe7Exponent_lt_eq22`), including when
      Equation (22) is combined with the $e(\mathbb{Z}_p^{n-1})$ upper bounds from
      `TruthMines.VandiverBernoulliGroupDeterminants`.
    - For $p = 5$: `zmod_pow_prod_elemAbelian_full_tail_five` improves Equation (22) paired with
      Theorem 2.1's floor `elemAbelian5FullTailFloor n` by $6$ at $n = 3$ ($e(\mathbb{Z}_5^2) = 8$,
      e.g. $102 < 108$ at $t = 2$; `mixedElemAbelian5Exponent_n3_lt_eq22`) and by
      $(5^{n-2} + 1)/2 + 2 \cdot 5^{n-3} + 3 \ge 26$ for $n \ge 4$
      (`mixedElemAbelian5Exponent_ge4_lt_eq22`, `mixedElemAbelian5Exponent_lt_eq22`).

## Open hypotheses

- Determine whether $\mathbb{Z}_{p^t} \times \mathbb{Z}_p$ ($p \ge 5, t \ge 2$) admits an asymptotic
  $t p + O_p(1)$ full-tail exponent matching the leading $t p$ slope of Theorem 3.1's divisibility
  lower bound $t p + 3$ (`LinearSlopeMixedAbelianFullTailQuestion`).
- Close the remaining order-$125$ mixed full-tail exponent gap $13 \le e(\mathbb{Z}_{25} \times \mathbb{Z}_5) \le 19$
  (`ZMod25ProdZ5FullTailImprovementQuestion`).
- Close the remaining order-$81$ mixed full-tail exponent gap $12 \le e(\mathbb{Z}_{27} \times \mathbb{Z}_3) \le 20$
  at $p = 3, t = 3$ (`ZMod27ProdZ3FullTailImprovementQuestion`).
