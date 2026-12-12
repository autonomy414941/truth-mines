---
status: active
related: [vandiver-bernoulli-group-determinants]
summary: Improved full-tail integer group determinant bounds 3^(22*3^(n-3)-1) Z <= S(Z_3^n) (n >= 4), 3^(13*3^(n-2)-1) Z <= S(Z_9 x Z_3^(n-1)) (n >= 3), 3^38 Z <= S(Z_9 x Z_9), and 3^(39*3^m-1) Z <= S((Z_9 x Z_9) x Z_3^m) (m >= 0), strictly beating Mossinghoff-Pinner (arXiv:2609.21224v1).
---

# Sub-Transfer Full-Tail Determinant Bounds for Elementary and Mixed 3-Groups

This dossier records pure-kernel Lean 4 results (`TruthMines/ThreeGroupDeterminants/`) improving
four full-tail upper bounds for integer group determinant sets $S(G)$ of elementary and mixed
abelian $3$-groups over Michael J. Mossinghoff and Christopher Pinner,
[*The integer group determinants for $\mathbb{Z}_p^n$*](https://arxiv.org/abs/2609.21224)
(`arXiv:2609.21224v1`, September 18, 2026).

## Literature checked on 2026-12-12

- [Mossinghoff–Pinner, September 2026 (`arXiv:2609.21224v1`)](https://arxiv.org/pdf/2609.21224)
  establishes:
  - Theorem 2.2: for $G = \mathbb{Z}_3^n$ ($n \ge 2$), $3 \mid M_G(F) \implies 3^{2 \cdot 3^{n-1}} \mid M_G(F)$,
    with achievable $3$-adic valuations $a = 54$ or $a \ge 56$ at $n = 4$ (so $e(\mathbb{Z}_3^4) \ge 56$)
    and $a = 162$ or $a \ge 167$ at $n = 5$ (so $e(\mathbb{Z}_3^5) \ge 167$).
  - Theorem 2.3: inductive cyclotomic transfer $p^{2 p^{n-1}} S(\mathbb{Z}_p^{n-1}) \subseteq S_0(\mathbb{Z}_p^n)$,
    which combined with Theorem 5.1(iii) ($3^{20} \mathbf{Z} \subseteq S(\mathbb{Z}_3^3)$) yields
    $3^{3^n - 7} \mathbf{Z} \subseteq S_0(\mathbb{Z}_3^n)$ for $n \ge 3$ ($74$ at $n = 4$, $236$ at $n = 5$).
  - Theorem 3.1 and Theorem 3.2(iii)–(iv) / Equation (13): for $G = \mathbb{Z}_9 \times \mathbb{Z}_3^{n-1}$,
    $3 \mid M_G(F) \implies 3^{3^n} \mid M_G(F)$, exact order-$27$ full tail
    $3^{11} \mathbf{Z} \subseteq S_0(\mathbb{Z}_9 \times \mathbb{Z}_3)$, and the general higher-rank
    bound $3^{5 \cdot 3^{n-1} - 3} \mathbf{Z} \subseteq S_0(\mathbb{Z}_9 \times \mathbb{Z}_3^{n-1})$
    ($42$ at $n = 3$, $132$ at $n = 4$).
  - Theorem 3.3 / Equation (14): for $G = \mathbb{Z}_{p^t} \times \mathbb{Z}_{p^s}$ ($t \ge s$),
    $p^{2 t p^s + 2s} \mathbf{Z} \subseteq S_0(G) \subseteq p^{(t+1-s)p^s + 3(p^s-1)/(p-1)} \mathbf{Z}$,
    giving $3^{40} \mathbf{Z} \subseteq S_0(\mathbb{Z}_9 \times \mathbb{Z}_9) \subseteq 3^{21} \mathbf{Z}$
    and $3^{36} \in S_0(\mathbb{Z}_9 \times \mathbb{Z}_9)$ at $p = 3, s = t = 2$.
- [Mossinghoff–Pinner, November 2026 (`arXiv:2611.32806v1`)](https://arxiv.org/pdf/2611.32806)
  completes the full description of $S(\mathbb{Z}_3 \times \mathbb{Z}_9)$ at order $27$ without
  improving higher-rank bounds for $\mathbb{Z}_3^n$ ($n \ge 4$), $\mathbb{Z}_9 \times \mathbb{Z}_3^{n-1}$
  ($n \ge 3$), or $\mathbb{Z}_9 \times \mathbb{Z}_9$.

## Pure-kernel advances in `TruthMines.ThreeGroupDeterminants`

- **General-base augmentation-matched transfer and $\mathbb{Z}[\zeta_9]$ Fourier diagonalization
  (`Cyclotomic9Fourier.lean`)**:
  - Formalizes `Cyc9` ($\mathbb{Z}[\zeta_9]$) and proves `groupDet_eq_prod_fourier_cyc9`, together
    with `full_tail_prod_elemAbelian_of_witness`: any finite additive group $G_0$ admitting
    $v_0 : G_0 \to \mathbf{Z}$ with $\sum_{g \in G_0} v_0(g) = |G_0|$ and $\Theta_{G_0}(v_0) = p^{e_0}$
    satisfies $p^{p^m e_0 + 2(p^m - 1)/(p - 1)} \mathbf{Z} \subseteq S(G_0 \times C_p^m)$ for all
    odd primes $p$ and all $m \ge 1$ (giving exponent $(e_0 + 1) \cdot 3^m - 1$ at $p = 3$ via
    `higherRankTransferExponent_three`).
- **Elementary abelian $3$-groups $\mathbb{Z}_3^n$ ($n \ge 4$) (`WitnessesAndQuotientPullback.lean`,
  `HigherRankThreeGroupBounds.lean`)**:
  - Certifies `witnessZ3Cube` ($\sum v = 27 = |\mathbb{Z}_3^3|$, $\Theta(v) = 3^{21}$) and proves
    $3^{22 \cdot 3^{n-3} - 1} \mathbf{Z} \subseteq S(\mathbb{Z}_3^n)$ for all $n \ge 4$
    (`higher_rank_full_tail_prime_3`), beating $3^n - 7$ by $5 \cdot 3^{n-3} - 6 \ge 9$ powers of
    $3$ (`elemAbelian3Exponent_lt_mossinghoffPinner`: $65 < 74$ at $n = 4$, $197 < 236$ at $n = 5$).
- **Mixed $3$-groups $\mathbb{Z}_9 \times \mathbb{Z}_3^{n-1}$ ($n \ge 3$)**:
  - Certifies `witnessZ9Z3` ($\sum v = 27 = |\mathbb{Z}_9 \times \mathbb{Z}_3|$, $\Theta(v) = 3^{12}$)
    and proves $3^{13 \cdot 3^{n-2} - 1} \mathbf{Z} \subseteq S(\mathbb{Z}_9 \times \mathbb{Z}_3^{n-1})$
    for all $n \ge 3$ (`zmod9_prod_elemAbelian3_full_tail`), directly improving Mossinghoff–Pinner
    Theorem 3.2(iv) / Equation (13) ($5 \cdot 3^{n-1} - 3$) by $2 \cdot 3^{n-2} - 2 \ge 4$ powers
    of $3$ (`zmod9ElemAbelian3Exponent_lt_mossinghoffPinner`: $38 < 42$ at $n = 3$, $116 < 132$ at $n = 4$).
- **Homocyclic $\mathbb{Z}_9 \times \mathbb{Z}_9$ and extensions $(\mathbb{Z}_9 \times \mathbb{Z}_9) \times \mathbb{Z}_3^m$ ($m \ge 0$)**:
  - Constructs the quotient-pullback family `witnessZ9Sq k` representing
    $A_2(x, y^3) + \Sigma_9(x)\Phi_9(y)(1 - y + k \Phi_3(y))$, proving $\Theta(\mathrm{witnessZ9Sq}\ k) = 3^{38} k$
    for all $k \in \mathbf{Z}$ (`groupDet_witnessZ9Sq`) and $\sum \mathrm{witnessZ9Sq}\ 1 = 81$
    (`sum_witnessZ9Sq_one`), directly improving Mossinghoff–Pinner Equation (14) from $3^{40} \mathbf{Z}$
    to $3^{38} \mathbf{Z} \subseteq S(\mathbb{Z}_9 \times \mathbb{Z}_9)$ (`zmod9_sq_full_tail`) and
    propagating to $3^{39 \cdot 3^m - 1} \mathbf{Z} \subseteq S((\mathbb{Z}_9 \times \mathbb{Z}_9) \times \mathbb{Z}_3^m)$
    for all $m \ge 0$ (`zmod9_sq_prod_elemAbelian3_full_tail`, beating $81 \cdot 3^m - 41$ by
    $42 \cdot 3^m - 40 \ge 2$ via `zmod9SqElemAbelian3Exponent_lt_mossinghoffPinner`).

## Open hypotheses

- Close the remaining rank-$4$ full-tail exponent gap $56 \le e(\mathbb{Z}_3^4) \le 65$
  (`Rank4ElemAbelian3FullTailImprovementQuestion`), and more generally determine $e(\mathbb{Z}_3^n)$
  for $n \ge 4$.
- Close the remaining order-$81$ mixed full-tail exponent gap $27 \le e(\mathbb{Z}_9 \times \mathbb{Z}_3^2) \le 38$
  (`ZMod9ProdZ3SqFullTailImprovementQuestion`).
- Close the remaining homocyclic rank-$2$ full-tail exponent gap $21 \le e(\mathbb{Z}_9 \times \mathbb{Z}_9) \le 38$
  (`ZMod9SqFullTail36Question`, in particular whether $3^{36} \mathbf{Z} \subseteq S(\mathbb{Z}_9 \times \mathbb{Z}_9)$).
