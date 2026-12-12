# Giuga's Primality Conjecture and Svinin's Bernoulli–Giuga Classes

Pure-kernel Lean 4 formalization of **Giuga's Primality Conjecture** (1950), **Adams's Theorem on
Bernoulli Numerators** (1878), **Svinin's Unified Bernoulli–Giuga Criterion** (`arXiv:2607.18607v2`,
October 5, 2026), and an **unconditional resolution of Svinin's October 2026 conjecture** that the
prime class $P_{10}$ is empty (together with an infinite family of empty classes $P_{2q} = \emptyset$
and all nine missing even classes $\mu \le 50$).

## Mathematical Background and Transparent Prior-Art Separation

**Giuga's Conjecture** (G. Giuga, *Ist. Lombardo Sci. Lett. Rend. Cl. Sci. Mat. Nat.* 83, 1950,
511–528) asks whether every integer $n \ge 2$ satisfying
$1 + \sum_{i=1}^{n-1} i^{n-1} \equiv 0 \pmod{n}$ must be prime (equivalently,
$n B_{n-1} \equiv -1 \pmod{n}$ via T. Agoh, *Manuscripta Math.* 87, 1995, 501–510, and B. C.
Kellner, 2004).

### Prior Art in the Literature
- **Classical equivalences and computational lower bounds**: Giuga (1950) proved that a composite
  $n \ge 2$ satisfies the power-sum congruence iff it is both a *weak Giuga number*
  ($p \mid (n/p - 1)$ for every prime $p \mid n$) and a *Carmichael number* ($n$ squarefree and
  $(p - 1) \mid (n - 1)$ for every prime $p \mid n$), forcing $n$ to be odd and *normal*
  ($p \nmid (q - 1)$ for all $p, q \mid n$). D. Borwein, J. M. Borwein, P. B. Borwein, and
  R. Girgensohn (*Amer. Math. Monthly* 103, 1996, 40–50) and J. Borwein, C. Maitland, and
  M. Skerritt (*Integers* 13, 2013, Paper A67) established normal-tree lower bounds on $\omega(n)$
  ($\omega(n) \ge 27$ at tree depth $2$ in Example 9, and $\omega(n) \ge 13635$ via large-scale
  branch computation, extended further in J. M. Grau and R. Sánchez Galán, `arXiv:2612.08266v1`,
  December 4, 2026).
- **Adams's Theorem** (J. C. Adams, *J. Reine Angew. Math.* 85, 1878, 269–272): for every prime $q$
  and $k \ge 1$ with $(q - 1) \nmid 2k$, $B_{2k}/(2k)$ is $q$-integral and $q^e \mid 2k \implies
  q^e \mid |\operatorname{num}(B_{2k})|$ (not previously present in Mathlib).
- **Svinin's Bernoulli–Giuga Function and Open Conjecture (`arXiv:2607.18607v2`, October 5, 2026)**:
  Andrei K. Svinin defined for odd $n \ge 3$
  $$\chi(n) = \frac{\operatorname{denom}(B_{n-1}/(n-1))}{n \cdot \operatorname{denom}(B_{n-1} + 1/n)},$$
  proved that $\chi(n) \in \mathbb{Z}$ iff $n$ is prime or an odd Giuga counterexample (with
  $\chi(p) = (p - 1)/\gcd(p - 1, |\operatorname{num}(B_{p-1})|)$ for odd primes $p \ge 3$),
  partitioned the odd primes into classes $P_\mu = \{p \text{ prime} : 3 \le p \land \chi(p) = \mu\}$,
  and explicitly **conjectured** in Sections 3 and 4 that **$P_{10} = \emptyset$** while leaving open
  which even indices $\mu$ produce empty or non-empty classes.

### New Contributions Beyond Published Literature
- **Adams–von Staudt–Clausen Closure Theorem (`svininPrimeClass_obstruction`,
  `svininPrimeClass_empty_of_obstruction`)**: combining a new pure-kernel proof of Adams's Theorem
  with von Staudt–Clausen, we prove that every $p \in P_\mu$ satisfies $(q - 1) \mid (p - 1)$ and
  exact $q$-adic valuation locking $v_q(p - 1) = v_q(\mu)$ for every prime $q \mid \mu$, together
  with reverse closure ($r \mid (p - 1) \land (r - 1) \mid (p - 1) \implies r \mid \mu$).
- **Unconditional Resolution of Svinin's Conjecture and Infinite Empty-Class Family
  (`svininPrimeClass_ten_empty`, `svininPrimeClass_two_mul_prime_empty`,
  `svininPrimeClass_empty_even_le_fifty`)**:
  - Proves **$P_{10} = \emptyset$** unconditionally, settling Svinin's conjecture (`arXiv:2607.18607v2`,
    §§3–4).
  - Proves **$P_{2q} = \emptyset$ for every prime $q \ge 5$ with $q \not\equiv 11 \pmod{12}$** (an
    infinite family of empty classes; the first surviving primes $q \equiv 11 \pmod{12}$ are
    $q = 11, 23$, matching Svinin's empirical witnesses $m_{22} = 1871$ and $m_{46} = 20747$).
  - Proves $P_\mu = \emptyset$ for every odd $\mu$ and for **all nine missing even values
    $\mu \in \{10, 14, 26, 28, 30, 34, 38, 44, 50\}$** in $\mu \le 50$ (the remaining 16 even
    values $\le 50$ are precisely the 16 non-empty classes tabulated by Svinin).
- **Sharpness Barrier for the Relaxed Two-Branch Estimate at $27$ Primes (`reciprocal_normality_two_branch_barrier_at_27`)**:
  pairs the pure-kernel $27$-prime lower bound $27 \le \omega(n)$ with the $27$-prime witness
  `barrierTwentySevenPrimes` $= \{5, 7, \dots, 109\}$ (the first $27$ primes $\ge 5$) exceeding
  reciprocal sum $1$. Because `barrierTwentySevenPrimes` contains both $5$ and $11$ ($5 \mid 11 - 1$,
  so it is not pairwise normal), this certifies $27$ as the exact ceiling specifically of the
  **relaxed two-branch estimate** where the $3 \in S$ branch uses $3$-normality while the $3 \notin S$
  branch retains no pairwise normality exclusions among primes $\ge 5$ (and does not establish
  sharpness under full pairwise normality).

## Module Overview

| File | Description |
| --- | --- |
| `Core.lean` | `IsGiugaSum`, `IsWeakGiuga`, `IsCarmichael`, `IsGiugaCounterexample`, `GiugaConjecture`, and Fermat primality direction |
| `GiugaCriterionAndOddness.lean` | Giuga's 1950 characterization (`IsWeakGiuga ∧ IsCarmichael`), oddness, and Carmichael–Giuga normality |
| `ReciprocalSumAndFactorBounds.lean` | Reciprocal-sum inequality, `{30, 858, 1722}` vs `{561, 1105, 1729}` separation, and pure-kernel `27`-prime lower bound |
| `MethodBarriers.lean` | `27`-prime relaxed two-branch reciprocal-sum barrier, two-prime Giuga completion identity, and odd-Giuga mod-4 parity law |
| `AdamsAndSvininClasses.lean` | Pure-kernel Adams's Theorem (1878), Svinin's `χ(n)` Giuga–Bernoulli criterion, closure obstruction, and proof of Svinin's $P_{10} = \emptyset$ conjecture & infinite empty-class family |
| `Questions.lean` | `#frontier` registrations (5 settled theorems, 1 open conjecture) |
