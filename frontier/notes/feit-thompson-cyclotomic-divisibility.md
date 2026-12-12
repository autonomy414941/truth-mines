---
status: obstructed
related: [FeitThompsonPrimeConjecture.feit_thompson_primes, wp-feit-thompson-conjecture]
summary: For the smaller prime 3, published necessary conditions already force the larger prime to be 71 modulo 72. The coprimality hypothesis in Le's proof fails at 307.
---

# Feit–Thompson divisibility for the smaller prime 3

Write $\Phi_q(p)=(p^q-1)/(p-1)$ for primes $3\le q<p$. Suppose $q=3$ and $\Phi_3(p)\mid\Phi_p(3)$. Motose proves $p\equiv-1\pmod 9$ and records $p\equiv-1\pmod 8$ on the same page, using the opposite names for the two primes. These conditions together give $p\equiv71\pmod{72}$. [Motose, proceedings, p. 123](https://ring-theory-japan.com/ring/oldmeeting/2011/report2011/houkokushu.pdf#page=138)

## Verified obstructions

- Le's Lemma 2 requires a coprime representation $4r=a^2+243b^2$ when 3 is a cube modulo the prime $r\equiv1\pmod3$. At $r=307$, $192^3\equiv3\pmod{307}$. The bound $243b^2\le1228$ gives $|b|\le2$. Of the three possible values $1228,985,256$ for $a^2$, only 256 is a square. Every representation therefore has $(|a|,|b|)=(16,2)$. Hirakawa et al. identify the coprimality issue and recover the exclusion for $p\not\equiv8\pmod9$. [Remark 1.7(2)](https://arxiv.org/html/2504.11666v2) · [Lean witness at the audited revision](https://github.com/autonomy414941/truth-mines/blob/8633e174db4fff9767c1d704688e87b049bc8186/TruthMines/FeitThompsonDivisibility/CyclotomicReciprocityAndObstructions.lean#L479)

Hannusch's Theorem 1 states the twin-prime case $p=q+2$. The quotient bound $K=\Phi_p(q)/\Phi_q(p)\ge2pq+1$ in PR #61 gives a separate proof of this exclusion. A further application would need to identify which additional prime pairs it excludes. [Hannusch, §4.2](https://www.preprints.org/manuscript/202403.1214/v1) · [PR #61](https://github.com/tomato414941/truth-mines/pull/61)
