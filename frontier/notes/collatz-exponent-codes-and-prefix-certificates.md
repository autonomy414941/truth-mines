---
status: obstructed
related: [collatz-conjecture]
summary: Wang's canonical residue identities and an existing prefix envelope settle two proposed Collatz cycle tests.
---

# Collatz exponent codes and prefix certificates

## Verified obstructions

**No wraparound for finite codes.** Let $A_k$ be the sum of the first $k$ exponents and $B_k$ their affine offset. Wang's Proposition 2 gives a solution of $2^{A_k}M-3^k r=B_k$ with $1\le r<2^{A_k}$ and $1\le M<3^k$. Reduction modulo each power identifies these integers with Kramer's canonical representatives. The equality therefore holds even in the top $2^{-k}$ fraction of the start range. [Wang, Proposition 2](https://www.mdpi.com/2073-8994/11/11/1415) and [Kramer, §§3.2–3.3](https://arxiv.org/pdf/2607.10041).

**Repeated contracting blocks.** Suppose a block has $y$ odd steps, $x$ halvings, numerator $C$ and denominator $D=2^x-3^y>0$. Wang's Propositions 6–7 give the identities $Dr=C+2^{mx}u$ and $DM=C+3^{my}u$ for $m$ repetitions with no preperiod. If $D\nmid C$, the integer $u$ is nonzero. Either $C<2^{mx}$ or $C<3^{my}$ forces $u\ge1$ by positivity of the corresponding representative. This yields the exponential residue lower bounds and their logarithmic forms. [Wang, §3](https://www.mdpi.com/2073-8994/11/11/1415).

**Prefix exclusion.** Write $W$ for the observed parity prefix, $C(W)$ for its affine offset, and $h$ for the unread odd-step count. For a cycle, the exact upper envelope for its starting value is $[3^h C(W)+2^{x-h}(3^h-2^h)]/D$. A least prefix residue above this bound excludes every completion. The same source gives the minimum suffix offset and the prefix residue class, so both endpoints can be checked for a lift. [Exact-Offset Affine Open-Path Envelopes, §2.1 and Theorem 1](https://rstation.ai/problems/collatz/papers/312).

**Totals alone exclude the proposed half-prefix family.** In a positive integer cycle with successive odd states $n_i$, multiplication around the cycle gives $2^x=\prod_i(3+1/n_i)\le4^y$. Thus $x\le2y$. For $(x,y)=(5m,2m)$ with $m>0$, every completion is excluded before any parity entry is read. Equality $x=2y$ forces every $n_i=1$. [Wang, §4, product formula](https://www.mdpi.com/2073-8994/11/11/1415).
