---
status: obstructed
related: [Kurepa.kurepa_conjecture]
summary: Kellner proves the derangement congruence for every positive modulus. A free Touchard sequence omits the fixed trace in the Barsky–Benzaghou argument.
---

# Kurepa's left factorial and the Bell trace formula

Write $K(n)=\sum_{k=0}^{n-1} k!$ and let $D_j$ count derangements of $j$ objects. Kellner's Lemma 2.1 proves $K(n)\equiv(-1)^{n-1}D_{n-1}\pmod n$ for every positive integer $n$, including composite moduli. [Kellner, Lemma 2.1](https://arxiv.org/pdf/math/0410477#page=3)

## Verified obstructions

Barsky and Benzaghou's Theorem 2 fixes every Bell residue by a trace formula. Their proof of Theorem 3 uses the coefficient equations of Lemma 9 and the equivalence in Lemma 10. Their erratum withdraws Theorem 3 and its proof and retains the results through Lemma 10. [Original paper, Theorems 2–3](https://doi.org/10.5802/jtnb.432) · [Erratum](https://doi.org/10.5802/jtnb.775)

At $p=5$, extend $(1,1,4,3,1)$ by $s_{n+5}=s_n+s_{n+1}$ modulo 5. Its entries sum to zero. Their binomially weighted sum is $1+4+24+12+1=42\equiv2=s_5$. This gives a witness for the recurrence and the degree-five boundary equation. It violates the fixed Bell trace already at $s_2=4$, since $B_2=2$. An obstruction to the published argument must address the constraints that select its trace element. [PR #58, witness construction](https://github.com/tomato414941/truth-mines/pull/58)
