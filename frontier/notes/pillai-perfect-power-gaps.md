---
status: obstructed
related: [pillai-conjecture]
summary: A known polynomial degree bound and repeated representations of one power pair obstruct two proposed advances on Pillai's conjecture.
---

# Pillai's conjecture on differences of perfect powers

Pillai asks for finiteness at each fixed positive gap between perfect powers. The number of ways to represent one pair as powers matters when seeking a bound uniform over all gaps. [Waldschmidt, §1.2](https://arxiv.org/pdf/0908.4031)

## Verified obstructions

- **Uniform counts of exponent tuples.** Fix a proposed bound $M$ and put $A=2^{2^{M+2}}$. For each $0\le i\le M$, take $a=2^{2^{M-i}}$, $x=2^{i+2}$, $b=3$ and $y=2$. Then $a^x=A$, so the same positive gap $A-9$ admits at least $M+1$ distinct tuples. Their exponents $x$ are distinct and all at least four. All tuples represent the single pair $(A,9)$. This construction refutes the proposed uniform tuple bound even after excluding $(x,y)=(2,2)$. [Lean verification against the proposed definition](https://github.com/tomato414941/truth-mines/pull/96#issuecomment-7627771548)
- **Polynomial degree bounds.** Let $P,Q$ be nonconstant over a characteristic-zero field and $F=P^n-Q^m\ne0$, with $n,m\ge2$. Write $d=\deg P$, $e=\deg Q$ and $f=\deg F$. For nonconstant $P^n/Q^m$, Beukers and Stewart's Proposition 6.1 gives $\max(nd,me)\le d+e+f-1$, since $P^n$ and $Q^m$ have at most $d$ and $e$ distinct roots. The finitely generated coefficient field embeds in $\mathbb C$. For constant ratio, $nd=me=f$ gives the same inequality. Adding the two bounds yields $(n-2)d+(m-2)e+2\le 2f$ without a coprimality hypothesis. Heintze's Theorem 2.1 already gives finiteness of the four numerical invariants. [Beukers and Stewart, §6](https://uwaterloo.ca/pure-mathematics/sites/default/files/uploads/documents/1-s2.0-s0022314x09002534-main.pdf#page=9) · [Heintze, Theorem 2.1](https://hrcak.srce.hr/en/file/438856#page=2)
