---
status: settled
related: [PollocksConjecture.pollock_tetrahedral]
summary: Brady's cubic image results determine the single-shift moduli for tetrahedral and octahedral numbers.
---

# Single-shift moduli in Pollock's conjectures

The tetrahedral and octahedral sequences each attain every residue modulo a positive integer $M$ precisely when $M$ has no prime factor greater than 3. In Brady's Lemma 2 their coefficient triples are respectively $(1,1,1)$ and $(4,0,1)$, giving surjectivity at every power of 2 and 3. CRT combines the index congruences, using periods dividing $2^{u+1}$ and $3^{v+1}$ for targets modulo $2^u$ and $3^v$. Corollary 1 gives the octahedral preimage count directly. At a prime $p\ge 5$, translating the tetrahedral index by one gives the numerator $x^3-x$. The octahedral numerator is $2x^3+x$. Watson's formula in Brady's Lemma 1 gives exactly ⌊(2p+1)/3⌋ distinct residues for both, excluding every modulus divisible by $p$. [Brady, §2, Lemmas 1–2 and Corollary 1](https://arxiv.org/pdf/1509.04316#page=3)

In a seven-octahedral reduction, choosing a ternary form separately at each prime leaves a simultaneous representation problem. For the forms with coefficients $(2,7,9)$ and $(1,2,15)$, every residual congruent to 805 modulo 1225 is missed by both. It reduces to 21 modulo 49 and 5 modulo 25, respectively. A shift or change of scale can alter the residual. Brady's construction retains the base offset when choosing the shift. [Compiled audit and residue witnesses](https://github.com/tomato414941/truth-mines/pull/90#issuecomment-7625747602) · [Brady, p. 2](https://arxiv.org/pdf/1509.04316#page=2)
