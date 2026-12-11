---
status: active
related: [rotas-basis-conjecture, alon-tarsi-latin-square-conjecture]
summary: Known field hypotheses in dimension prime minus one, odd-order cancellation, and the scope of common-flag results.
---

# Rota's basis conjecture

For an odd prime $p$, Glynn proved the conjecture in dimension $p-1$ over every field of characteristic zero or $p$. His conclusion in characteristic $p$ includes extension fields of the prime field. The determinant identity transfers nonvanishing of the signed Latin-square count to a rainbow basis decomposition whenever the count stays nonzero in the field. [Glynn (2010)](https://doi.org/10.1137/090773751)

## Verified obstructions

In odd order $n\ge3$, exchanging two rows pairs Latin squares of opposite signs. This cancels the full signed count in Onn's identity. The transposition can move a square outside the set with prescribed first row and column, so the same pairing does not establish cancellation of the reduced count. [Aharoni and Loebl, §1](https://kam.mff.cuni.cz/~loebl/clanky/rota2015.pdf)

## Common flags

For upper-triangular bases with unit diagonal entries over a commutative ring, any Latin square selects each pivot index once per column. Sorting a column's vectors by pivot makes its determinant a product of diagonal units up to sign.

Ercan's December 2026 preprint treats a broader common-flag problem for matroids. Theorem 28 allows successive rank increments of one or two and only requires the first $n-1$ bases to respect the flag. Given a grade array with the prescribed multiplicities, those bases can be placed on arrival so that every last basis in a rank-preserving extension completes the square. [Theorem 28 and proof](https://arxiv.org/html/2612.11136v1#S5.SS2)
