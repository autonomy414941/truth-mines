---
status: obstructed
related:
  - singmaster-conjecture
---

# Known ranges for Singmaster collision searches

Checked on 2026-12-12. Singmaster's uniform multiplicity conjecture remains open.

[Blokhuis, Brouwer and de Weger, *Binomial collisions and near collisions*](https://doi.org/10.5281/zenodo.10657401)
(Integers 17, A64, 2017, Theorem 1 and §2.2) classify nontrivial collisions
between distinct left-half columns through coefficient value $10^{60}$.
This includes every central coefficient through $\binom{68}{34}$.
For columns $k<l$ with $l\ge 10$, §2.2 reports a search through $10^{100}$.
The sieve works with bounded candidate rows. Constructing arbitrarily large
rows in prescribed residue classes does not obstruct that sieve.

[Matomäki et al., *Singmaster’s conjecture in the interior of Pascal’s triangle*](https://arxiv.org/pdf/2106.03335)
(Theorem 1.3 and Remarks 1.4–1.5) already give sharpness via Fibonacci
collisions and reduce bounded multiplicity to the strip
$2\le m\le \exp((\log n)^{2/3+\varepsilon})$ in the left half.
Remark 1.5 also explains why fixed-column finiteness gives an ineffective
slowly growing collision-free range. An explicit growing range would address
that loss of effectivity.
