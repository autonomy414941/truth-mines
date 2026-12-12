---
status: active
related: [negative-pell-equation, stevenhagen-conjecture]
summary: Formalizes negative Pell norm-form obstructions, Rédei 4-rank classification, symmetric F_2-matrix full-rank ratios, Euler's odd-distinct identity, and Stevenhagen's constant (58057/100000, 58058/100000), while registering open effective power-saving and thin-family density frontiers.
---

# Negative Pell Equation and Stevenhagen's Density Conjecture

The negative Pell equation $x^2 - d y^2 = -1$ can be solvable only when $d > 1$ is not divisible by $4$ or by any prime $p \equiv 3 \pmod{4}$. Among admissible squarefree bases $d \in \mathcal{D}$, Stevenhagen (1993) conjectured that the asymptotic solvable proportion equals

$$\alpha_{\mathrm{Stev}} = 1 - \prod_{m=0}^{\infty}\left(1 - 2^{-(2m+1)}\right) = 1 - \prod_{j=1}^{\infty}\left(1 + 2^{-j}\right)^{-1} \approx 0.5805775582.$$

Fouvry–Klüners ([Annals of Mathematics, 2010](https://annals.math.princeton.edu/wp-content/uploads/annals-v172-n3-p13-p.pdf)) proved an unconditional lower density of at least $\frac{5}{4}\alpha_{\mathrm{FK}} \approx 0.524$, Chan–Koymans–Milovic–Pagano ([arXiv:1908.01752](https://arxiv.org/abs/1908.01752)) improved this to $\approx 0.538$, and Koymans–Pagano ([arXiv:2201.13424](https://arxiv.org/abs/2201.13424)) proved the full asymptotic density $\alpha_{\mathrm{Stev}}$. Effective power-saving error bounds $O(X^{1-\delta})$ and thin quadratic two-prime densities remain open.

## Formalized Components

- `TruthMines.NegativePellStevenhagen.PellNormAndParityCore`: multiplicative Pell norm, odd/even power closure, modular obstructions (`d ≡ 3 [MOD 4]`, `4 ∣ d`, `p ≡ 3 [MOD 4] ∣ d`), infinite family $d = m^2 + 1$, infinite-descent non-solvability at $d = 34$, exact square-class criterion, and index-$3$ order norm invariance.
- `TruthMines.NegativePellStevenhagen.RedeiMatrixAndFourRankObstruction`: symmetric zero-row-sum $\mathbb{F}_2$ Rédei matrices, zero trace, $\mathrm{rank} \le n - 1$, exact $2 \times 2$ and $3 \times 3$ `4`-rank classification, and the abstract narrow-vs-wide $2$-group parity theorem.
- `TruthMines.NegativePellStevenhagen.SymmetricBinaryMatrixDensity`: MacWilliams / Carlitz–Hodges full-rank ratio for symmetric $\mathbb{F}_2$-matrices, exact finite Euler odd-distinct partition identity, Weierstrass tail sandwich, and strict hierarchy separating $\alpha_{\mathrm{FK}}$, Fouvry–Klüners, CKMP, and Stevenhagen's constant $\alpha_{\mathrm{Stev}} \in (58057/100000, 58058/100000)$.
- `TruthMines.NegativePellStevenhagen.Questions`: formal open-frontier statements `StevenhagenNegativePellDensity`, `NegativePellPowerSavingError`, and `NegativePellThinTwoPrimeDensity`.
