---
status: obstructed
---

# Strong (Binary) Goldbach Conjecture

Checked on 2026-12-11. Every even integer $2N \ge 4$ is conjectured to be a sum of two primes
(verified computationally for all $2N \le 4 \times 10^{18}$ by Oliveira e Silva, Herzog, and Pardi,
*Math. Comp.* **83**, 2014). On the quantitative exceptional-set and sieve frontiers:

- **Pintz and Althöfer** ([arXiv:2610.15559v1](https://arxiv.org/abs/2610.15559), 2026-10-11, not
  previously formalized in Lean) combine Pintz's major-arc explicit formula with Maynard–Pandey–Radziwiłł's
  $19/24$ prime exponential-sum bound ([arXiv:2608.14777](https://arxiv.org/abs/2608.14777)) to obtain
  $E(X) \ll_\varepsilon X^{7/12 + \varepsilon}$ under any fixed uniform Dirichlet zero-free half-plane
  $\operatorname{Re} s > \theta_0$ ($\theta_0 < 1$), and $E(X) \ll_{\theta,\varepsilon} X^{g(\theta)+\varepsilon}$
  with $g(\theta) = \frac{\theta(5 - 4\theta)}{2(2 - \theta)}$ under $\operatorname{Re} \rho \le \theta$ for
  $\frac{1}{2} \le \theta \le \frac{2}{3}$.
- **Grimmelt and Teräväinen** ([arXiv:2508.16400v2](https://arxiv.org/abs/2508.16400), 2026-07-29) prove
  a power-saving exceptional-set bound $E(N, 2, 2) \ll N^{1-\delta}$ for integers $m \equiv 4 \pmod 6$
  represented as sums of two Chen primes ($p \in \mathbb{P}$, $p + 2 \in \mathbb{P}_2$) via a non-negative
  Cramér/rough-number sieve approximant.

## Pure-kernel reductions and obstructions (`TruthMines.GoldbachExceptionalAndChenBarriers`)

- **Coprime reflection sufficiency and power-of-$2$ singular-series minima**: `2N` is a sum of two
  primes whenever `#(coprimeCandidatePrimes N) > ∑_{q ∈ sieveWitnessPrimes N} ⌊(2N - 3 - q)/(2q)⌋`,
  while $2N = 2^k$ uniquely minimizes $\prod_{p \mid 2N,\, p > 2} \frac{p-1}{p-2}$ at $1$.
- **Disjoint-arc square-root floor and Guth–Maynard non-improvement**: pairwise-disjoint major arcs
  ($2P^2 < X$) force the minor-arc rational spike $X/P > \sqrt{2X}$, while Guth–Maynard's density
  exponent $D_{\mathrm{GM}}(\sigma) = \frac{15(1-\sigma)}{3+5\sigma}$ exceeds Ingham's
  $\frac{3(1-\sigma)}{2-\sigma}$ by at least $\frac{3}{76}$ across the entire conditional Goldbach
  strip $\sigma \in [\frac{1}{2}, \frac{2}{3}]$ (crossing over only at $\sigma > \frac{7}{10}$).
- **Binary Chen–Goldbach mod-$6$ collapse, signed convolution false positives, and Siegel-zero
  projectors**: any Chen prime $p > 3$ with $p \equiv 1 \pmod 6$ satisfies
  $\mathrm{Prime}((p+2)/3)$ ($\mathbb{P}_2 \to \mathbb{P}_1$ collapse), isolating $m \equiv 4 \pmod 6$
  as the unique class admitting pairs of $6$-rough-shifted Chen primes; direct self-convolution of
  signed lower-bound sieves produces false positives on zero-representation targets; and
  $P$-rough pre-sieving ($P > \mathrm{cond}(\tilde{\chi})$) is both necessary and sufficient for
  character projectors to eliminate Siegel-zero negativity in the Chen switching model.
