---
status: obstructed
---

# Alon-Tarsi shortest cycle cover conjecture

Checked on 2026-12-03. Every bridgeless graph $G$ with $m$ edges is conjectured
by Alon and Tarsi (1985) and Jaeger (1985) to admit a cycle cover of total
length $cc(G) \le \frac{7}{5} m = 1.4 m$.

The standing peer-reviewed general bound is due to Song and Zhu
([Combinatorica 45(6), 2025](https://doi.org/10.1007/s00493-025-00191-x);
[arXiv:2412.20874v2](https://arxiv.org/abs/2412.20874)):
every bridgeless graph with $m$ edges and $n_2$ degree-$2$ vertices satisfies
$cc(G) < \frac{29}{18} m + \frac{1}{18} n_2$ (hence $cc(G) < \frac{29}{18} m
\approx 1.6111 m$ when $\delta(G) \ge 3$), and unconditionally
$cc(G) \le \frac{5}{3} m - \frac{1}{42} \log_2 m$. For cubic bridgeless graphs,
the peer-reviewed upper bound is $cc(G) \le \frac{212}{135} m \approx 1.5704 m$
by Lukoťka ([SIAM J. Discrete Math., 2020](https://doi.org/10.1137/19M1241866)).

Prior-art checks on 2026-12-03 across `tools/check_prior_art.py` (all 8 venues
`ok`) and primary conference abstracts also located an earlier claimed bound
for minimum degree at least $3$:

- Lukoťka and Kompišová claimed $cc(G) < 1.589 m$ for bridgeless graphs with
  $\delta(G) \ge 3$ in two conference abstracts:
  [Cycles and Colourings 2018, p. 18](https://candc.upjs.sk/history/18abs.pdf#page=20)
  and [CSGT 2019](https://csgt2019.tuke.sk/pdfs/LUKOTKA.pdf).
  A complete published proof of the $1.589$ constant was not located during
  this check; any new $\delta(G) \ge 3$ improvement should target beating
  $1.589 m$ (not merely trimming $\frac{29}{18} m \approx 1.6111 m$) or check
  whether the $1.589$ claim was ever published in full.

## Verified obstructions for first-pass approaches

- **Cubic expansion plus cycle-space trimming near $29/18$.**
  A local improvement to the Song-Zhu $\frac{29}{18}$ coefficient via cubic
  expansion and cycle-space weighting stays above the $1.589$ bound claimed by
  Lukoťka and Kompišová and does not lower the general $\frac{5}{3}$ slope.
- **Pentagon contraction and local $6$-edge restoration.**
  When contracting a $5$-cycle and lifting a cover back by restoring $6$ edges,
  there exists a boundary configuration whose local restoration adds cover
  length $11$, violating the increment $\le 9$ budget required to preserve the
  target ratio under that local rule.
