---
status: obstructed
---

# Erdos Problem #86: C_4-free subgraphs of Q_8

Checked on 2026-12-03. The standing exact bounds for the $C_4$-free Turan
number of the $8$-dimensional hypercube $Q_8$ are
$682 \le \operatorname{ex}(Q_8, C_4) \le 683$ by Zhou et al.
([arXiv:2611.27284v2, Theorem 1.2 and Section 5](https://arxiv.org/html/2611.27284v2#S5),
with public $Q_8$ data at
[zhelizhou/hypercube-c4 @ da9b980](https://github.com/zhelizhou/hypercube-c4/tree/da9b980eab4ab417d31534ca9fc524025435a31a/q8)).
Prior-art checks via `tools/check_prior_art.py` (7 venues `ok`; OpenAlex HTTP
429) confirmed no newer record.

## Verified obstructions for first-pass approaches

- **Local coordinate re-selection around the published $682$-edge graph.**
  Starting from the published $682$-edge $C_4$-free subgraph of $Q_8$,
  re-choosing edges in any $6$ of the $8$ coordinate directions (all $28$
  subsets, verified by rational dual packing plus branching; $28/28$ positive
  controls realize $682$) or re-choosing edges incident to any $5$-dimensional
  coordinate face (all $448$ faces, $500$ branch nodes) cannot achieve $683$
  edges. The plain $7$-direction LP relaxation alone does not close the gap.
- **Small odd-support parity perturbations of the odd-face template $O$.**
  Any hypothetical $683$-edge $C_4$-free subgraph of $Q_8$ must have at least
  $17$ squares with an even number of kept edges. Every odd support of size
  $\le 15$ containing a fixed square (each $3$-face having an even count and
  total count odd) was independently enumerated in C++ and Python: there are
  only $4$ types of size $7$ and $120$ types of size $15$, all obtained by
  flipping $1$ or $3$ edges in the star of a single vertex.
- **Single-vertex star flips from an odd-face template $O$.**
  Flipping only the star of one vertex with $t \le 4$ missing directions, net
  gain $a \ge 1$, and $u$ added edges cannot reach $683$: the opposite-side
  degree cost satisfies $\sum (d-5)(d-6) = 3a - 1$, whereas newly adjacent
  vertices alone contribute at least $2u(5 - t + a) - u(u - 1)$, whose minima
  for $a = 1, 2, 3, 4$ are $4, 10, 18, 28 > 3a - 1$. Supports with $\ge 17$
  even-edge squares remain open.
