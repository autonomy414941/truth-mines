---
status: open
---

# Conway's thrackle conjecture: the constant

Checked on 2026-12-11. Conway's thrackle conjecture asks whether every graph $G$
that admits a topological thrackle drawing in the plane (every pair of distinct
edges meets exactly once, either at a shared endpoint or at a proper interior
crossing) satisfies $m \le n$, where $n = |V(G)|$ and $m = |E(G)|$.

## Formalized results (`TruthMines.ConwayThrackleConjecture`)

- **Straight-line thrackles ($m \le n$ unconditionally).**
  `StraightLineThrackleEdgeBound` proves that every finite straight-line
  thrackle in $\mathbb{R}^2$ is $C_4$-free and satisfies $m \le n$ via the
  Hopf–Pannwitz / Perles leftmost-edge orientation argument (without assuming
  general position).
- **Discharging upper bound ($m \le \lfloor 4(n - 1)/3 \rfloor$).**
  `SimonFourThirdsDischargingBound` formalizes Cairns–Nikolayevsky's
  $2m \le 3(n - \chi)$ bound and Dániel Gábor Simon's
  ([arXiv:2610.31589v2](https://arxiv.org/abs/2610.31589)) discharging proof of
  $3m \le 4(n - \chi)$ (`4 f ≤ m`), decagonal triple-covering (`c ≤ 6`), 2-core
  leaf restoration, and disconnected-component aggregation.

## Verified local-hypothesis barriers

- **Tightness of $4/3$ under girth-8 / 12-vertex bicycle-free hypotheses.**
  `ThrackleLocalHypothesisBarriers` formalizes Simon's Proposition 7: the
  1-subdivision of the $r \times r$ square grid ($n = 3r^2 - 2r$, $m = 4r(r-1)$)
  is bipartite, planar, of girth $8$, and $K_{2,3}$-free in the grid base, so
  every bicycle has at least $13$ vertices while $m(r)/n(r) \to 4/3$.
- **Girth-10 and $\le 16$-vertex bicycle-free barrier.**
  Subdividing any cubic planar graph of girth $\ge 5$ with isolated pentagons
  (such as the truncated icosahedron, yielding `girthTenCellularWitness` with
  $n = 150$, $m = 180$, $f = 32$, $\chi = 2$, $12$ decagons and $20$ dodecagons)
  gives a bipartite planar graph of girth $10$ with no bicycle on $\le 16$
  vertices and $m = \frac{6}{5} n > n$. Thus bipartiteness, planarity, girth
  $10$, and excluding bicycles on $\le 16$ vertices alone cannot imply $m \le n$.
