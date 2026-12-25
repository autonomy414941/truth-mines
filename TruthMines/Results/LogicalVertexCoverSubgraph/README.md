# Refutation of the Logical Vertex Cover Conjecture for Subgraph Polynomials

- [Statement.lean](Statement.lean): definitions of simple bipartite pattern graphs, vertex cover number
  `vc(F)`, isolated-vertex padding, bipartite complementation, logical vertex cover number
  `lvc_{n,m}(F)` (`SimpleBipartiteGraph.logicalVertexCoverNum`), subgraph counting polynomials
  `sub_{F,n,m} ∈ ℚ[X_{n,m}]` (`SimpleBipartiteGraph.subPoly`), rigid `(Sym_n × Sym_m)`-symmetric
  algebraic circuits over `ℚ` with wire multiplicities, total gate-plus-wire size `‖C‖`, and
  maximum gate orbit size `maxOrb(C)` (`MatrixCircuit`), counting width on `(n, m)`-vertex
  `ℚ`-edge-weighted bipartite graphs via Hella's `k`-pebble bijective game
  (`BijectivePebbleEquiv`, `HasEdgeWeightedCountingWidthLe`), the full statement `LogicalVertexCoverConjecture`, and `Claim.refute_logical_vertex_cover_conjecture`.
- [Pattern.lean](Pattern.lean): construction of the spanning `(n, m)`-vertex simple bipartite
  pattern family `counterexamplePattern n m`, isolate-freeness of `counterexamplePattern n m` and
  its bipartite complement for `n ≥ 4, m ≥ 3`, matching lower bound
  `n / 2 + 1 ≤ lvc_{n,m}(F_{n,m})` for `n ≥ 4, n / 2 + 1 ≤ m`, and exact closed forms for
  `sub_{F_{n,m}, n, m}`.
- [LagrangeAndWidth.lean](LagrangeAndWidth.lean): univariate Lagrange interpolation identity for
  `targetSubPoly n m` at rational nodes `a_t = t + 1 ∈ ℚ` (`t ∈ Fin (n + 1)`) and `3`-round
  bijective pebble game proof of `HasEdgeWeightedCountingWidthLe 3 ((counterexamplePattern n m).subPoly n m)`.
- [Circuit.lean](Circuit.lean): explicit 6-layer rigid `(Sym_n × Sym_m)`-symmetric algebraic
  circuit family over `ℚ` computing `(counterexamplePattern n m).subPoly n m` with total size
  `‖C‖ ≤ 12 * (n + m + 1) ^ 3` and maximum gate orbit size `maxOrb(C) ≤ (n + m + 1) ^ 2`.
- [Solution.lean](Solution.lean): proof of `refute_logical_vertex_cover_conjecture : Claim.refute_logical_vertex_cover_conjecture`.

## External conjecture and scope

Anuj Dawar, Benedikt Pago, and Tim Seppelt,
[Symmetric Algebraic Circuits and Homomorphism Polynomials](https://doi.org/10.4230/LIPIcs.ITCS.2026.46),
*17th Innovations in Theoretical Computer Science Conference (ITCS 2026)*,
LIPIcs vol. 362, pp. 46:1–46:15 (full version: [arXiv:2502.06740v4](https://arxiv.org/abs/2502.06740),
March 17, 2026, pp. 1–63).

To extend their vertex-cover dichotomy for subgraph counting polynomials `sub_{F_{n,m}, n, m}` from
sublinear-size patterns (ITCS Theorem 10, p. 46:10 / arXiv Theorem 7.8, p. 41) and square bicliques
`K_{f(n), f(n)}` (arXiv Theorem 7.3, p. 38) to arbitrary simple bipartite pattern families, Dawar,
Pago, and Seppelt defined the *logical vertex cover number*
$\mathrm{lvc}_{n,m}(F) = \min\{\mathrm{vc}(F'), \mathrm{vc}(\overline{F'})\}$ (arXiv Definition 7.5,
p. 40; ITCS §3.3, p. 46:11) and posed **Conjecture 11** (ITCS p. 46:11 & §4 Conclusion, p. 46:12) /
**Conjecture 7.7** (arXiv p. 41 & §9 Conclusion, p. 51): for every family $(F_{n,m})_{n,m \in \mathbb{N}}$
of simple bipartite graphs, `(1)` boundedness of $\mathrm{lvc}_{n,m}(F_{n,m})$, `(2)` bounded
counting width of $\mathrm{sub}_{F_{n,m}, n, m}$ on $(n, m)$-vertex $\mathbb{Q}$-edge-weighted
bipartite graphs, `(3)` polynomial-orbit-size $(\mathrm{Sym}_n \times \mathrm{Sym}_m)$-symmetric
circuits, and `(4)` polynomial-size $(\mathrm{Sym}_n \times \mathrm{Sym}_m)$-symmetric circuits are
mutually equivalent. Since `(1) ⇒ (4) ⇒ (3) ⇒ (2)` holds (arXiv Theorems 5.2 and 7.6), the open
content of Conjecture 11 / Conjecture 7.7 consists of the converse implications `(4) ⇒ (1)`,
`(3) ⇒ (1)`, and `(2) ⇒ (1)`.

`refute_logical_vertex_cover_conjecture` disproves all three converse implications simultaneously
via an explicit family of spanning, isolate-free $(n, m)$-vertex simple bipartite graphs $F_{n,m}$
(whose bipartite complements $\overline{F_{n,m}}$ are also isolate-free for all $n \ge 4, m \ge 3$):
for $r = \lfloor n / 2 \rfloor$, partitioning $[n] = A_1 \uplus A_0$ ($|A_1| = r, |A_0| = n - r$)
and $[m] = \{0\} \uplus B'$ ($|B'| = m - 1$) with $E(F_{n,m}) = (A_1 \times B') \uplus (A_0 \times \{0\})$
yields $\mathrm{lvc}_{n,m}(F_{n,m}) \ge \lfloor n / 2 \rfloor + 1$ for all $m \ge \lfloor n / 2 \rfloor + 1$,
while
$$
\mathrm{sub}_{F_{n,m}, n, m}(X)
  = \sum_{j_* = 0}^{m - 1} [z^r] \prod_{i = 0}^{n - 1}
      \Bigl(x_{i, j_*} + z \prod_{j \neq j_*} x_{i, j}\Bigr)
$$
has counting width at most `3` on $(n, m)$-vertex $\mathbb{Q}$-edge-weighted bipartite graphs and
is computed via univariate Lagrange interpolation at $z \in \{1, \dots, n + 1\}$ by an explicit
rigid $(\mathrm{Sym}_n \times \mathrm{Sym}_m)$-symmetric algebraic circuit over $\mathbb{Q}$ of
total gate-plus-wire size $\le 12 (n + m + 1)^3$ and maximum gate orbit size $\le (n + m + 1)^2$.

**Scope boundaries:** Theorem 7.8 of `arXiv:2502.06740v4` (ITCS Theorem 10, p. 46:10) proves the
equivalence under the two-parameter sublinear hypothesis that for all $\nu, \mu \in \mathbb{N}$
there exist $n', m' \in \mathbb{N}$ such that $|V(F_{\nu n, \mu m})| \le \min\{n, m\}$ for all
$n > n'$ and $m > m'$; the spanning counterexample formalized here has $|V(F_{n,m})| = n + m$,
outside that published regime. Below $n \ge 4, m \ge 3$, `counterexamplePattern n m` falls back to
the empty $(n, m)$-vertex bipartite graph (`sub = 1`, `lvc = 0`), which does not affect asymptotic
boundedness or polynomial circuit/orbit bounds. In the active regime $n \ge 4, m \ge 3$, the
formalized pattern $F_{n,m} \cong K_{\lfloor n/2 \rfloor, m - 1} \sqcup K_{n - \lfloor n/2 \rfloor, 1}$
and its bipartite complement
$\overline{F_{n,m}} \cong K_{\lfloor n/2 \rfloor, 1} \sqcup K_{n - \lfloor n/2 \rfloor, m - 1}$
are spanning, isolate-free, disconnected unions of two vertex-disjoint bicliques (Conjecture 11 /
Conjecture 7.7 imposes no connectedness hypothesis): since $\mathrm{lvc}_{n,m}(F) \le k$ holds iff
removing at most $k$ vertices leaves an independent set or a single biclique (`arXiv:2502.06740v4`,
p. 40), two large disjoint bicliques achieve $\mathrm{lvc}_{n,n}(F_{n,n}) \ge \lfloor n/2 \rfloor + 1$
along the balanced square diagonal $m = n \ge 4$ without relying on isolated vertices or unbalanced
aspect ratios $m \gg n$. Because `(4) ⇒ (3) ⇒ (2)` already holds in general (`arXiv:2502.06740v4`,
Lemma 2.3 and Theorem 5.2), the formalized rigidity/orbit bound $\mathrm{maxOrb}(C) \le (n + m + 1)^2$
and explicit counting-width bound $k = 3$ are self-contained machine-checked witnesses on the same
counterexample family rather than independent separations. This package formalizes only this
two-biclique counterexample family and does not establish an alternative structural graph parameter
characterizing polynomial-size $(\mathrm{Sym}_n \times \mathrm{Sym}_m)$-symmetric circuits across
general linear-size simple bipartite pattern families.
