---
status: hypothesis
related: [zeeman-collapsibility-conjecture]
summary: Pure-kernel Lean 4 formalization in TruthMines.ZeemanCollapsibilityConjecture proves the ridge-closed edge-subdivision barrier, uniform K x I^2 -> K x S_m star-tree product collapse and multi-attachment prism transfer (with the r = 1 normal-multiplicity <= 2 obstruction), explicit helical K x I collapses for all generalized (p+1, p)-Dunce complexes (contrasted against the greedy top-down prism trap), and Dynnikov's Aug 2026 cubic vertex-link trichotomy (K_4 vs K_{3,3} vs two disjoint cycles).
---

# Zeeman's Collapsibility Conjecture (`zeeman-collapsibility-conjecture`)

Checked on 2026-12-12. E. C. Zeeman (*Topology* 2, 1964, 341–358) conjectured that for every
compact contractible $2$-dimensional polyhedron $K$, the product $K \times I$ is piecewise-linearly
collapsible (`1`-collapsible). By Ivan Dynnikov (*On Zeeman's collapsibility conjecture for
non-standard polyhedra*, `arXiv:2608.23331`, August 24, 2026), $r$-collapsibility for arbitrary
compact contractible $2$-polyhedra reduces unconditionally to **standard $2$-polyhedra** (fake
surfaces whose singular points have $\Theta$-graph edge links and $K_4$ quadruple-point vertex
links), settling Zeeman's conjecture unconditionally for all contractible $2$-polyhedra embeddable
in $3$-manifolds while leaving non-embeddable standard contractible $2$-polyhedra open.

## Verified obstructions

- **Ridge-closed iterated edge-subdivision barrier (`not_isCollapsible_of_iteratedEdgeSubdivision`).**
  In any $2$-dimensional simplicial complex $K$, a nonempty triangle family $S \subseteq K$ in which
  every boundary edge lies in at least two triangles of $S$ (`IsRidgeClosedFamily S 2`) can never
  lose a single triangle under elementary collapses, and this obstruction persists under arbitrary
  sequences of $1$-dimensional stellar edge subdivisions (`IteratedEdgeSubdivision`).
- **Greedy top-down `K × I` prism collapse trap (`duncePrism_collapsesTo_nonCollapsibleBase`).**
  For every $p \ge 1$, the generalized $(p + 1, p)$-Dunce complex `dunceComplex p` (boundary word
  $a^{p+1} a^{-p}$) is ridge-closed and non-collapsible, and collapsing vertical fibers of
  `starPrism (dunceComplex p) 1` greedily from top to bottom terminates at an isomorphic copy of
  `dunceComplex p` where zero further collapses exist. Any valid $K \times I$ collapse must leave an
  interior horizontal tunnel before excavating through the base.
- **Single-interval normal-multiplicity barrier (`baseIncidentTetrahedra_twoSided_card_le_two` vs.
  `card_le_baseIncidentTetrahedra_multiAttachment`).**
  While P. Dierker's disjoint attachment trick (*Proc. Amer. Math. Soc.* 19, 1968, 425–428) extends
  to overlapping **two-sided** attachments in $K \times I$ (`isCollapsible_twoSidedPrism_of_attachment`),
  every base triangle of a $2$-complex $K$ is incident to at most $2$ tetrahedra in `starPrism K 2`,
  whereas $m$-branch overlapping attachment (`multiAttachmentPrism K m Λ`) requires $\ge m$
  incident tetrahedra over any shared base triangle and therefore demands a $2$-dimensional factor
  $K \times I^2 \searrow K \times S_m$ (`chainProduct_fanDisk_collapsesTo_starTree`) whenever
  $m \ge 3$.

## Surviving hypotheses

- **Helical tunnel excavation on standard fake surfaces (`isCollapsible_helicalDunceLift`).**
  For every $p \ge 1$, lifting `dunceComplex p` along the $(p + 1)$-up, $p$-down helical loop in
  $S^1 \times [0, 3p]$ produces a $2$-dimensional helical cylinder spine lift `helicalDunceLift p`
  projecting surjectively onto `dunceComplex p` (`projectHelicalToDunce_image_eq`) that collapses
  simplicially to a point (distinct from a $3$-dimensional `(dunceComplex p) × I` collapse).
  Extending multi-sheet helical elevation schedules across $K_4$ quadruple points in non-embeddable
  standard $2$-polyhedra of complexity $\ge 6$ (`arXiv:2412.12293v2`, Jan 2026) remains a viable
  purely combinatorial route to `Zeeman1CollapsibilityConjecture`.
- **Two-factor star-tree reduction for `Zeeman2CollapsibilityConjecture` (`K × I²`).**
  Because `chainProduct K (fanDisk m)` collapses simplicially onto `chainProduct K (fanStarSubcomplex m)`
  uniformly for all $m \in \mathbb{N}$ (`chainProduct_fanDisk_collapsesTo_starTree`), proving that
  every contractible standard $2$-polyhedron $K$ admits an $m$-sheeted overlapping multi-attachment
  collapse in `multiAttachmentPrism K m Λ` would settle $2$-collapsibility ($K \times I^2$) for all
  contractible $2$-polyhedra without requiring $3$-manifold embeddability (Edwards–Gillman 1983).
- **Cubic vertex-link splitting (`cubicLinkGraph_trichotomy`).**
  Every nonempty finite $3$-regular simple graph is exclusively isomorphic to $K_4$, isomorphic to
  $K_{3,3}$, or contains two vertex-disjoint simple cycles, providing the exact finite-graph core
  for formalizing Dynnikov's full local polyhedral moves `(K1)`–`(K7)` (`arXiv:2608.23331`) in Lean 4.

- **Infinite Akbulut–Kirby fake-surface barrier against Fagan–Qiu–Wang embedded-disk reduction
  (`AkbulutKirbyFakeSurfaceBarrier.lean`).**
  For every $n \ge 3$, Fagan–McCammond's $(2n + 1)$-vertex Akbulut–Kirby closed fake surface
  $Y_{2n+1}$ (`arXiv:2611.31420v1`, §4; minimal open case $Y_7$ at $n = 3$) is verified in pure
  Lean 4 to be a $\mathbb{Z}$-acyclic special polyhedron ($\chi = 1$, $H_2(Y_{2n+1}; \mathbb{Z}) = 0$,
  exact $K_4$ vertex links, triple-line edge degree $3$, closed embedded faces of length $\ge 4$), to
  fail **all $8$ criteria** of Fagan–Qiu–Wang's Complexity Reduction Lemma (`arXiv:2412.12293v2`,
  Lemma 7), and to enforce a universal $1$-step and $2$-step embedded-disk move complexity floor
  $\ge 2n + 1$ across all four branches of Fagan–Qiu–Wang's Algorithms 1–3.
