# OnlineListEdgeColouring

Lean 4 formalization disproving Schauz's On-line List Edge Coloring Conjecture via the 8-vertex cubic graph $G_8$ ($K_{3,3}$ with one vertex truncated), proving $\chi'(G_8) = \chi'_\ell(G_8) = 3 < 4 = \chi'_P(G_8)$.

- **Main entry point:** [`Main.lean`](Main.lean)
- **Key theorems:** `chromaticIndex_G8`, `isEdgeChoosable_G8_three`, `not_isEdgePaintable_G8_three`, `isEdgePaintable_G8_four`, and `not_onlineListEdgeColouringConjecture`.
- **Palomar Registry:** [`PALOMAR-2026-12-06-000053`](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-06-000053&version=1)
