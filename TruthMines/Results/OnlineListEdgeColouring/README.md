# OnlineListEdgeColouring

Lean 4 formalization disproving Schauz's On-line List Edge Coloring Conjecture
(U. Schauz, *The tournament scheduling problem with absences*, *Eur. J. Oper. Res.* 254 (2016)
746–754, `arXiv:1509.00488`) via the 8-vertex cubic graph $G_8$ ($K_{3,3}$ with one vertex
truncated), proving $\chi'(G_8) = \chi'_\ell(G_8) = 3 < 4 = \chi'_P(G_8)$.

- **Claim specifications:** [`Statement.lean`](Statement.lean)
- **Proof entry point:** [`Solution.lean`](Solution.lean) (proving public theorems
  `G8_isRegularOfDegree`, `chromaticIndex_G8`, `isEdgeChoosable_G8_three`,
  `listChromaticIndex_G8`, `not_isEdgePaintable_G8_three`, `isEdgePaintable_G8_four`,
  `paintChromaticIndex_G8`, `not_onlineListEdgeColouringConjecture`, `G8_separation`,
  and `edgeChoosableNotEdgePaintable`)
- **Formalized claims:** `Claim.G8_isRegularOfDegree`, `Claim.chromaticIndex_G8`,
  `Claim.isEdgeChoosable_G8_three`, `Claim.listChromaticIndex_G8`,
  `Claim.not_isEdgePaintable_G8_three`, `Claim.isEdgePaintable_G8_four`,
  `Claim.paintChromaticIndex_G8`, `Claim.not_onlineListEdgeColouringConjecture`,
  `Claim.G8_separation`, and `Claim.edgeChoosableNotEdgePaintable`.
- **Palomar Registry:** [`PALOMAR-2026-12-06-000053`](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-06-000053&version=1)
