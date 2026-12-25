# ShortestShadowPathsOnCubes

Lean 4 formalization of fixed-objective shortest shadow paths and simultaneous endpoint catalogs on every realized combinatorial $d$-cube (resolving Black Open Problem 3.5).

- **Main entry points:** [`Statement.lean`](Statement.lean) (`Claim.*`), [`Solution.lean`](Solution.lean), [`FixedObjective.lean`](FixedObjective.lean), [`EndpointCatalog.lean`](EndpointCatalog.lean)
- **Key theorems:** `shortestCubeShadow`, `cubeShadowCatalogs`, `exposed_iff_box_hull`, `extremePoints_body`, and `exposed_edge_segment` in [`Solution.lean`](Solution.lean).
- **Palomar Registry:** [`PALOMAR-2026-12-06-000010`](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-06-000010&version=1)
