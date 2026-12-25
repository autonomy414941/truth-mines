# WellCoveredPrisms

Lean 4 formalization completely characterizing well-covered prisms $G \mathbin{\square} K_2$ of finite triangle-free graphs (proving Hartnell–Rall–Wash Conjecture 4.1 without the $C_4$ hypothesis).

- **Specification & proof entry points:** [`Statement.lean`](Statement.lean), [`Classification.lean`](Classification.lean), [`Solution.lean`](Solution.lean)
- **Key theorems:**
  - `not_adj_of_isIsolatable_of_isWellCovered_prism` (Theorem A): if $G \mathbin{\square} K_2$ is well-covered, every isolatable vertex of $G$ has no neighbour.
  - `not_isIsolatable_of_isWellCovered_prism` (Corollary B): connected triangle-free graphs of order $\ge 2$ with well-covered prism have no isolatable vertex.
  - `isWellCovered_prism_iff` (Theorem C): $G \mathbin{\square} K_2$ is well-covered if and only if every isolatable vertex of $G$ is isolated.
- **Palomar Registry:** [`PALOMAR-2026-12-06-000083`](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-06-000083&version=1)
