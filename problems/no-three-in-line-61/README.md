# No-three-in-line at order 61: is D(61) = 122?

Status: open

## Target
Dudeney's no-three-in-line problem: D(n) is the maximum number of points in an n x n grid with no three collinear. D(n) <= 2n (at most two per column). Prellberg (arXiv:2602.07751, Feb 2026) exhibited 2n-point configurations for all n <= 60 by CP-SAT, so the smallest n for which D(n) = 2n is unknown is n = 61. Exhibit 122 points in a 61 x 61 grid with no three collinear (proving D(61) = 122), or record a verified obstruction / best defect found.

## Notes
- In-repo `TruthMines/NoThreeInLine` covers symmetry-restricted classes on odd grids and the general bound |S| <= 2n (`card_le_two_mul_of_isNoThreeInLine`); it does not settle unrestricted order 61.
- A witness needs exactly two points per row and per column (two permutation matrices, pointwise distinct), with no three on any integer line. Verification is a finite determinant check, formalizable by reuse of the in-repo definitions.
- Provenance tags: computation / Lean as applicable. Search code and logs stay out of `main`; only a Lean witness module would be submitted.

## Progress
- Turn w-6 (2026-12-18): card created; search in progress (permutation-pair annealing + SAT). No claim yet.
