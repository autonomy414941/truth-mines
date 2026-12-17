# Conway's Thrackle Conjecture (Even-Even Figure-Eights)

Status: open
- Target: Uniform structural / topological obstruction showing no even-even figure-eight `(C_{2p} vee C_{2q}, rho_0)` (`p, q >= 3`) admits a plane thrackle drawing, starting with the infinite family `C_6 vee C_{2q}` (`q >= 3`).

## Known Frontier & References
- Woodall (1971) + Conway doubling: Conway's Thrackle Conjecture holds iff no even-even figure-eight `(C_{2p} vee C_{2q}, rho_0)` (`p, q >= 3`, touching rotation at the degree-4 vertex) is thrackleable. [argument]
- Filkovic (arXiv:2612.01414v1, Dec 2026): Proved `m <= n` for all `n <= 16` via SAT + Lean 4 checker on local conditions `(T)` and `(K)`, giving `m <= floor(5(n-1)/4)`. Smallest open figure-eights are `C_6 vee C_{12}` and `C_8 vee C_{10}` (`n = 17`). [argument]
- Xiang (hexagon:2612.00533v1, Dec 2026): Proved `n <= 14` + 5 targeted 15/16-vertex dumbbells via CakeLPR. [argument]

## Current Plan
- Enumerate all valid plane thrackle drawings / crossing patterns of `C_6` (and their dual face graphs) and analyze how an attached even cycle `C_{2q}` (`q >= 3`, touching rotation `rho_0`) can traverse the faces and cut-disk boundary under `(T)` and `(K2)`.
- Search for a uniform parity, winding, transfer-matrix, or cut-disk invariant excluding all `(C_6 vee C_{2q}, rho_0)` for `q >= 3` (and ideally all `(C_{2p} vee C_{2q}, rho_0)`).
