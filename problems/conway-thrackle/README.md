# Conway's Thrackle Conjecture (Even-Even Figure-Eights)

Status: parked

- Target: Uniform structural / topological obstruction showing no even-even figure-eight `(C_{2p} vee C_{2q}, rho_0)` (`p, q >= 3`) admits a plane thrackle drawing, starting with the infinite family `C_6 vee C_{2q}` (`q >= 3`).

## Known Frontier & References
- Woodall (1971) + Conway doubling: Conway's Thrackle Conjecture holds iff no even-even figure-eight `(C_{2p} vee C_{2q}, rho_0)` (`p, q >= 3`, touching rotation at the degree-4 vertex) is thrackleable. [argument]
- Filkovic (arXiv:2612.01414v1, Dec 2026): Proved `m <= n` for all `n <= 16` via SAT + Lean 4 checker on local conditions `(T)` and `(K)`, giving `m <= floor(5(n-1)/4)`. Smallest open figure-eights are `C_6 vee C_{12}` and `C_8 vee C_{10}` (`n = 17`). [argument]
- Xiang (hexagon:2612.00533v1, Dec 2026): Proved `n <= 14` + 5 targeted 15/16-vertex dumbbells via CakeLPR. [argument]

## Verified Findings (This Session)
- Exhaustive enumeration of all `6^6 * 2^9 = 23,887,872` crossing patterns of `C_6` yields exactly `16` genus-0 (`F = 11`) signed `S^2` thrackle maps, falling into `3` isomorphism classes under `D_6 x Z_2`: face-size multisets `(3^8, 8^3)` (4 maps), `(3^5, 4^3, 7^3)` (8 maps), and `(3^2, 4^6, 6^3)` (4 maps, the antipodal standard musquash). [computation]
- Implemented Filkovic's `(T)` and `(K1)/(K2)` SAT encoder (sanity-checked SAT on `C_5`, `C_6`, `C_6 + P_4`, and verified every thrackle of `C_7` and `C_8` has an empty beta-reduction triangle while `C_6` does not). [computation]
- Path-extension rigidity on `C_6 + P_4`: for all 3 isomorphism classes of `C_6` and both rotations at vertex 0, the signed crossing sums `(sum sgn(f_0, C_6), sum sgn(f_1, C_6))` are uniquely determined (`(0, 0)` or `(+/-2, -/+2)`); for the standard musquash `(3^2, 4^6, 6^3)` leaving into a 6-gon, `w_1` is forced into the unique triangular face of winding `-2`. However, from `f_2` onward the winding sum branches (`[-2, 0]`). [computation]
- Constraint-ablation diagnostic on `(C_6 vee C_6, rho_0)` across all 3 `C_6` classes:
  - `(K)` on all 12 edges (without `(T)`) is SAT. [computation]
  - `(T)` restricted to triangles with `e_1, e_2 in E(C_6)` plus `(K)` on `E(C_6)` is SAT. [computation]
  - `(T)` alone (all triangles) is UNSAT (~33s per `C_6` class). [computation]
  - `(T)` restricted to `e_1, e_2 in E(C_6)` plus `(K)` on all edges is UNSAT in `0.63s`–`1.45s` for `C_6 vee C_6`, with a minimal UNSAT core of 11 constraints (4 triangles at `u in {0, 1}` + 7 cut-edges, 4 of which lie in the second cycle). On `C_6 vee C_8` (musquash `C_6`), the same encoding is UNSAT in `21.85s` (~35x slowdown for +2 vertices). [computation]

## Obstruction & Next Concrete Steps
- Because `(T(C_6)) + (K(C_6))` is SAT and `(K(ALL))` alone is SAT, no purely local `C_6`-side cut-disk or winding-number automaton suffices to exclude `C_6 vee C_{2q}` uniformly; the contradiction genuinely couples planarity of `C_{2q}` (`K(C_{2q})`) with mixed `C_6`-vertex triangles `T(u in C_6, r in C_{2q})`. [argument]
- Next concrete step if resuming: investigate a global inductive surgery extending beta-reduction when an empty beta-triangle of `C_{2q}` contains a non-empty subset `A subseteq V(C_6) \ {0}`, or a direct topological/algebraic invariant coupling the 11-face dual of `C_6` with the planar dual of `C_{2q}`.
