# WIP Pure-LP Proof-Tree Search for 4-Agent Complete EFX0

Work-in-progress verification and proof-tree generation scripts supporting `TruthMines/AdditiveEFX/FourAgentsComplete.lean`:

- `fast_lptree.py`: Disjoint pure-LP `splitPart` proof-tree search with Chebyshev-center move selection, compiled `Lin` expression evaluation, dedicated `s_root` root-implication solver, `bb_uf` / `bb_dir` / `bb_pr2` atomic branch-and-bound, lazy `rc in (20, 21, 22)` (`|R_k| = 2, 3, >= 4`) refinement, and `SplitCard(k, q)` cardinality-dichotomy cuts.
- `verify_lptree.py`: Base pure-LP subcase polytope builder (`37` `BELL4` argmin equivalence classes per `|B_k| >= 3` bundle + unconditional 3-piece `{u_0, u_1, R*_k}` linear relaxation) and symbolic partition generator.
- `verify_ccs_flat.py`: Auxiliary flat rational `QF_LRA` diagnostic model for tight-leaf inspection.

Note: Before final PR submission, replace or remove `wip/` in favor of the final `manifest.toml` + standard-library verifier under `certificates/additive-efx-four-agents/` (or a pure Lean 4 proof).
