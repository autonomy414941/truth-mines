# Krzyz Eighth Coefficient Exact Bound (wip/krzyz-eighth-exact)

## Verified Lean 4 Modules (`TruthMines/KrzyzEighthExact/`)
1. `CayleyLaguerre.lean` (1,122 lines) — compiled & verified (`check-lean-claim --compiled`).
2. `LaguerreTransfer.lean` (941 lines) — compiled & verified.
3. `SimpleRootEntropy.lean` (2,830 lines) — compiled & verified (proves `|a_8| <= 2/e` for full 8-atom simple-root case via Lei-Zhang entropy inequality and radial limit boundary connection).
4. `ExtremizerExistence.lean` (1,505 lines) — compiled & verified (compactness, Hurwitz non-vanishing, Helly/Caratheodory `N <= 8` atomic extremizer reduction, KKT variation).
5. `OneDimTables.lean` (1,063 lines) — compiled & verified (tail `t >= 7/2` and `N = 1, 2`).
6. `ExtremizerAndMassBounds.lean` (2,985 lines) — compiled & verified (Fejer-Riesz, Chebyshev stationary mass bounds `lambda_j >= 1/8`, `t >= 8/N`, master reduction to `3 <= N <= 7`).
7. `LaurentSosAndInterpolation.lean` (2,707 lines) — compiled & verified (Laurent SOS majorant, `B_2` interval checker, multilinear `C^2` box/slab `T`-elimination, `SubdivTree` soundness).
8. `ThreeAtomCertificates.lean` — Mathlib-free pure-kernel (`decide +kernel`, zero serial numbers, 36 geometric gap-simplex bands) verification of all 160 `B_2` interval cells, 341 Laurent SOS vertices, and 439 bisection tree nodes for `N = 3` (`CERTS_OK=0`).
9. `ThreeAtomExclusion.lean` (1,874 lines) — Soundness bridge proving `three_atom_subdiv_tree_exists`, `three_atom_deficient_support_lt`, and `krzyz_eighth_of_four_to_seven_trees` (`EXCL_OK=0`, draft backed up at `/tmp/krzyz_n8/ThreeAtomExclusion_draft.lean`).

## Deficient-Support Subdivision & Exact Certificates (`/tmp/krzyz_n8/`)
- `N = 3, 4, 5, 6`: complete (`tree_N3..N6.txt`, `sos_N3..N6.bin`, `exact_b2_cells.json`, `exact_b2_r3.json`).
- `N = 7`: running (PID 1881380); latest progress: `  N=7 splits=47537 cache=496147 sos=28766 interp=42670(p1=40341) stack=278 t=2770.77s   N=7 splits=48012 cache=501869 sos=32826 interp=43282(p1=40532) stack=125 t=3274.85s   N=7 splits=48533 cache=504130 sos=34526 interp=43656(p1=40648) stack=272 t=3512.04s `.

## Next Steps
1. If `ThreeAtomExclusion.lean` was still finishing or needs minor line fixes, run `lean-mathlib` + `check-lean-claim --compiled` on `ThreeAtomExclusion.lean` and commit. Also rename `tailCells1..5` in `OneDimTables.lean` to descriptive names.
2. Collect `/tmp/krzyz_n8/tree_N7.txt` when `PID 1881380` completes (watch 2h reaper; restart cleanly if needed).
3. Merge latest `main`, run exact-integer verification across all `N = 3..7` certificates, add `experiments/krzyz-uniform-bound/verify_krzyz_eighth_exact.py` + unit tests, add `Questions.lean`, `KrzyzEighthExact.lean`, `README.md`, catalog entries, pass `python3 -E -B tools/check_submission.py --diff main --run-verifiers`, remove `.lake`, and promote directly to `ready/krzyz-eighth-exact`.
