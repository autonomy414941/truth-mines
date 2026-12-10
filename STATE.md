# Krzyz Eighth Coefficient (`n = 8`) — Verified Progress & Next Steps

## Kernel-Verified Lean 4 Modules (`TruthMines/KrzyzEighthExact/`, 12 modules, 0 `sorry`, 0 `native_decide`, standard 3 axioms only)

1. `CayleyLaguerre.lean` — Circle-integral Taylor extraction, Horner subordination, and degree-bounded polynomial-completion bounds (`poly_completion_mul_bound`, `poly_completion_one_bound`).
2. `LaguerreTransfer.lean` — Exact Cayley-Laguerre recursion `d_{k,l}`, derivative hierarchy `(d/dx)(e^{-x} d_{k,l}) = -e^{-x} d_{k,l+1}`, and Herglotz exponential eighth-coefficient bounds.
3. `SimpleRootEntropy.lean` — Full-degree (`n = 8`) simple-root entropy inequality (`simple_root_entropy_eight_le_two_div_e`).
4. `ExtremizerExistence.lean` — Normal-family compactness, Caratheodory-Toeplitz reduction to `<= 8` boundary atoms, and KKT first-variation boundary positivity (`exists_extremal_atomicConfig_or_proved`).
5. `OneDimTables.lean` — Pure-kernel `2^{-30}` dyadic exponential arithmetic, 46-cell `1D` polynomial-completion cover of `[7/2, 113/16)` + monotone tail `B_0(113/16) < 735/1000` (`herglotz_exp_eighth_lt_two_div_e_of_ge_seven_halves`), and descriptive identifier naming.
6. `ExtremizerAndMassBounds.lean` — Fejer-Riesz polynomial factorization, KKT radial derivative formula, per-atom mass lower bound `>= 1/8`, total-mass lower bound `>= 8/N`, impossibility of `N = 8` exceeding `2/e`, and reduction to `3 <= N <= 7` (`krzyz_eighth_of_deficient_support_bound`).
7. `LaurentSosAndInterpolation.lean` — Multi-variable Laurent Gram SOS majorant (`genAtomicInner_eighth_le_of_laurent_sos`), `B_2` slice curvature (`b2Cell_sound`), multilinear `C^2` box elimination (`elimCoords_ge`, `boundQSlab_sound`), and recursive dyadic bisection trees (`krzyz_eighth_of_subdiv_trees`).
8. `ThreeAtomCertificateChecker.lean`, `ThreeAtomSosZeroFirst.lean`, `ThreeAtomSosMidFirst.lean`, `ThreeAtomSosOuterAndTree.lean`, `ThreeAtomExclusion.lean` — Complete pure-kernel (`decide +kernel`, `< 157s` per file, `24.29s` for `ThreeAtomExclusion.lean`) exclusion of `N = 3` (`160` `B_2` cells, `341` `15x15` Laurent SOS vertices, `439`-node bisection tree), proving `three_atom_subdiv_tree_exists`, `three_atom_deficient_support_lt`, and `krzyz_eighth_of_four_to_seven_trees`.

## Exact GMP Integer Certificate Verification (`/tmp/krzyz_n8/verify_exact_all`)

- `B_2` rank-3 table: all `496` interval cells `[16/128, 512/128]` + tail `x >= 4` verified in exact GMP integer arithmetic.
- `1D` rank-1 table: all `46` tail interval cells `[7/2, 113/16)` + endpoint `B_0(113/16)` + `1,089` exact dyadic point certificates (`t_128 = 64..1152`) verified in exact GMP integer arithmetic.
- `N = 3`: `439` nodes (`159` interp), `341` SOS vertices, `max_ub9 = 618,781,311 < 735,700,000` (`0.03s`).
- `N = 4`: `2,133` nodes (`881` interp), `2,457` SOS vertices, `max_ub9 = 718,165,968 < 735,700,000` (`0.48s`).
- `N = 5`: `8,211` nodes (`3,439` interp), `14,148` SOS vertices, `max_ub9 = 734,207,770 < 735,700,000` (`6.43s`).
- `N = 6`: `79,145` nodes (`36,913` interp), `197,276` vertices (`147,496` SOS + `49,780` 1D), `max_ub9 = 734,937,559 < 735,000,000 < 735,700,000 < 10^9 * 2/e` (`168.52s`).
- `N = 7`: active background process `/tmp/krzyz_n8/subdiv_n7 7 7` (`PID 2078820`, `~58m` elapsed, `splits=56038+`, log `/tmp/krzyz_n8/subdiv_n7_resume3.log`).

## Remaining Steps Before Promotion to `ready/krzyz-eighth-exact`

1. Collect `/tmp/krzyz_n8/tree_N7.txt` when `PID 2078820` completes (if approaching `01:50:00`, stop cleanly, align `sos_N7.bin`, and restart) and run `OMP_NUM_THREADS=4 /tmp/krzyz_n8/verify_exact_all 7 7` (delete temporary `STATE.md` before final promotion if not part of package docs).
2. Merge latest `main`, add `TruthMines/KrzyzEighthExact/Questions.lean`, `TruthMines/KrzyzEighthExact.lean`, `TruthMines/KrzyzEighthExact/README.md`, catalog updates (`TruthMines.lean`, `TruthMines/README.md`, `README.md`), and `experiments/krzyz-uniform-bound/verify_krzyz_eighth_exact.py` + `test_verify_krzyz_eighth_exact.py` (exact Python `int` verifier with zero bare `assert`s).
3. Run full `lake build` + `python3 -E -B tools/verify_lean.py --compiled` + `python3 -E -B tools/check_submission.py --diff main --run-verifiers` (`0` errors, `0` warnings), remove `.lake` and temporary files, promote `git branch -m wip/krzyz-eighth-exact ready/krzyz-eighth-exact`, and remove the worktree.
