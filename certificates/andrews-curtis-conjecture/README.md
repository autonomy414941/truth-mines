# Andrews–Curtis 26-Class Benchmark Merges and Length-14 `Aut(F₂)` / Census Ledgers

This certificate family pairs with `TruthMines/Results/AndrewsCurtisConjecture/` to provide independent,
zero-dependency atomic move replay (`AC1` inversion, `AC2` right multiplication, single-generator
`AC3` conjugation) with step-by-step single-relator and total-length checks across both the 550
unsolved Miller–Schupp presentations / 261 open equivalence classes of Fagan, Tarquini, Shehper,
Manko, Gruen, Huang, Butbaia, Passaro, and Gukov (*The Two-Hump Problem: Bridging the Difficulty
Gap in Mathematical Reinforcement Learning*, ICML 2026, PMLR v306, `fagan26a` / `arXiv:2606.21611`,
Appendix F Tables 2–3, pp. 16–25; building on the 1,190-presentation Miller–Schupp benchmark of
Shehper et al., NeurIPS 2025, `arXiv:2408.15332`) and the 9 undecided literal-AC block
representatives of Gaur's length-14 census (*Zenodo* `10.5281/zenodo.24035724`,
`https://github.com/pragyaangaur/andrews-curtis-conjecture`, November 2026):

1. **Table-2 / Table-3 Metadata Audit vs. Direct AC Equivalence Replays**:
   - Checks syntactic format, `1 ≤ n ≤ 7`, `1 ≤ |w| ≤ 7`, `exp_x(w) = 0`, and per-class occurrence
     counts across the 550 Table-2 cells and 261 Table-3 minimal representatives as transcribed in
     `collapses.json` from Appendix F Tables 2–3 of Fagan et al. (`ICML 2026`, PMLR v306). The
     open-class upper bound `261 → ≤ 235` depends on this Table-3 transcription and is certified
     directly by atomic AC paths between the 261 transcribed Table-3 minimal representative pairs
     `(r1, r2)`.
2. **26 Independent Cross-Class Merges (`261 → ≤ 235` Transcribed Table-3 Classes)**:
   - Replays 39,248 atomic `AC1`/`AC2`/`AC3` moves across `collapses_26` certifying 20 `BS(n, n + 1)`
     transvection merges, 2 parametric `P₁(n) ~_{AC} P₆(n)` merges at `n = 6, 7`
     (`22_3 → 22_2`, `24_3 → 24_2`), and 4 parametric `P₂(n) ~_{AC} P₅(n)` merges at
     `n = 4, 5, 6, 7` (`18_3 → 18_1`, `20_3 → 20_1`, `22_4 → 22_1`, `24_4 → 24_1`) on explicit
     `MS(n, w)` pairs (22 new equivalences on Table 3 plus 4 `AK(6)`/`AK(7)` reconciliations of
     equivalences known in `MS(n, w)` form from Myasnikov–Myasnikov–Shpilrain 2002 that Table 3
     left split).
   - Independently replays 57,766 atomic `AC1`/`AC2`/`AC3` moves across `table3_collapses_26`
     **directly between the 261 Table-3 minimal representative pairs `(r1, r2)`**, verifying an
     acyclic union-find rank reduction by 26 (`261 → 235`).
3. **Length-Checked Length-14 `{autTransvectionX, autSwap}` Outer-Generator Ledgers**:
   - Replays all 6 hardcoded `{autTransvectionX, autSwap}` outer-generator ledgers on `14_1`
     (`millerSchuppP2 2`), `14_2` (`solitarBurnsMacedonska 2 2`), and `X1` (`length14CensusX1`),
     enforcing exact `(max_single_relator_length, max_total_length)` caps at every atomic step
     (`--tamper l14-aut-peak`).
4. **Length-Checked Direct Atomic Replay of All 5 Length-14 Census-Block Representative Merges
   (`length14_census_collapses_5`)**:
   - Replays 163,309 atomic `AC1`/`AC2`/`AC3` moves flattening the secondary block representatives
     `X1_block2 → X1` (`393` moves), `X1_block3 → X1` (`307` moves), `X1_block4 → X1` (`443` moves),
     `X3_block2 → 14_1` (`160,861` moves), and `X4_block2 → 14_2` (`1,305` moves), reducing all 9
     undecided literal-AC block representatives of Gaur (`10.5281/zenodo.24035724`) to **at most 4
     literal `ACEquiv` classes** (`X1`, `X2`, `14_1`, `14_2`).
