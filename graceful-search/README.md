# Graceful tree counterexample search

Computational search around the Ringel–Kotzig graceful tree conjecture:
every tree with `m` edges admits a bijection `f : V -> {0..m}` whose edge
differences `|f(u)-f(v)|` are exactly `{1..m}`. One finite tree with no
graceful labeling (certified UNSAT) would disprove the conjecture. The
conjecture is verified for all trees on at most 35 vertices (Fang 2010,
arXiv:1003.3045), so the search targets `n >= 36`.

## Solver stack

- `backtrack.c` — exact backtracking solver. Processes edge differences
  `m, m-1, ..., 1`, branching over all feasible `(edge, label-pair)`
  placements; completed edges claim their differences immediately.
  Complete: `UNSAT` means no graceful labeling exists. Modes:
  deterministic, randomized-restart (seed argument, for finding
  labelings), and counting (number of labelings up to the complement
  symmetry `l -> m-l`, with a cap). Input on stdin: `n`, then `n-1`
  lines `u v`.
- `backtrack2.c` — same, but counting accepts a seed giving a static
  randomized edge order (exact counts are order-invariant; node counts
  are not — measured 4x swings — so multi-seed node counts are the
  honest scarcity proxy while counts are capped).
- `anneal.c` — simulated-annealing labeling finder.
- `graceful.py` — independent labeling checker, one-hot CNF encoding
  (vertex-label and edge-difference variables, complement symmetry
  break), DIMACS writer.
- `sat_escalate.py` — encodes a graph, runs CaDiCaL with a DRAT proof,
  verifies UNSAT with `drat-trim`, and independently checks SAT models.
- `validate_encoder.py` — certifies the CNF pipeline against Rosa's
  theorem (a cycle `C_n` is graceful iff `n mod 4 in {0,3}`) for
  `C_3..C_12`, plus brute force for `n <= 8`. Run this before trusting
  any escalation verdict.

## Drivers

- `farm.py` — parallel labeling farm over `geng` tree streams or random
  degree-constrained trees; portfolio of restart backtracker, annealer,
  deterministic backtracker. Every SAT labeling is re-checked by
  `graceful.check_labeling`.
- `grow.py`, `escalate.py`, `analyze.py`, `validate.py` — instance
  generation, heavy portfolio escalation, result statistics, checks.
- `hillclimb.py` — first-generation scarcity climb (SPR moves, count
  capped at 300). Superseded: the cap is reached almost immediately, so
  the signal was mostly deterministic-order solver confusion.
- `hillclimb2.py` (+ `drive2.py`) — exact-count climb over trees with a
  fixed degree sequence, using degree-preserving subtree swaps and
  caps of 3,000–20,000 labelings. Trees where the deterministic counter
  stalls and the portfolio also finds nothing are written to `.cand`
  files for SAT escalation.
- `resolve28.py` — re-solves non-SAT farm records with a randomized
  restart seed.

## Instrument validation (summary)

- A calibration slice at `n = 28`: `805,792` max-degree-3 trees
  streamed from `geng -D3` (of `32,935,002` such trees in total; not a
  census) are all graceful: 797,296 labelings from the farm portfolio
  plus the 8,496 deterministic-order stalls resolved by one restart
  seed (`results/calib28_resolved.jsonl`). This is a calibration set
  only (implied by Fang's `n <= 35`), but it exercises the whole
  pipeline end to end.
- The single unresolved farm instance above `n = 28`
  (`r64_12_2310`, `n = 64`, diameter 13, degrees `{1,3,4}`) turned out
  to have over 1,000,000 graceful labelings; two independent labelings
  are in `results/unknown64_resolved.json`. Deterministic difference
  order can burn `>10^8` nodes on such trees without finding one
  labeling while a randomized order needs ~`10^4`. Any scarcity claim
  from a single search order is meaningless.

## Search results so far

Two hill-climbing waves (single-order, then 3-seed geometric-mean
evaluators) over cubic and series-reduced families at `n = 36..64`
found no exact-zero and no portfolio-unfound tree. Multi-seed recounts
show most single-order "scarcity" is a search-order artifact; the
wave-2 minima still have at least `1.47M`–`13.8M` graceful labelings
each in 420-second partial exact recounts
(`results/wave2_recount.jsonl`). The counting density reduction
achieved is only ~3–4x versus random trees.

## Build

```sh
gcc -O3 -o backtrack backtrack.c
gcc -O3 -o backtrack2 backtrack2.c
gcc -O3 -o anneal anneal.c -lm
```
