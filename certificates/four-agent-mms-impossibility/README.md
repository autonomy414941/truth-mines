# Four-agent MMS impossibility search (work in progress, not a claim)

This branch holds tools for trying to improve the 20/21 impossibility bound for additive-goods maximin share allocations. Ezra and Garbuz (arXiv:2609.15085) give a 4-agent, 11-good instance with MMS 21 and best egalitarian value 20.

It contains no new impossibility claim.

- `search_exact.py`: an exact CP-SAT model (see its docstring). It rediscovers the Ezra–Garbuz instance at T=21 (2+2 types, partition sizes 3,3,3,2) in about 1-2 minutes.
- `TruthMines/FourAgentMMSImpossibility/Checker.lean`: generic Lean machinery.
  - `bnb_sound` proves the structurally recursive branch-and-bound checker sound.
  - `not_alphaMMS_of_bnb` turns a `decide +kernel` run of that checker, together with hidden-partition sums, into non-existence of alpha-MMS allocations for alpha > (theta-1)/T.
  - Re-checking the Ezra–Garbuz instance this way takes about 50 s.

## Search observations (2026-12-18; CP-SAT verdicts, not certified)

- The exact model is INFEASIBLE for: T = theta = 20, 11 goods, 2+2 types, type-0 partition sizes (3,3,3,2). So the Ezra–Garbuz shape cannot give 19/20.
- Perturbing 2x or 3x Ezra–Garbuz while keeping its hidden partitions is INFEASIBLE for:
  - (T, theta) = (41, 40), integer radius <= 6;
  - (62, 60), radius <= 3;
  - (40, 39), radius <= 3.
- The following hit the time limit (about 40 minutes each, on a heavily loaded host) without a verdict:
  - T=20 with 4 distinct types;
  - T=20 with 2+2 types, shape 4322;
  - (41, 40) with 2+2 types.
