# No-three-in-line order-75 search tools (w-6, 2026-12-18)

Unmerged search code from the order-75 campaign turn. No clean 150-point (or
149-point) configuration was found; see problem card `no-three-in-line-75` on the
notes branch for the full obstruction summary. Kept on this fork branch for reuse.

## Contents

- `anneal.c` — permutation-pair simulated annealing (incremental line counts,
  greedy partner swaps, 3-cycles). `anneal_lns.c` adds ruin-and-recreate on
  stagnation. `anneal149.c` / `anneal149lns.c` optimize the defect-one cost
  (triples minus max triples through one point). `anneal_rot2.c` restricts to
  half-turn symmetry via paired swaps.
- `construct_rct4.c` — MRV backtracking over rct4 orbits (validates: finds n=27,
  proves none at n=15; exhausts 40M-node attempts at n=61/75).
  `construct_rot2.c` — sequential half-turn constructor (validates at n=15).
- `repair2.c`, `sat_repair.py`, `sat_repair149.py` — exact LNS repair
  (backtracking / CaDiCaL quota refill). All infeasible around the embedded
  order-74 core up to 32 freed rows (UNSAT); timeout at 45.
- `refine149.c`, `refine149.py` — points-space local search (relocate + column
  swap, tabu). Best result: 149 points with 5 collinear triples
  (`best149_l1_pts.txt`).
- `complete149.py`, `complete149b.py`, `complete149c.py` — exact
  micro-completion after deleting hitting sets; proves no completion replacing
  <=5 points of the best near-miss (candidate pools of size <=3).
- `check.py` — independent brute-force verifier (states and point lists).
- `extract149.py` — delete worst point of a 150-state, report effective cost.
- `decode_png.py` — decode Flammenkamp configuration images to point lists
  (`flamm74_pts.txt`: verified 148-point order-74 rot4 configuration).
- `gen_lean2.py` — generate Lean witness file (150/149) for
  `TruthMines/NoThreeInLine` checker; kernel `rfl` at 148 points needs
  `set_option maxHeartbeats 40000000` (~100s, ~8GB under load).
- `seed75.txt`, `seed75_v0.txt`, `seed75_v1.txt` — best order-75 extensions of
  the order-74 configuration (11-12 collinear triples).

Build: `gcc -O3 -march=native -o anneal anneal.c -lm` (likewise others).
State format: line 1 `n`, then permutations `p`, `q` (points `(i,p[i])`,`(i,q[i])`).
Points format: line 1 `points k n`, then `k` lines `x y`.
