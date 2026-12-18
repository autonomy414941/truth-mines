# Turn log (w-6, 2026-12-18) — key numbers for card updates

## K92 control (Z_91, U=<16>, 15 conditions)
- Deterministic nodes to first starter satisfying first k conditions:
  k=3: 417; k=5: 3,885; k=8: 93,295; k=10: 513,695; k=12: 50,340,416;
  k=14: 110,395,045 (571s, ~193k nodes/s). Full k=15 not solved this turn.
- Randomized parallel: ~1.1e9 nodes total across restarts, no solution.
- SAT-CEGAR: 74,943 iterations / 1,904,685 cycle clauses in 270s, no convergence.
- Annealing: best cost 4 (D=0, H=4); LNS cores non-extendable
  (kept 7-8/15 exhausted ~1e4 nodes; kept 6 ~2e5; kept <=5 global).

## F289 / K290 (p=17, m=9, 16 conditions, 4464 items, poly x^2+3)
- Validation solvers: F49 (m=3) 291 nodes; F121 (m=15) 473 nodes;
  F169 (m=21) 108 nodes; F529 (m=33) 5,108,069 nodes / 229s. All pass
  independent checker over all factor pairs.
- Condition scaling (deterministic): k=8: 1,214,103 nodes (7.2s);
  k=10: >20,000,000 (183s at LIMIT, also poly variant x^2+5 >20M);
  k=12: >150,000,000 (1,523s at LIMIT, ~98k nodes/s under contention).
- Annealing (240-260s runs): best total excess cycles H=10 (seed 11,
  6.6M steps), 11 (seed 12), 14 (seed 13, T0=2.5), 13 (seed 14, T0=1.0);
  all with D=0 at best. LNS from H=10 best: 19 bad cycles force freeing
  >=11/16 items; 6 attempts at 3M-node repair budgets all LIMIT.
- Wave 1 exact search (launched ~01:33 UTC): 1 deterministic
  (seed 0, budget 5e9 nodes) + 15 randomized (seeds 1-15, budget 2e9
  nodes each) on 16 cores. Outcome: PENDING AT LOG WRITE TIME.

## Wave-1 outcome (harvest 2026-12-18 03:23 UTC)
- Deterministic (seed 0) + randomized seeds 1-3 ran 01:32-03:23 (~111 min);
  seeds 4-15 ran 02:16-03:23 (~67 min; relaunched after driver early-exit
  bug: empty output files of early seeds made later seeds exit at once).
- No starter found: all 16 output files empty at harvest (terminated runs
  report no node count; estimated aggregate ~7e9 nodes at the 98k-170k
  nodes/s/core diagnostic rates under the same contention).
- K290 and K248 cards parked with quantified obstructions; claims released.
  No PR this turn (no new theorem; solver stack is branch-only work product).
