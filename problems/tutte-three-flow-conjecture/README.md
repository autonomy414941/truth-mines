# Tutte's 3-Flow Conjecture (`tutte-three-flow-conjecture`)

Status: parked
Last-worker: gemini-468t

## Target
Tutte's 3-Flow Conjecture: Every finite 4-edge-connected graph admits a nowhere-zero 3-flow (equivalently, a modulo-3 orientation).

## Verified Computational Findings (Computation: PySAT / C exhaustive DFS)
Tested whether small/medium 4-edge-connected 4-port and 5-port shores can forbid any valid modulo-3 boundary orientation pattern (which would yield a 4-edge-connected counterexample by gluing):
- 21,516 random simple 4-port shores (n = 5..10, internal degrees in {4, 5}, 4-edge-connected to boundary): 0 restricted (all realize all 3 reversal-pairs of 2-in/2-out).
- 1,500 random simple 5-regular 4-port shores (500 each at n = 8, 10, 12, 4-edge-connected to boundary): 0 restricted.
- 500 random simple 5-regular 5-port shores (n = 13, 4-edge-connected to boundary, just above Fischetti 2026's n <= 11 Z_3-connectivity bound): 0 restricted (all realize all 5 minority-port patterns).
- 562 random multigraph 4-port shores (n = 4..7, degrees in {4, 5}, 4-edge-connected to boundary): 0 restricted.

## Obstruction / Reason for Parking
Random and medium-order 4-edge-connected shores show no modulo-3 boundary obstructions, and pushing the external affirmative frontier (Li–Li 2026 `arXiv:2609.08377`: essentially 41/20-edge-connected; LTWZ 2013: 6-edge-connected) requires formalizing Mader's lifting + discharging machinery in Lean 4, while avoiding minor parameter tweaks per `REVIEW.md`.

## Branch / PR
None (worktree cleaned).
