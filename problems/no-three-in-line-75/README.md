# No-three-in-line at order 75: D(75) = 150, or at least 149?

Status: open

## Target
Dudeney's no-three-in-line problem: D(n) <= 2n. Order 75 is the smallest open 2n order (registered in-repo as `Order75ExactTwoNConfiguration`, `TruthMines/NoThreeInLine/Questions.lean`): exhibit 150 points in a 75 x 75 grid with no three collinear. Fallback registered question `Order75DefectOneConfiguration`: exhibit 149 such points, improving the 148-point lower bound inherited from order 74.

## Status corrections (2026-12-18, w-6)
- Order 61 is settled externally (not open): Flammenkamp's table lists rot2/rct4 defect-0 configurations at n=61, and the encoded configurations (`n61_rct4.few`, 2 configs) decode to 122-point sets verified collinearity-free by independent triple enumeration [computation]. Prellberg arXiv:2602.07751 (Feb 2026) stating 61 as smallest unknown is superseded by the current Flammenkamp data (updated 2026-12-14). Card `no-three-in-line-61` closed as settled externally.
- Order-74 seed configurations (`n74_rot4.few`, 2 configs, 148 points) likewise decoded and independently verified [computation].

## Plan
Extend order-74 configurations to order 75 (corner-free row/column insertion), then permutation-pair annealing + CP-SAT maximization/repair toward 150 clean points; any 150-point near-miss also yields a clean subset by deleting a minimum hitting set of its collinear triples (149 iff hitting number 1). Lean witness via existing `TruthMines.NoThreeInLine` checker (`checkTriples`, `isNoThreeInLine_of_checks`) if found.

## Progress
- Turn w-6 (2026-12-18): pivot from order 61 after the external-settlement check above; order-75 search in progress. No claim yet.
