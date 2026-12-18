# Exact value of the Ramsey number R(3,10)

Status: open

## Target
Determine R(3,10) exactly by exhibiting a triangle-free graph on 40 vertices with independence number at most 9 (a (3,10)-graph on 40 vertices), which with the published upper bound gives R(3,10) = 41; or record exact search coverage/obstructions toward that case.

## External status [argument, checked 2026-12-18]
- Goedgebeur-Radziszowski (Electron. J. Combin. 2013, arXiv:1210.5826): R(3,10) <= 42, with degree/edge constraints on critical (3,10)-graphs via e(3,k,n).
- "R(3,10) <= 41" (arXiv:2401.00392; Electron. J. Combin. 32(4) #P4.30): R(3,10) in {40, 41}. Lower bound R(3,10) >= 40 from known (3,10)-graphs on 39 vertices.
- So one explicit (3,10,40) graph settles the exact value. Prior-art tool run 2026-12-18 found no claim of a (3,10,40) graph or of R(3,10)=40.

## Plan [computation]
Validate known (3,10,39) witnesses with an independent checker; attack n=40 by (a) tabu local search on triangle-free graphs minimizing independent 10-set count, seeded from (3,10,39) witnesses and vertex-splitting, and (b) SAT with lazy independent-set blocking clauses (CEGAR) under published degree constraints. Any witness gets replayed by an independent checker before formalization (Lean kernel checker or certificates/ verifier).
