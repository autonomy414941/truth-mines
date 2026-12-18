# Exploratory search code: feedback arc sets under degree and girth bounds

This is scratch code behind the computational claims on the `fas-degree-girth` problem card. It is not intended for merging; the formal result lives in `TruthMines/FeedbackArcSetDegreeGirth` (PR #812).

## Solvers (C++17; `cycsolve.h` is shared)

- `cycsolve.h`: exact solver for "colour the arcs with k colours so that every directed cycle sees all k colours" (k disjoint feedback arc sets).
  - Uses the full list of simple directed cycles.
  - DFS with minimum-remaining-values ordering over colour domains.
  - Per-cycle propagation: fail if the missing colours outnumber the unassigned arcs; if they are equal, restrict the unassigned arcs to the missing colours.
  - Symmetry breaking fixes a shortest cycle to colours 0..k−1 when its length is k.
- `cycgen.cpp`: driver for that solver. Input lines are `k n m u1 v1 ...`; output is `SAT col ...`, `UNSAT` or `UNKNOWN`.
- `cycq.cpp`: quiet variant used after nauty `directg -o -T`. Arguments are a node limit, a quiet flag and a fixed k.
- `fask.cpp`: reachability-based k-colouring solver (slower), used for random instances.
- `enum6c.cpp`: reads graph6 (`geng -C -d2 -D3 n`) and enumerates orientations with directed girth ≥ G and strong connectivity. The first edge is fixed by reversal symmetry. Each orientation is tested for K disjoint FAS. Arguments are `G K nodelimit`.
- `enumfas.cpp`: same enumeration, but tests whether `fas > a/R` by branching on shortest cycles. Arguments are `G K(unused) 1 R`.
- `minfasdp.cpp`: exact minimum FAS by subset DP over vertex orders (n ≤ 26).
- `lsfas.cpp`: local search maximizing `R·fas − a` under a maximum-degree and girth constraint. This found the 10-vertex precursor of D₉.
- `planar_fas3.cpp`: exhaustive 3-FAS check over all strong orientations of plantri triangulations (`plantri -a n`).

## Python helpers (numpy, scipy)

- `minfas.py`: girth, DP minimum FAS, and the Wu–Peng K4,4 orientation and cubic split.
- `verify_p3.py`: brute-force verification of `fas > a/4` examples.
- `lp_p3.py`, `cert_d9.py`: fractional cycle packing LP and the D₉ double-cover certificate.
- `validate6.py`: independent acyclicity check of solver colourings at girth 6.
- `voltage.py`: Z_N voltage-lift search for saturating g-cycle packings (negative; see the card for why).
- `honey.py`, `splitcirc.py`, `rand5.py`: structured and random families. Binaries are expected in `./bin/`.
