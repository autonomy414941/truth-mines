# Perfect 1-factorization search (K_248 / K_290)

Computational search around Kotzig's perfect 1-factorization conjecture,
targeting first K_248 (starter in Z_247, Maciosowski arXiv:2610.20408
Section 3) and then K_290 (starter in F_289, the smallest prime power
q = 289 = 17^2 for which a perfect 1-factorization of K_{q+1} is unknown;
Wanless, Electron. J. Combin. 12 (2005) #R22, Section 7). A starter in an
additive group G of odd order n is a set of (n-1)/2 disjoint pairs covering
G \ {0} whose differences ±(x-y) cover G \ {0} once; it induces a
1-factorization of K_{n+1} with factors F_i = (S+i) ∪ {{i, ∞}}, which is
perfect iff F_0 ∪ F_d is a Hamilton cycle for every d ≠ 0. With a subgroup
U of odd order m in the unit group acting freely, U-invariant starters are
unions of (n-1)/(2m) pair-orbits, and only (n-1)/(2m) Hamiltonicity
conditions (one per <-1,U>-orbit of d) need checking.

## Solver stack

- `search.c` / `search4.c` — exact-cover backtracking over pair-orbits in
  Z_n (v1: MRV by scanning; v4: DLX-style incremental column counts).
  Endpoint-partner cycle pruning in every F_0 ∪ F_d: a partial choice is
  abandoned as soon as its pairs close a non-spanning cycle.
  Optional preset file (argv[6]) forces a subset of items first, and an
  optional condition limit (argv[8]) enforces only the first k conditions
  (used for the scaling diagnostic below). `searchF.c` / `searchF2.c` are
  the same solver over GF(p^2) (elements a0 + p·a1 for a root of
  x^2 + ca·x + cb; `searchF2` can select the k-th irreducible polynomial).
- `sat_cegar.py` — exact-cover SAT (CaDiCaL via python-sat) with
  cycle-blocking clauses learned from non-Hamiltonian unions.
- `anneal.c` / `annealF.c` — simulated annealing / ILS over orbit
  matchings + alignments; cost = 4·(#missing difference-orbits)
  + Σ_d (#cycles(F_0∪F_d) − 1). Dumps the best state (`.best`) on timeout.
- `lns.py` — large-neighborhood search: frees the items hitting every bad
  cycle of an annealer best state and tries exact repair with `search`.
- `check.py` / `checkF.py` — independent checkers (Python, no shared code
  with the solvers). Expand the starter, build all factors, verify the
  edge partition of K_{n+1}, and check every pair of factors (all
  C(n,2) unions) is a single cycle.
- `drive.sh` — parallel randomized-restart driver (BIN env selects solver).

## Validation (all independent-checker verified)

- Maciosowski's two Z_91 starters for K_92 (`k92_u16.txt`, `k92_u9.txt`):
  OK over all 4,095 factor pairs; a corrupted copy is rejected.
- K_50 (Z_49, U=<18>): perfect starter re-found by backtracking (~25k
  nodes), by SAT-CEGAR (2,671 iterations), and by annealing.
- Field cases from Wanless (2005) Table 5 re-found in F_{p^2} with
  U = odd-order subgroup: q=49 (m=3, 291 nodes), q=121 (m=15),
  q=169 (m=21), q=529 (m=33, 5.1M nodes). Starters in `results/f*.txt`.
- Endpoint-partner pruning replayed on Maciosowski's K_92 items: never
  rejects, and seals all 15 conditions — pruning is sound.

## Scaling findings (K_92 control)

Nodes to first starter satisfying only the first k of 15 conditions
(deterministic, Z_91, U=<16>): k=3: 417; k=5: 3,885; k=8: 93,295;
k=10: 513,695; k=12: 50,340,416; k=14: 110,395,045. The full 15-condition
search did not finish in this turn (~1.1e9 randomized + deterministic
nodes), even though two solutions are published — calibrating how far
c=41 (K_248) lies beyond this stack at turn scale. SAT-CEGAR did not
converge on K_92 (74,943 iterations, 1.90M clauses). Annealing reaches
valid starters with total excess cycles 4–7, but LNS showed those cores
are almost never extendable to a perfect starter.

## Build

```sh
gcc -O3 -o search search.c
gcc -O3 -o search4 search4.c
gcc -O3 -o searchF searchF.c
gcc -O3 -o annealF annealF.c -lm
```
