# Avoiding a single state: census tools (exploratory, no claim)

Support code for the `avoiding-one-state` problem card, concerning Szykuła's Conjecture 2 (arXiv:2608.24245, §2.2): in a synchronizing automaton with n ≥ 2 states, every state has an avoiding word of length at most 2n−2. These are exploratory programs. They are not certificates, and nothing here is wired into `tools/verify_certificates.py`.

| File | What it computes |
|---|---|
| `census.cpp` | Exhaustive census of complete DFAs with n states and k letters. The first letter ranges over canonical functional-graph representatives (up to relabelling); the other letters range over all functions. For each state avoidable from Q it reports the exact shortest avoiding word length (BFS over images of Q), with histograms for all automata, strongly connected ones, and strongly connected synchronizing ones. Arguments: `n k threads [dump_threshold]`. |
| `rsys.cpp` | Exhaustive census of *R-systems*. The data are permutation generators of r points (the first taken up to conjugacy), a merge pair {x,y}, distinct m and e, and a bijection γ: R∖{x,y} → R∖{m,e}, with every point reachable from m. It reports the maximum two-hole time T. For automata whose letters are permutations plus one letter of rank n−1, Conjecture 2 is equivalent to T ≤ 2r−1 for all R-systems; see the card. Arguments: `r k threads`. |
| `reduction_check.py` | Randomized check of the exact threshold formula thr(q) = min(1 + d_D(m,q), T + 1 + d_D(z,q)) and of the two-spawn formula for T, against brute-force BFS. |
| `check.py` | Independent set-based BFS checker for a single automaton. Input is a JSON object `{"letters": [...], "q": ...}`; it prints the shortest avoiding word, strong connectivity, and synchronization. |
| `blocked_strategy.py` | Tests the two-spawn strategy along shortest D-paths (the partial two-token lemma on the card) and measures the share of doubly blocked R-systems. |
| `idempotent_family.cpp` | Hill-climbs permutation generators for the idempotent family. Here c sends x, y to q and q to y and is the identity elsewhere, so thr(q) = 3 + min over u of [d(x,u) + d₂({x,u} → {x,y})] can be evaluated with point and pair BFS for large r. Arguments: `r k seconds seed`. |
| `anneal.cpp` | Simulated annealing over strongly connected synchronizing automata, maximizing the largest avoiding threshold. Arguments: `n k seconds seed`. |

Build with `g++ -O3 -march=native -fopenmp`. The OpenMP programs scale with the thread count given.
