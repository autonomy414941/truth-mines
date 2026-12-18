# Reed's conjecture at Δ = 5, ω = 2: counterexample searches

Exploratory code for the board card `reed-coloring-conjecture`. It searches for a triangle-free graph with maximum degree ≤ 5 that is not 4-colourable. Such a graph would answer the Δ = 5 case of Reed's ω, Δ, χ conjecture and Grünbaum's 1970 question negatively. These are computations only: there is no Lean claim, and solver verdicts are not DRAT-certified.

Requirements: Python 3, CaDiCaL on `PATH` (`cadical`), and a C++17 compiler. The incremental scripts also need `python-sat` (`pip install python-sat`).

## Files

- `col.py`: SAT q-colourability via CaDiCaL, and the Schrijver graph generator `schrijver(n, k)`.
- `cegar2.py`: the incremental version of `cegar.py`, using PySAT/CaDiCaL 1.5.3. It is much faster on large hosts. Colour-symmetry breaking fixes the first edge of F to colours 0, 1. Without it the colouring oracle stalls on near-critical F.
- `blow2.py`: blow-up driver built on `cegar2.py`. `filt24.py` extracts the Δ = 7 graphs from the 24-vertex critical list.
- `cegar.py`: exact CEGAR deciding whether a host graph H has a non-q-colourable subgraph F with Δ(F) ≤ D. Each used vertex is forced to have degree ≥ q, since critical subgraphs have minimum degree ≥ q.
  - Each 4-colouring found for a candidate F is locally improved, then turned into a clause saying that F must contain an H-edge monochromatic under it.
  - Every non-colourable F satisfies all such clauses, so UNSAT means no such F exists in H.
- `crit.py`: greedy edge-critical subgraphs, deleting high-degree edges first.
- `hosts.py`: generalized Mycielskians M_r(G), and the CEGAR minimum Δ for each host.
- `blowup.py`, `hogblow.py`: CEGAR on lexicographic blow-ups G0[t]. Subgraphs of G0[t] are the graphs with a homomorphism to G0 whose fibres have at most t vertices.
  - `hogblow.py` reads graph6 files of the triangle-free 5-chromatic critical graphs from the House of Graphs. The files are under `/data/kchromatic/5chromatic/` on houseofgraphs.org; download them separately, as the data is not vendored here.
- `g6.py`: graph6 parser.
- `isub.py`: tests the "independent set + subcubic remainder" partition. That partition would give 4-colourability by Brooks' theorem.
- `randhost.py`: random maximal triangle-free hosts.
- `sg.py`, `sg6.py`: Schrijver graph degree profiles, and the K4-free Δ = 6 analogue using SG(10,3).
- `cay.cpp`: triangle-free 5-valent Cayley graphs on Z_m ⋊_u Z_k, coloured by tabu search.
- `poly.cpp`: random t-circulants with degrees in {4,5}, coloured by tabu search.
- `cay6.cpp`: random D-valent triangle-free Cayley graphs on Z_m ⋊_u Z_k. Arguments: `minN maxN D q samples-per-group`. With D = 6 it tests the Δ = 6 question: does a triangle-free graph with Δ = 6 and χ = 5 exist?
- `poly6.cpp`: `poly.cpp` with the maximum degree and order as parameters (`seed samples DMAX NMAX`).

## Example

```sh
python3 cegar.py 11 4 7   # SG(11,4): prints UNSAT for maxdeg <= 7
python3 cegar.py 11 4 8   # finds a 5-chromatic subgraph with maxdeg <= 8
g++ -O2 -o cay cay.cpp && ./cay 120
```

Results are recorded on the board card, not here.
